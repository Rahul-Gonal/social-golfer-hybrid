#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <mutex>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

namespace sgp {

struct Config {
    int participants = 0;
    std::vector<int> group_sizes;
    int rounds = 0;
    int threads = 4;
    double time_limit_sec = 10.0;
    std::uint64_t seed = 42;
    std::string export_jsonl;
    std::string export_best;
    int max_prefixes = 128;
};

struct SplitMix64 {
    std::uint64_t state;
    explicit SplitMix64(std::uint64_t s) : state(s) {}
    std::uint64_t next() {
        std::uint64_t z = (state += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
    int next_int(int bound) {
        return static_cast<int>(next() % static_cast<std::uint64_t>(bound));
    }
};

struct ZobristTable {
    // zobrist_pair[u][v] for u < v
    std::array<std::array<std::uint64_t, 64>, 64> pair_hash{};
    ZobristTable() {
        SplitMix64 rng(0x123456789abcdef0ULL);
        for (int u = 0; u < 64; ++u) {
            for (int v = u + 1; v < 64; ++v) {
                std::uint64_t h = rng.next();
                pair_hash[u][v] = h;
                pair_hash[v][u] = h;
            }
        }
    }
};

struct SearchState {
    int n = 0;
    int num_groups = 0;
    int rounds = 0;
    std::vector<int> group_sizes;
    std::vector<std::vector<std::uint64_t>> groups;  // [r][g] bitmask
    std::vector<std::array<int, 64>> group_of;       // [r][p] -> g

    std::array<std::array<std::uint8_t, 64>, 64> pair_count{};
    std::array<std::uint64_t, 64> adj_ge1{};
    std::array<std::uint64_t, 64> adj_ge2{};
    std::array<int, 64> deg_used{};
    int total_collisions = 0;
    int deg_excess = 0;
    double avg_deg = 0.0;

    void init(int participants, const std::vector<int>& sizes, int num_rounds, SplitMix64& rng) {
        n = participants;
        group_sizes = sizes;
        num_groups = static_cast<int>(sizes.size());
        rounds = num_rounds;
        groups.assign(rounds, std::vector<std::uint64_t>(num_groups, 0ULL));
        group_of.assign(rounds, std::array<int, 64>{});
        for (auto& arr : group_of) {
            arr.fill(-1);
        }

        int total_deg = 0;
        for (int k : group_sizes) {
            total_deg += k * (k - 1);
        }
        avg_deg = static_cast<double>(total_deg * rounds) / static_cast<double>(n);

        std::vector<int> perm(n);
        std::iota(perm.begin(), perm.end(), 0);

        for (int r = 0; r < rounds; ++r) {
            // Greedy balanced construction for round r
            if (r == 0) {
                for (int i = n - 1; i > 0; --i) {
                    int j = rng.next_int(i + 1);
                    std::swap(perm[i], perm[j]);
                }
                int pos = 0;
                for (int g = 0; g < num_groups; ++g) {
                    std::uint64_t mask = 0ULL;
                    for (int idx = 0; idx < group_sizes[g]; ++idx) {
                        int p = perm[pos++];
                        mask |= (std::uint64_t{1} << p);
                        group_of[r][p] = g;
                    }
                    groups[r][g] = mask;
                }
            } else {
                build_round_greedy(r, rng);
            }
            if (r == 0) {
                recompute_tables_up_to(1);
            } else {
                add_round_to_tables(r);
            }
        }
    }

    void add_round_to_tables(int r) {
        for (int g = 0; g < num_groups; ++g) {
            std::uint64_t m = groups[r][g];
            int k = group_sizes[g];
            std::uint64_t tmp = m;
            while (tmp != 0ULL) {
                int u = std::countr_zero(tmp);
                tmp &= (tmp - 1ULL);
                deg_used[u] += (k - 1);
                std::uint64_t others = m ^ (std::uint64_t{1} << u);
                while (others != 0ULL) {
                    int v = std::countr_zero(others);
                    others &= (others - 1ULL);
                    if (u < v) {
                        std::uint8_t c = ++pair_count[u][v];
                        pair_count[v][u] = c;
                        if (c == 1) {
                            adj_ge1[u] |= (std::uint64_t{1} << v);
                            adj_ge1[v] |= (std::uint64_t{1} << u);
                        } else {
                            if (c == 2) {
                                adj_ge2[u] |= (std::uint64_t{1} << v);
                                adj_ge2[v] |= (std::uint64_t{1} << u);
                            }
                            ++total_collisions;
                        }
                    }
                }
            }
        }
        recompute_deg_excess();
    }

    void remove_round_from_tables(int r) {
        for (int g = 0; g < num_groups; ++g) {
            std::uint64_t m = groups[r][g];
            int k = group_sizes[g];
            std::uint64_t tmp = m;
            while (tmp != 0ULL) {
                int u = std::countr_zero(tmp);
                tmp &= (tmp - 1ULL);
                deg_used[u] -= (k - 1);
                std::uint64_t others = m ^ (std::uint64_t{1} << u);
                while (others != 0ULL) {
                    int v = std::countr_zero(others);
                    others &= (others - 1ULL);
                    if (u < v) {
                        std::uint8_t c = --pair_count[u][v];
                        pair_count[v][u] = c;
                        if (c == 0) {
                            adj_ge1[u] &= ~(std::uint64_t{1} << v);
                            adj_ge1[v] &= ~(std::uint64_t{1} << u);
                        } else {
                            if (c == 1) {
                                adj_ge2[u] &= ~(std::uint64_t{1} << v);
                                adj_ge2[v] &= ~(std::uint64_t{1} << u);
                            }
                            --total_collisions;
                        }
                    }
                }
            }
        }
        recompute_deg_excess();
    }

    void recompute_tables_up_to(int r_limit) {
        for (auto& row : pair_count) {
            row.fill(0);
        }
        adj_ge1.fill(0ULL);
        adj_ge2.fill(0ULL);
        deg_used.fill(0);
        total_collisions = 0;
        deg_excess = 0;
        for (int r = 0; r < r_limit; ++r) {
            add_round_to_tables(r);
        }
    }

    void recompute_deg_excess() {
        int ex = 0;
        for (int u = 0; u < n; ++u) {
            if (deg_used[u] > n - 1) {
                ex += (deg_used[u] - (n - 1));
            }
        }
        deg_excess = ex;
    }

    void build_round_greedy(int r, SplitMix64& rng) {
        std::uint64_t unused = (n == 64) ? ~std::uint64_t{0} : ((std::uint64_t{1} << n) - 1ULL);
        // Order groups randomly or largest first
        std::vector<int> g_order(num_groups);
        std::iota(g_order.begin(), g_order.end(), 0);
        for (int i = num_groups - 1; i > 0; --i) {
            int j = rng.next_int(i + 1);
            std::swap(g_order[i], g_order[j]);
        }

        for (int g : g_order) {
            int sz = group_sizes[g];
            std::uint64_t mask = 0ULL;
            for (int step = 0; step < sz; ++step) {
                int best_p = -1;
                int best_score = 1000000;
                int ties = 0;
                std::uint64_t cand = unused;
                while (cand != 0ULL) {
                    int p = std::countr_zero(cand);
                    cand &= (cand - 1ULL);
                    int coll = std::popcount(adj_ge1[p] & mask);
                    int deg_pen = (deg_used[p] + sz - 1 > n - 1) ? 10 : 0;
                    int score = coll * 100 + deg_pen + (deg_used[p] / 4);
                    if (score < best_score) {
                        best_score = score;
                        best_p = p;
                        ties = 1;
                    } else if (score == best_score) {
                        ++ties;
                        if (rng.next_int(ties) == 0) {
                            best_p = p;
                        }
                    }
                }
                mask |= (std::uint64_t{1} << best_p);
                unused &= ~(std::uint64_t{1} << best_p);
                group_of[r][best_p] = g;
            }
            groups[r][g] = mask;
        }
    }

    // Exact O(1) delta evaluation for swapping p1 and p2 in round r
    int eval_swap_delta_coll(int r, int p1, int p2) const {
        int g1 = group_of[r][p1];
        int g2 = group_of[r][p2];
        if (g1 == g2) {
            return 0;
        }
        std::uint64_t m1 = groups[r][g1] ^ (std::uint64_t{1} << p1);
        std::uint64_t m2 = groups[r][g2] ^ (std::uint64_t{1} << p2);
        int rem = std::popcount(adj_ge2[p1] & m1) + std::popcount(adj_ge2[p2] & m2);
        int add = std::popcount(adj_ge1[p1] & m2) + std::popcount(adj_ge1[p2] & m1);
        return add - rem;
    }

    int eval_swap_delta_deg_excess(int r, int p1, int p2) const {
        int g1 = group_of[r][p1];
        int g2 = group_of[r][p2];
        if (g1 == g2) {
            return 0;
        }
        int k1 = group_sizes[g1];
        int k2 = group_sizes[g2];
        if (k1 == k2) {
            return 0;
        }
        int old_ex = std::max(0, deg_used[p1] - (n - 1)) + std::max(0, deg_used[p2] - (n - 1));
        int new_d1 = deg_used[p1] - (k1 - 1) + (k2 - 1);
        int new_d2 = deg_used[p2] - (k2 - 1) + (k1 - 1);
        int new_ex = std::max(0, new_d1 - (n - 1)) + std::max(0, new_d2 - (n - 1));
        return new_ex - old_ex;
    }

    void update_pair_add(int u, std::uint64_t mask) {
        std::uint64_t tmp = mask;
        while (tmp != 0ULL) {
            int v = std::countr_zero(tmp);
            tmp &= (tmp - 1ULL);
            std::uint8_t c = ++pair_count[u][v];
            pair_count[v][u] = c;
            if (c == 1) {
                adj_ge1[u] |= (std::uint64_t{1} << v);
                adj_ge1[v] |= (std::uint64_t{1} << u);
            } else {
                if (c == 2) {
                    adj_ge2[u] |= (std::uint64_t{1} << v);
                    adj_ge2[v] |= (std::uint64_t{1} << u);
                }
                ++total_collisions;
            }
        }
    }

    void update_pair_rem(int u, std::uint64_t mask) {
        std::uint64_t tmp = mask;
        while (tmp != 0ULL) {
            int v = std::countr_zero(tmp);
            tmp &= (tmp - 1ULL);
            std::uint8_t c = --pair_count[u][v];
            pair_count[v][u] = c;
            if (c == 0) {
                adj_ge1[u] &= ~(std::uint64_t{1} << v);
                adj_ge1[v] &= ~(std::uint64_t{1} << u);
            } else {
                if (c == 1) {
                    adj_ge2[u] &= ~(std::uint64_t{1} << v);
                    adj_ge2[v] &= ~(std::uint64_t{1} << u);
                }
                --total_collisions;
            }
        }
    }

    void apply_swap(int r, int p1, int p2) {
        int g1 = group_of[r][p1];
        int g2 = group_of[r][p2];
        if (g1 == g2) {
            return;
        }
        std::uint64_t m1 = groups[r][g1] ^ (std::uint64_t{1} << p1);
        std::uint64_t m2 = groups[r][g2] ^ (std::uint64_t{1} << p2);

        update_pair_rem(p1, m1);
        update_pair_rem(p2, m2);

        groups[r][g1] = m1 | (std::uint64_t{1} << p2);
        groups[r][g2] = m2 | (std::uint64_t{1} << p1);
        group_of[r][p1] = g2;
        group_of[r][p2] = g1;

        update_pair_add(p1, m2);
        update_pair_add(p2, m1);

        int k1 = group_sizes[g1];
        int k2 = group_sizes[g2];
        if (k1 != k2) {
            int old_ex = std::max(0, deg_used[p1] - (n - 1)) + std::max(0, deg_used[p2] - (n - 1));
            deg_used[p1] += (k2 - k1);
            deg_used[p2] += (k1 - k2);
            int new_ex = std::max(0, deg_used[p1] - (n - 1)) + std::max(0, deg_used[p2] - (n - 1));
            deg_excess += (new_ex - old_ex);
        }
    }

    // 3-cycle rotation: p1 -> g2, p2 -> g3, p3 -> g1
    int eval_3cycle_delta_coll(int r, int p1, int p2, int p3) const {
        int g1 = group_of[r][p1];
        int g2 = group_of[r][p2];
        int g3 = group_of[r][p3];
        if (g1 == g2 || g2 == g3 || g1 == g3) {
            return 1000000;
        }
        std::uint64_t m1 = groups[r][g1] ^ (std::uint64_t{1} << p1);
        std::uint64_t m2 = groups[r][g2] ^ (std::uint64_t{1} << p2);
        std::uint64_t m3 = groups[r][g3] ^ (std::uint64_t{1} << p3);
        int rem = std::popcount(adj_ge2[p1] & m1) +
                  std::popcount(adj_ge2[p2] & m2) +
                  std::popcount(adj_ge2[p3] & m3);
        int add = std::popcount(adj_ge1[p1] & m2) +
                  std::popcount(adj_ge1[p2] & m3) +
                  std::popcount(adj_ge1[p3] & m1);
        return add - rem;
    }

    void apply_3cycle(int r, int p1, int p2, int p3) {
        int g1 = group_of[r][p1];
        int g2 = group_of[r][p2];
        int g3 = group_of[r][p3];
        std::uint64_t m1 = groups[r][g1] ^ (std::uint64_t{1} << p1);
        std::uint64_t m2 = groups[r][g2] ^ (std::uint64_t{1} << p2);
        std::uint64_t m3 = groups[r][g3] ^ (std::uint64_t{1} << p3);

        update_pair_rem(p1, m1);
        update_pair_rem(p2, m2);
        update_pair_rem(p3, m3);

        groups[r][g1] = m1 | (std::uint64_t{1} << p3);
        groups[r][g2] = m2 | (std::uint64_t{1} << p1);
        groups[r][g3] = m3 | (std::uint64_t{1} << p2);
        group_of[r][p1] = g2;
        group_of[r][p2] = g3;
        group_of[r][p3] = g1;

        update_pair_add(p1, m2);
        update_pair_add(p2, m3);
        update_pair_add(p3, m1);

        int k1 = group_sizes[g1];
        int k2 = group_sizes[g2];
        int k3 = group_sizes[g3];
        deg_used[p1] += (k2 - k1);
        deg_used[p2] += (k3 - k2);
        deg_used[p3] += (k1 - k3);
        recompute_deg_excess();
    }

    std::vector<int> extract_collision_free_rounds(int min_keep) const {
        // Compute per-round collision counts
        std::vector<bool> alive(rounds, true);
        int alive_count = rounds;
        std::array<std::array<int, 64>, 64> pc{};
        for (int r = 0; r < rounds; ++r) {
            for (int g = 0; g < num_groups; ++g) {
                std::uint64_t m = groups[r][g];
                while (m != 0ULL) {
                    int u = std::countr_zero(m);
                    m &= (m - 1ULL);
                    std::uint64_t o = m;
                    while (o != 0ULL) {
                        int v = std::countr_zero(o);
                        o &= (o - 1ULL);
                        ++pc[u][v];
                    }
                }
            }
        }

        while (alive_count > 0) {
            int worst_r = -1;
            int worst_coll = 0;
            for (int r = 0; r < rounds; ++r) {
                if (!alive[r]) {
                    continue;
                }
                int rc = 0;
                for (int g = 0; g < num_groups; ++g) {
                    std::uint64_t m = groups[r][g];
                    while (m != 0ULL) {
                        int u = std::countr_zero(m);
                        m &= (m - 1ULL);
                        std::uint64_t o = m;
                        while (o != 0ULL) {
                            int v = std::countr_zero(o);
                            o &= (o - 1ULL);
                            if (pc[u][v] >= 2) {
                                rc += (pc[u][v] - 1);
                            }
                        }
                    }
                }
                if (rc > worst_coll) {
                    worst_coll = rc;
                    worst_r = r;
                }
            }
            if (worst_r == -1) {
                break;  // Remaining rounds are 0-collision!
            }
            alive[worst_r] = false;
            --alive_count;
            if (alive_count < min_keep) {
                return {};
            }
            for (int g = 0; g < num_groups; ++g) {
                std::uint64_t m = groups[worst_r][g];
                while (m != 0ULL) {
                    int u = std::countr_zero(m);
                    m &= (m - 1ULL);
                    std::uint64_t o = m;
                    while (o != 0ULL) {
                        int v = std::countr_zero(o);
                        o &= (o - 1ULL);
                        --pc[u][v];
                    }
                }
            }
        }

        std::vector<int> kept;
        for (int r = 0; r < rounds; ++r) {
            if (alive[r]) {
                kept.push_back(r);
            }
        }
        return kept;
    }

    std::uint64_t hash_rounds(const std::vector<int>& r_indices, const ZobristTable& zt) const {
        std::uint64_t h = 0ULL;
        for (int r : r_indices) {
            for (int g = 0; g < num_groups; ++g) {
                std::uint64_t m = groups[r][g];
                while (m != 0ULL) {
                    int u = std::countr_zero(m);
                    m &= (m - 1ULL);
                    std::uint64_t o = m;
                    while (o != 0ULL) {
                        int v = std::countr_zero(o);
                        o &= (o - 1ULL);
                        h ^= zt.pair_hash[u][v];
                    }
                }
            }
        }
        return h;
    }

    std::string rounds_to_json(const std::vector<int>& r_indices) const {
        std::ostringstream oss;
        oss << "[";
        for (std::size_t ri = 0; ri < r_indices.size(); ++ri) {
            int r = r_indices[ri];
            if (ri > 0) {
                oss << ",";
            }
            oss << "[";
            for (int g = 0; g < num_groups; ++g) {
                if (g > 0) {
                    oss << ",";
                }
                oss << "[";
                std::uint64_t m = groups[r][g];
                bool first = true;
                while (m != 0ULL) {
                    int u = std::countr_zero(m);
                    m &= (m - 1ULL);
                    if (!first) {
                        oss << ",";
                    }
                    oss << u;
                    first = false;
                }
                oss << "]";
            }
            oss << "]";
        }
        oss << "]";
        return oss.str();
    }
};

struct SharedResults {
    std::mutex mtx;
    std::atomic<bool> found_exact{false};
    int best_collisions = 1000000;
    int best_deg_excess = 1000000;
    std::string best_json;
    std::unordered_set<std::uint64_t> seen_prefix_hashes;
    std::vector<std::string> exported_prefixes;
    ZobristTable zobrist;
};

void polish_local(SearchState& st, SplitMix64& rng, int max_idle_steps) {
    int idle = 0;
    while (idle < max_idle_steps && (st.total_collisions > 0 || st.deg_excess > 0)) {
        // Collect players involved in collisions or degree excess
        std::vector<int> hot_players;
        for (int u = 0; u < st.n; ++u) {
            if (st.adj_ge2[u] != 0ULL || st.deg_used[u] > st.n - 1) {
                hot_players.push_back(u);
            }
        }
        if (hot_players.empty()) {
            break;
        }
        int p1 = hot_players[rng.next_int(static_cast<int>(hot_players.size()))];
        int r = rng.next_int(st.rounds);
        int g1 = st.group_of[r][p1];

        // Best-of-sample 2-swap in round r
        int best_p2 = -1;
        int best_dc = 1000000;
        int best_dx = 1000000;
        for (int p2 = 0; p2 < st.n; ++p2) {
            if (st.group_of[r][p2] == g1) {
                continue;
            }
            int dc = st.eval_swap_delta_coll(r, p1, p2);
            int dx = st.eval_swap_delta_deg_excess(r, p1, p2);
            if (dc + dx * 4 < best_dc + best_dx * 4) {
                best_dc = dc;
                best_dx = dx;
                best_p2 = p2;
            }
        }

        if (best_p2 != -1 && (best_dc + best_dx * 4 < 0 || (best_dc == 0 && best_dx == 0 && rng.next_int(3) == 0))) {
            st.apply_swap(r, p1, best_p2);
            if (best_dc + best_dx < 0) {
                idle = 0;
            } else {
                ++idle;
            }
            continue;
        }

        // Try 3-cycle rotation if num_groups >= 3
        if (st.num_groups >= 3) {
            int p2 = rng.next_int(st.n);
            int p3 = rng.next_int(st.n);
            if (st.group_of[r][p2] != g1 && st.group_of[r][p3] != g1 &&
                st.group_of[r][p2] != st.group_of[r][p3]) {
                int dc3 = st.eval_3cycle_delta_coll(r, p1, p2, p3);
                if (dc3 < 0) {
                    st.apply_3cycle(r, p1, p2, p3);
                    idle = 0;
                    continue;
                }
            }
        }
        ++idle;
    }
}

void worker_loop(
    int tid,
    const Config& cfg,
    SharedResults& shared,
    std::chrono::steady_clock::time_point deadline
) {
    SplitMix64 rng(cfg.seed + static_cast<std::uint64_t>(tid + 1) * 0x9e3779b97f4a7c15ULL);
    SearchState st;
    st.init(cfg.participants, cfg.group_sizes, cfg.rounds, rng);

    std::vector<int> all_rounds(cfg.rounds);
    std::iota(all_rounds.begin(), all_rounds.end(), 0);
    int min_prefix = std::max(1, cfg.rounds - 2);

    std::uint64_t iter = 0;
    while (!shared.found_exact.load(std::memory_order_relaxed)) {
        if ((iter & 31ULL) == 0ULL && std::chrono::steady_clock::now() >= deadline) {
            break;
        }
        ++iter;

        polish_local(st, rng, 200);

        if (st.total_collisions == 0 && st.deg_excess == 0) {
            std::lock_guard<std::mutex> lock(shared.mtx);
            shared.best_collisions = 0;
            shared.best_deg_excess = 0;
            shared.best_json = st.rounds_to_json(all_rounds);
            shared.found_exact.store(true, std::memory_order_relaxed);
            return;
        }

        // Record best state & collision-free prefixes
        if (st.total_collisions <= cfg.rounds + 2) {
            auto kept = st.extract_collision_free_rounds(min_prefix);
            std::uint64_t ph = kept.empty() ? 0ULL : st.hash_rounds(kept, shared.zobrist);
            std::lock_guard<std::mutex> lock(shared.mtx);
            if (st.total_collisions < shared.best_collisions ||
                (st.total_collisions == shared.best_collisions && st.deg_excess < shared.best_deg_excess)) {
                shared.best_collisions = st.total_collisions;
                shared.best_deg_excess = st.deg_excess;
                shared.best_json = st.rounds_to_json(all_rounds);
            }
            if (!kept.empty() && static_cast<int>(shared.exported_prefixes.size()) < cfg.max_prefixes) {
                if (shared.seen_prefix_hashes.insert(ph).second) {
                    shared.exported_prefixes.push_back(st.rounds_to_json(kept));
                }
            }
        } else if ((iter & 63ULL) == 0ULL) {
            std::lock_guard<std::mutex> lock(shared.mtx);
            if (st.total_collisions < shared.best_collisions) {
                shared.best_collisions = st.total_collisions;
                shared.best_deg_excess = st.deg_excess;
                shared.best_json = st.rounds_to_json(all_rounds);
            }
        }

        // Cross-round ejection chain OR 2-round ruin-and-recreate
        if (cfg.rounds >= 2 && (iter % 4ULL == 0ULL)) {
            int r1 = rng.next_int(cfg.rounds);
            int r2 = rng.next_int(cfg.rounds - 1);
            if (r2 >= r1) {
                ++r2;
            }
            // Save backup if ruin worsens dramatically
            auto saved_groups_1 = st.groups[r1];
            auto saved_groups_2 = st.groups[r2];
            auto saved_gof_1 = st.group_of[r1];
            auto saved_gof_2 = st.group_of[r2];
            int prev_score = st.total_collisions + st.deg_excess * 4;

            st.remove_round_from_tables(r1);
            st.remove_round_from_tables(r2);
            st.build_round_greedy(r1, rng);
            st.add_round_to_tables(r1);
            st.build_round_greedy(r2, rng);
            st.add_round_to_tables(r2);
            polish_local(st, rng, 150);

            int new_score = st.total_collisions + st.deg_excess * 4;
            if (new_score > prev_score + 4 && rng.next_int(4) != 0) {
                // Revert ruin
                st.remove_round_from_tables(r1);
                st.remove_round_from_tables(r2);
                st.groups[r1] = saved_groups_1;
                st.groups[r2] = saved_groups_2;
                st.group_of[r1] = saved_gof_1;
                st.group_of[r2] = saved_gof_2;
                st.add_round_to_tables(r1);
                st.add_round_to_tables(r2);
            }
        } else {
            // Kick / ejection chain: pick a colliding pair and force a swap, then repair
            int r = rng.next_int(cfg.rounds);
            int p1 = rng.next_int(cfg.participants);
            int p2 = rng.next_int(cfg.participants);
            if (st.group_of[r][p1] != st.group_of[r][p2]) {
                st.apply_swap(r, p1, p2);
            }
        }
    }
}

bool parse_args(int argc, char** argv, Config& cfg) {
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        auto need_val = [&](const std::string& flag) -> std::string {
            if (i + 1 >= argc) {
                std::cerr << "Missing value for " << flag << "\n";
                std::exit(1);
            }
            return argv[++i];
        };
        if (arg == "--participants") {
            cfg.participants = std::stoi(need_val(arg));
        } else if (arg == "--group-sizes") {
            std::string s = need_val(arg);
            std::stringstream ss(s);
            std::string item;
            while (std::getline(ss, item, ',')) {
                if (!item.empty()) {
                    cfg.group_sizes.push_back(std::stoi(item));
                }
            }
        } else if (arg == "--rounds") {
            cfg.rounds = std::stoi(need_val(arg));
        } else if (arg == "--threads") {
            cfg.threads = std::max(1, std::stoi(need_val(arg)));
        } else if (arg == "--time") {
            cfg.time_limit_sec = std::stod(need_val(arg));
        } else if (arg == "--seed") {
            cfg.seed = std::stoull(need_val(arg));
        } else if (arg == "--export-jsonl") {
            cfg.export_jsonl = need_val(arg);
        } else if (arg == "--export-best") {
            cfg.export_best = need_val(arg);
        } else if (arg == "--max-prefixes") {
            cfg.max_prefixes = std::max(1, std::stoi(need_val(arg)));
        } else {
            std::cerr << "Unknown argument: " << arg << "\n";
            return false;
        }
    }
    if (cfg.participants <= 0 || cfg.participants > 64 || cfg.rounds <= 0 || cfg.group_sizes.empty()) {
        std::cerr << "Invalid participants/rounds/group_sizes\n";
        return false;
    }
    int sum_sizes = std::accumulate(cfg.group_sizes.begin(), cfg.group_sizes.end(), 0);
    if (sum_sizes != cfg.participants) {
        std::cerr << "Sum of group sizes (" << sum_sizes << ") != participants (" << cfg.participants << ")\n";
        return false;
    }
    return true;
}

}  // namespace sgp

int main(int argc, char** argv) {
    sgp::Config cfg;
    if (!sgp::parse_args(argc, argv, cfg)) {
        return 1;
    }

    sgp::SharedResults shared;
    auto start = std::chrono::steady_clock::now();
    auto deadline = start + std::chrono::duration_cast<std::chrono::steady_clock::duration>(
        std::chrono::duration<double>(cfg.time_limit_sec)
    );

    std::vector<std::thread> workers;
    workers.reserve(static_cast<std::size_t>(cfg.threads));
    for (int t = 0; t < cfg.threads; ++t) {
        workers.emplace_back(sgp::worker_loop, t, std::cref(cfg), std::ref(shared), deadline);
    }
    for (auto& w : workers) {
        w.join();
    }

    if (!cfg.export_best.empty() && !shared.best_json.empty()) {
        std::ofstream out(cfg.export_best);
        out << shared.best_json << "\n";
    }
    if (!cfg.export_jsonl.empty()) {
        std::ofstream out(cfg.export_jsonl);
        for (const auto& pjson : shared.exported_prefixes) {
            out << "{\"rounds\":" << pjson << "}\n";
        }
    }

    std::cout << "DONE exact=" << (shared.found_exact.load() ? 1 : 0)
              << " best_collisions=" << shared.best_collisions
              << " best_deg_excess=" << shared.best_deg_excess
              << " prefixes=" << shared.exported_prefixes.size() << "\n";
    return shared.found_exact.load() ? 0 : 2;
}
