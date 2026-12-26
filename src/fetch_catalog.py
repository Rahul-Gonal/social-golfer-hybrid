#!/usr/bin/env python3
"""Fetch live solveopenproblems.com Social Golfer catalog and merge 2026 paper targets."""

from __future__ import annotations

import json
import math
import pathlib
import re
import sys
import urllib.error
import urllib.request
from typing import Any


ROOT_DIR = pathlib.Path(__file__).resolve().parent.parent
CACHE_DIR = ROOT_DIR / ".cache" / "briefs"
CATALOG_PATH = ROOT_DIR / "catalog" / "sgp_targets.json"
RECORDS_DIR = ROOT_DIR / "records"
RESULTS_DIR = ROOT_DIR / "results"

LIVE_SEARCH_URL = "https://solveopenproblems.com/problems?q=Social+Golfer"
LIVE_API_LIST_URL = "https://solveopenproblems.com/api/v1/problems?q=Social+Golfer"
LIVE_API_DETAIL_URL = "https://solveopenproblems.com/api/v1/problems/{slug}"
LIVE_BRIEF_URL = "https://solveopenproblems.com/problems/{slug}/brief.txt"
LIVE_INSTANCE_URL = "https://solveopenproblems.com/problems/{slug}/instance.json"


# Complete built-in catalog from Miller, Valkov & Abel (Symmetry 2026, 18, 269, Tables 4 & 8)
PAPER_TARGETS: list[dict[str, Any]] = [
    # Small-order 1-round gap targets (Miller, Valkov & Abel 2026, Tables S3-S5 & Table 8)
    {
        "slug": "sga-13-3-1-k34",
        "cluster": "small-gaps",
        "participants": 13,
        "group_sizes": [3] * 3 + [4] * 1,
        "paper_best": 4,
        "paper_bound": 5,
    },
    {
        "slug": "sga-14-2-2-k34",
        "cluster": "small-gaps",
        "participants": 14,
        "group_sizes": [3] * 2 + [4] * 2,
        "paper_best": 4,
        "paper_bound": 5,
    },
    {
        "slug": "sga-16-4-1-k34",
        "cluster": "small-gaps-s3",
        "participants": 16,
        "group_sizes": [3] * 4 + [4] * 1,
        "paper_best": 5,
        "paper_bound": 6,
    },
    {
        "slug": "sga-17-3-2-k34",
        "cluster": "small-gaps-s3",
        "participants": 17,
        "group_sizes": [3] * 3 + [4] * 2,
        "paper_best": 5,
        "paper_bound": 6,
    },
    {
        "slug": "sga-18-2-3-k34",
        "cluster": "small-gaps-s3",
        "participants": 18,
        "group_sizes": [3] * 2 + [4] * 3,
        "paper_best": 5,
        "paper_bound": 6,
    },
    {
        "slug": "sga-19-1-4-k34",
        "cluster": "small-gaps-s3",
        "participants": 19,
        "group_sizes": [3] * 1 + [4] * 4,
        "paper_best": 5,
        "paper_bound": 6,
    },
    {
        "slug": "sga-22-3-2-k45",
        "cluster": "small-gaps",
        "participants": 22,
        "group_sizes": [4] * 3 + [5] * 2,
        "paper_best": 5,
        "paper_bound": 6,
    },
    {
        "slug": "sga-23-2-3-k45",
        "cluster": "small-gaps",
        "participants": 23,
        "group_sizes": [4] * 2 + [5] * 3,
        "paper_best": 5,
        "paper_bound": 6,
    },
    # Positive control (closed at R=9 in later record, paper Table 4 had best=8, bound=9)
    {
        "slug": "social-golfer-35-5-3",
        "cluster": "positive-control",
        "participants": 35,
        "group_sizes": [4] * 5 + [5] * 3,
        "paper_best": 8,
        "paper_bound": 9,
        "positive_control": True,
    },
    # Cluster 1 (v_sup = 40, K=(4,5), 8 -> 9)
    {
        "slug": "social-golfer-36-4-4",
        "cluster": "cluster-1",
        "participants": 36,
        "group_sizes": [4] * 4 + [5] * 4,
        "paper_best": 8,
        "paper_bound": 9,
    },
    {
        "slug": "social-golfer-37-3-5",
        "cluster": "cluster-1",
        "participants": 37,
        "group_sizes": [4] * 3 + [5] * 5,
        "paper_best": 8,
        "paper_bound": 9,
    },
    {
        "slug": "social-golfer-38-2-6",
        "cluster": "cluster-1",
        "participants": 38,
        "group_sizes": [4] * 2 + [5] * 6,
        "paper_best": 8,
        "paper_bound": 9,
    },
    {
        "slug": "social-golfer-39-1-7",
        "cluster": "cluster-1",
        "participants": 39,
        "group_sizes": [4] * 1 + [5] * 7,
        "paper_best": 8,
        "paper_bound": 9,
    },
    {
        "slug": "sgp-40-5",
        "cluster": "cluster-1",
        "participants": 40,
        "group_sizes": [5] * 8,
        "paper_best": 8,
        "paper_bound": 9,
        "uniform_parent": True,
    },
    {
        "slug": "sga-41-4-5-k45",
        "cluster": "small-gaps",
        "participants": 41,
        "group_sizes": [4] * 4 + [5] * 5,
        "paper_best": 9,
        "paper_bound": 10,
    },
    # Cluster 2 (v_sup = 35, K=(4,5), 7 -> 8)
    {
        "slug": "social-golfer-31-4-3",
        "cluster": "cluster-2",
        "participants": 31,
        "group_sizes": [4] * 4 + [5] * 3,
        "paper_best": 7,
        "paper_bound": 8,
    },
    {
        "slug": "social-golfer-32-3-4",
        "cluster": "cluster-2",
        "participants": 32,
        "group_sizes": [4] * 3 + [5] * 4,
        "paper_best": 7,
        "paper_bound": 8,
    },
    {
        "slug": "social-golfer-33-2-5",
        "cluster": "cluster-2",
        "participants": 33,
        "group_sizes": [4] * 2 + [5] * 5,
        "paper_best": 7,
        "paper_bound": 8,
    },
    {
        "slug": "social-golfer-34-1-6",
        "cluster": "cluster-2",
        "participants": 34,
        "group_sizes": [4] * 1 + [5] * 6,
        "paper_best": 7,
        "paper_bound": 8,
    },
    {
        "slug": "sgp-35-5",
        "cluster": "cluster-2",
        "participants": 35,
        "group_sizes": [5] * 7,
        "paper_best": 7,
        "paper_bound": 8,
        "uniform_parent": True,
    },
    # Cluster 3 (v_sup = 30, K=(4,5), 5/6 -> 7)
    {
        "slug": "social-golfer-25-5-1",
        "cluster": "cluster-3",
        "participants": 25,
        "group_sizes": [4] * 5 + [5] * 1,
        "paper_best": 5,
        "paper_bound": 7,
    },
    {
        "slug": "social-golfer-26-4-2",
        "cluster": "cluster-3",
        "participants": 26,
        "group_sizes": [4] * 4 + [5] * 2,
        "paper_best": 5,
        "paper_bound": 7,
    },
    {
        "slug": "social-golfer-27-3-3",
        "cluster": "cluster-3",
        "participants": 27,
        "group_sizes": [4] * 3 + [5] * 3,
        "paper_best": 6,
        "paper_bound": 7,
    },
    {
        "slug": "social-golfer-28-2-4",
        "cluster": "cluster-3",
        "participants": 28,
        "group_sizes": [4] * 2 + [5] * 4,
        "paper_best": 6,
        "paper_bound": 7,
    },
    {
        "slug": "social-golfer-29-1-5",
        "cluster": "cluster-3",
        "participants": 29,
        "group_sizes": [4] * 1 + [5] * 5,
        "paper_best": 6,
        "paper_bound": 7,
    },
    {
        "slug": "sgp-30-5",
        "cluster": "cluster-3",
        "participants": 30,
        "group_sizes": [5] * 6,
        "paper_best": 6,
        "paper_bound": 7,
        "uniform_parent": True,
    },
    # Cluster 4 (v_sup = 36, K=(5,6), 2/3 -> 7)
    {
        "slug": "sga-31-5-1-k56",
        "cluster": "cluster-4",
        "participants": 31,
        "group_sizes": [5] * 5 + [6] * 1,
        "paper_best": 2,
        "paper_bound": 7,
    },
    {
        "slug": "sga-32-4-2-k56",
        "cluster": "cluster-4",
        "participants": 32,
        "group_sizes": [5] * 4 + [6] * 2,
        "paper_best": 3,
        "paper_bound": 7,
    },
    {
        "slug": "sga-33-3-3-k56",
        "cluster": "cluster-4",
        "participants": 33,
        "group_sizes": [5] * 3 + [6] * 3,
        "paper_best": 3,
        "paper_bound": 7,
    },
    {
        "slug": "sga-34-2-4-k56",
        "cluster": "cluster-4",
        "participants": 34,
        "group_sizes": [5] * 2 + [6] * 4,
        "paper_best": 3,
        "paper_bound": 7,
    },
    {
        "slug": "sga-35-1-5-k56",
        "cluster": "cluster-4",
        "participants": 35,
        "group_sizes": [5] * 1 + [6] * 5,
        "paper_best": 3,
        "paper_bound": 7,
    },
    {
        "slug": "sgp-36-6",
        "cluster": "cluster-4",
        "participants": 36,
        "group_sizes": [6] * 6,
        "paper_best": 3,
        "paper_bound": 6,
        "uniform_parent": True,
    },
    # Cluster B (v_sup = 50, K=(4,5), Table 4 & 8)
    {
        "slug": "sga-42-8-2-k45",
        "cluster": "cluster-b",
        "participants": 42,
        "group_sizes": [4] * 8 + [5] * 2,
        "paper_best": 8,
        "paper_bound": 12,
    },
    {
        "slug": "sga-43-7-3-k45",
        "cluster": "cluster-b",
        "participants": 43,
        "group_sizes": [4] * 7 + [5] * 3,
        "paper_best": 8,
        "paper_bound": 12,
    },
    {
        "slug": "sga-44-6-4-k45",
        "cluster": "cluster-b",
        "participants": 44,
        "group_sizes": [4] * 6 + [5] * 4,
        "paper_best": 8,
        "paper_bound": 12,
    },
    {
        "slug": "sga-45-5-5-k45",
        "cluster": "cluster-b",
        "participants": 45,
        "group_sizes": [4] * 5 + [5] * 5,
        "paper_best": 8,
        "paper_bound": 12,
    },
    {
        "slug": "sga-46-4-6-k45",
        "cluster": "cluster-b",
        "participants": 46,
        "group_sizes": [4] * 4 + [5] * 6,
        "paper_best": 8,
        "paper_bound": 12,
    },
    {
        "slug": "sga-47-3-7-k45",
        "cluster": "cluster-b",
        "participants": 47,
        "group_sizes": [4] * 3 + [5] * 7,
        "paper_best": 8,
        "paper_bound": 12,
    },
    {
        "slug": "sga-48-2-8-k45",
        "cluster": "cluster-b",
        "participants": 48,
        "group_sizes": [4] * 2 + [5] * 8,
        "paper_best": 8,
        "paper_bound": 12,
    },
    {
        "slug": "sga-49-1-9-k45",
        "cluster": "cluster-b",
        "participants": 49,
        "group_sizes": [4] * 1 + [5] * 9,
        "paper_best": 9,
        "paper_bound": 12,
    },
    {
        "slug": "sgp-50-5",
        "cluster": "cluster-b",
        "participants": 50,
        "group_sizes": [5] * 10,
        "paper_best": 9,
        "paper_bound": 12,
        "uniform_parent": True,
    },
    # Cluster C (Uniform SGP(60, 6), Table 4)
    {
        "slug": "sgp-60-6",
        "cluster": "cluster-c",
        "participants": 60,
        "group_sizes": [6] * 10,
        "paper_best": 7,
        "paper_bound": 11,
        "uniform_parent": True,
    },
]


def compute_bounds(participants: int, group_sizes: list[int]) -> dict[str, int]:
    """Compute exact combinatorial pair and degree bounds."""
    pairs_per_round = sum(math.comb(k, 2) for k in group_sizes)
    r_pair = math.comb(participants, 2) // pairs_per_round
    min_deg = min(k - 1 for k in group_sizes)
    r_degree = (participants - 1) // min_deg
    r_max = min(r_pair, r_degree)
    return {
        "pairs_per_round": pairs_per_round,
        "total_pairs": math.comb(participants, 2),
        "r_pair": r_pair,
        "r_degree": r_degree,
        "r_max": r_max,
    }


def _http_get(url: str, timeout: int = 12) -> bytes | None:
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "social-golfer-universal/1.0 (+https://solveopenproblems.com)"},
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            if resp.status == 200:
                return resp.read()
    except (urllib.error.URLError, urllib.error.HTTPError, TimeoutError, OSError):
        return None
    return None


def _parse_slug_params(slug: str) -> tuple[int, list[int]] | None:
    m = re.fullmatch(r"social-golfer-(\d+)-(\d+)-(\d+)", slug)
    if m:
        n, fours, fives = int(m.group(1)), int(m.group(2)), int(m.group(3))
        if 4 * fours + 5 * fives == n:
            return n, [4] * fours + [5] * fives
    return None


def fetch_live_site_targets() -> tuple[dict[str, dict[str, Any]], bool]:
    """Query solveopenproblems.com for Social Golfer slugs and cache briefs/instances."""
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    discovered: dict[str, dict[str, Any]] = {}
    online = False

    slugs: set[str] = set()
    api_items: dict[str, dict[str, Any]] = {}

    raw_api = _http_get(LIVE_API_LIST_URL)
    if raw_api is not None:
        online = True
        try:
            payload = json.loads(raw_api.decode("utf-8", "replace"))
            for item in payload.get("items", []):
                slug = item.get("id")
                if isinstance(slug, str) and slug.startswith("social-golfer-"):
                    slugs.add(slug)
                    api_items[slug] = item
        except json.JSONDecodeError:
            pass

    raw_html = _http_get(LIVE_SEARCH_URL)
    if raw_html is not None:
        online = True
        html_text = raw_html.decode("utf-8", "replace")
        for slug in re.findall(r"social-golfer-[a-z0-9-]+", html_text):
            slugs.add(slug)

    for slug in sorted(slugs):
        slug_dir = CACHE_DIR / slug
        slug_dir.mkdir(parents=True, exist_ok=True)

        detail: dict[str, Any] = {}
        raw_detail = _http_get(LIVE_API_DETAIL_URL.format(slug=slug))
        if raw_detail is not None:
            try:
                detail = json.loads(raw_detail.decode("utf-8", "replace"))
            except json.JSONDecodeError:
                detail = {}

        # Try direct brief.txt / instance.json endpoints; otherwise synthesize from API detail
        raw_brief = _http_get(LIVE_BRIEF_URL.format(slug=slug))
        if raw_brief is not None:
            (slug_dir / "brief.txt").write_bytes(raw_brief)
        elif detail:
            spec = detail.get("spec", {})
            rec = detail.get("record", {})
            brief_lines = [
                f"slug: {slug}",
                f"title: {detail.get('title', '')}",
                f"statement: {detail.get('statement', '')}",
                f"format: {spec.get('submission', {}).get('format', '')}",
                f"best: {rec.get('best')} (holder: {rec.get('holder')})",
                f"bound: {rec.get('bound', {}).get('value')}",
                f"points: {detail.get('points')}",
            ]
            (slug_dir / "brief.txt").write_text("\n".join(brief_lines) + "\n", encoding="utf-8")

        raw_inst = _http_get(LIVE_INSTANCE_URL.format(slug=slug))
        if raw_inst is not None:
            (slug_dir / "instance.json").write_bytes(raw_inst)
        elif detail:
            (slug_dir / "instance.json").write_text(
                json.dumps(detail, indent=2) + "\n", encoding="utf-8"
            )

        parsed = _parse_slug_params(slug)
        if parsed is None:
            continue
        participants, group_sizes = parsed

        item = api_items.get(slug, {})
        rec = detail.get("record") or item.get("record") or {}
        best_raw = rec.get("best")
        try:
            site_best = int(best_raw) if best_raw is not None else None
        except (TypeError, ValueError):
            site_best = None

        bound_raw = rec.get("bound", {}).get("value") if isinstance(rec.get("bound"), dict) else None
        try:
            site_bound = int(bound_raw) if bound_raw is not None else None
        except (TypeError, ValueError):
            site_bound = None

        points = detail.get("points") or item.get("pointsMax")

        discovered[slug] = {
            "slug": slug,
            "participants": participants,
            "group_sizes": group_sizes,
            "site_best": site_best,
            "site_bound": site_bound,
            "points": points,
            "holder": rec.get("holder"),
            "on_site": True,
        }

    return discovered, online


def _local_best_rounds(slug: str) -> int:
    """Return highest round count recorded locally in records/ or results/."""
    best = 0
    rec_file = RECORDS_DIR / f"{slug}.txt"
    if rec_file.exists():
        try:
            data = json.loads(rec_file.read_text(encoding="utf-8"))
            if isinstance(data, list):
                best = max(best, len(data))
        except (OSError, json.JSONDecodeError):
            pass
    if RESULTS_DIR.exists():
        for p in RESULTS_DIR.glob(f"BEST_{slug}_R*.json"):
            m = re.search(r"_R(\d+)\.json$", p.name)
            if m:
                best = max(best, int(m.group(1)))
    return best


def build_catalog(offline_only: bool = False) -> dict[str, Any]:
    """Build and write catalog/sgp_targets.json."""
    live_map: dict[str, dict[str, Any]] = {}
    online = False
    if not offline_only:
        live_map, online = fetch_live_site_targets()

    merged: dict[str, dict[str, Any]] = {}

    for entry in PAPER_TARGETS:
        slug = entry["slug"]
        participants = entry["participants"]
        group_sizes = list(entry["group_sizes"])
        bounds = compute_bounds(participants, group_sizes)
        live = live_map.get(slug)

        on_site = live is not None
        current_best = max(entry["paper_best"], _local_best_rounds(slug))
        if live and live.get("site_best") is not None:
            current_best = max(current_best, live["site_best"])

        paper_bound = entry["paper_bound"]
        site_bound = live.get("site_bound") if live else None
        bound = min(bounds["r_max"], paper_bound)
        if site_bound is not None:
            bound = min(bound, site_bound)

        status = "CLOSED" if current_best >= bound else "OPEN"
        merged[slug] = {
            "slug": slug,
            "cluster": entry["cluster"],
            "participants": participants,
            "group_sizes": group_sizes,
            "current_best": current_best,
            "paper_best": entry["paper_best"],
            "site_best": live.get("site_best") if live else None,
            "bound": bound,
            "r_pair": bounds["r_pair"],
            "r_degree": bounds["r_degree"],
            "r_max": bounds["r_max"],
            "pairs_per_round": bounds["pairs_per_round"],
            "total_pairs": bounds["total_pairs"],
            "points": live.get("points") if live else None,
            "holder": live.get("holder") if live else None,
            "on_site": on_site,
            "uniform_parent": bool(entry.get("uniform_parent", False)),
            "positive_control": bool(entry.get("positive_control", False)),
            "status": status,
        }

    # Include any extra live site problems not in the 4 paper clusters
    for slug, live in live_map.items():
        if slug in merged:
            continue
        participants = live["participants"]
        group_sizes = list(live["group_sizes"])
        bounds = compute_bounds(participants, group_sizes)
        current_best = live.get("site_best") or 0
        bound = bounds["r_max"]
        if live.get("site_bound") is not None:
            bound = min(bound, live["site_bound"])
        status = "CLOSED" if current_best >= bound else "OPEN"
        merged[slug] = {
            "slug": slug,
            "cluster": "site-extra",
            "participants": participants,
            "group_sizes": group_sizes,
            "current_best": current_best,
            "paper_best": None,
            "site_best": live.get("site_best"),
            "bound": bound,
            "r_pair": bounds["r_pair"],
            "r_degree": bounds["r_degree"],
            "r_max": bounds["r_max"],
            "pairs_per_round": bounds["pairs_per_round"],
            "total_pairs": bounds["total_pairs"],
            "points": live.get("points"),
            "holder": live.get("holder"),
            "on_site": True,
            "uniform_parent": False,
            "positive_control": False,
            "status": status,
        }

    targets_list = sorted(
        merged.values(),
        key=lambda t: (t["participants"], len(t["group_sizes"]), t["slug"]),
    )
    catalog = {
        "source": LIVE_SEARCH_URL,
        "live_sync_ok": online,
        "total_targets": len(targets_list),
        "open_targets": sum(1 for t in targets_list if t["status"] == "OPEN"),
        "targets": targets_list,
    }

    CATALOG_PATH.parent.mkdir(parents=True, exist_ok=True)
    CATALOG_PATH.write_text(json.dumps(catalog, indent=2) + "\n", encoding="utf-8")
    return catalog


def main(argv: list[str] | None = None) -> int:
    offline_only = "--offline" in (argv or sys.argv[1:])
    catalog = build_catalog(offline_only=offline_only)
    print(
        f"Catalog written to {CATALOG_PATH}: "
        f"{catalog['total_targets']} targets ({catalog['open_targets']} OPEN, "
        f"live_sync_ok={catalog['live_sync_ok']})"
    )
    for t in catalog["targets"]:
        print(
            f"  {t['slug']:22s} N={t['participants']:2d} sizes={t['group_sizes']} "
            f"best={t['current_best']} bound={t['bound']} (r_max={t['r_max']}) "
            f"on_site={str(t['on_site']):5s} [{t['status']}]"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
