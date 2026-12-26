CXX ?= clang++
CXXFLAGS ?= -std=c++23 -O3 -march=native -Wall -Wextra -Werror -pthread
ASANFLAGS ?= -std=c++23 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pthread
PYTHON ?= python3

.PHONY: all asan verify test catalog sweep clean

all: build/sgp_bitmask_search

build/sgp_bitmask_search: src/sgp_bitmask_search.cpp
	@mkdir -p build
	$(CXX) $(CXXFLAGS) $< -o $@

asan: build/sgp_bitmask_asan

build/sgp_bitmask_asan: src/sgp_bitmask_search.cpp
	@mkdir -p build
	$(CXX) $(ASANFLAGS) $< -o $@

verify:
	$(PYTHON) verifier/verify_all.py

test: all asan verify
	$(PYTHON) tests/test_suite.py

catalog:
	$(PYTHON) src/fetch_catalog.py

sweep: all
	$(PYTHON) src/run_suite.py --all-open --budget-per-target 180 --workers 8

clean:
	rm -rf build/*.o build/sgp_bitmask_search build/sgp_bitmask_asan
