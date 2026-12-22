CXX ?= c++
CXXFLAGS ?= -O2 -std=c++17 -Wall -Wextra
JOBS ?= 8
ABC_REPO ?= https://github.com/berkeley-abc/abc.git
ABC_DIR ?= build/abc

.PHONY: all btor2abc abc clean

all: btor2abc abc

bin:
	mkdir -p bin

btor2abc: bin/btor2abc

bin/btor2abc: src/btor2abc.cpp | bin
	$(CXX) $(CXXFLAGS) $< -o $@

abc: bin/abc

bin/abc: patches/abc-pdr-witness.patch | bin
	@if [ ! -d "$(ABC_DIR)" ]; then \
		mkdir -p build && git clone --depth 1 $(ABC_REPO) $(ABC_DIR); \
	fi
	@cd $(ABC_DIR) && (git apply --reverse --check ../../patches/abc-pdr-witness.patch 2>/dev/null || git apply ../../patches/abc-pdr-witness.patch)
	$(MAKE) -C $(ABC_DIR) -j$(JOBS) abc
	cp $(ABC_DIR)/abc bin/abc

clean:
	rm -rf bin build
