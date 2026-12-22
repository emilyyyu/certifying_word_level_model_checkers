# BTOR2 Certification for ABC

This directory extends [Berkeley ABC](https://github.com/berkeley-abc/abc) to produce **BTOR2** safety witness circuits and counterexample traces, building directly on AIGER witness circuits.

## Architecture

1. **Bit-blasting (`btor2abc bitblast`)**: Lowers a word-level `model.btor2` to an all-zero-initial-state binary AIGER circuit (`model.aig`) together with a bit-level correspondence map (`model.map`).
   - Supports standard BTOR2 bit-vector operators (arithmetic, signed/unsigned division/remainder/modulo, shifts/rotates, comparisons, overflow predicates, slices, extensions, reductions, negative IDs), environment `constraint`s (folded via an auxiliary `c_viol` latch), constant/symbolic/uninitialized/free states (using an auxiliary `f_init` latch when needed), multiple `bad` properties, and small-index bit-vector arrays (index width $\le 10$).
2. **AIGER Witness Circuit Export (`patches/abc-pdr-witness.patch`)**: Extends ABC's `pdr` command with `-W <witness.aig>`, exporting a binary AIGER witness circuit whose output is the disjunction of the original bad property and the PDR inductive invariant's blocked cubes. Combinational preprocessing commands that preserve primary inputs and latches (e.g., `dc2; balance`) are also supported.
3. **Witness Lifting (`btor2abc lift` / `btor2abc lift-cex`)**:
   - **Safe (`unsat`)**: Maps the AIGER witness circuit back onto the original word-level BTOR2 model with explicit `=ID` simulation mappings, substituting `c_viol = 0` for folded constraints and adding `~f_init /\ (s != init_expr)` guards when non-constant initial expressions are present.
   - **Unsafe (`sat`)**: Lifts ABC's AIGER 1.9 counterexample (`write_cex -a`) back to a BTOR2 trace checked by `btorsim`.

## Build

```bash
cd abc
make
```

This builds `bin/btor2abc` (zero external dependencies, C++17) and clones, patches, and builds `bin/abc`.

## Usage

```bash
# Single output path (writes BTOR2 witness circuit on unsat, trace on sat)
./scripts/abc-cert model.btor2 witness.btor2

# Separate SAT and UNSAT output paths
./scripts/abc-cert model.btor2 out.cex out.wit.btor2

# With combinational AIG preprocessing before PDR
./scripts/abc-cert model.btor2 out.cex out.wit.btor2 --preproc "dc2; balance"
```

### Standalone Lifting of Existing AIGER Witness Circuits

```bash
./bin/btor2abc bitblast model.btor2 model.aig model.map
./bin/abc -c "read_aiger model.aig; pdr -W witness.aig"
./bin/btor2abc lift model.btor2 model.map witness.aig witness.btor2
```
