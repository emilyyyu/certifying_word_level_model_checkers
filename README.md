# Certifying Word-Level Hardware Model Checkers

Patches, wrappers, and build instructions for generating word-level BTOR2 safety
witness circuits from **Pono**, **AVR**, and **ABC**.

## Overview

| Solver   | Upstream Repository                        | Pinned Commit                              | Patch / Script                       | Certified Modes                                                                                 |
| -------- | ------------------------------------------ | ------------------------------------------ | ------------------------------------ | ----------------------------------------------------------------------------------------------- |
| **Pono** | `https://github.com/stanford-centaur/pono` | `fe3f751590262d12e420ea810af7d22eb74020c5` | `scripts/apply_pono_certificates.sh` | `ic3bits`, `ind`, `ic3ia --ceg-bv-arith`                                                        |
| **AVR**  | `https://github.com/aman-goel/avr`         | `9a76dc632066c4416cebccda3a4974a4f8adede8` | `scripts/apply_avr_certificates.sh`  | `--backend y2 --abstract sa`, `--backend y2 --abstract sa+uf`                                   |
| **ABC**  | `https://github.com/berkeley-abc/abc`      | `4669be7aff551411bb05fe724389300818625205` | `scripts/apply_abc_certificates.sh`  | `pdr -W` (with optional combinational preproc, e.g. `dc2; balance`) + `btor2abc` bit-blast/lift |



---

## 1. Pono

See [pono/README.md](pono/README.md) for details.

```sh
git clone https://github.com/stanford-centaur/pono.git pono-src
git -C pono-src checkout fe3f751590262d12e420ea810af7d22eb74020c5
./scripts/apply_pono_certificates.sh pono-src
# Build following upstream Pono README (btor2tools, smt-switch, ./configure.sh, cmake --build build -j)
```

Example invocations (use a fresh witness path per run):

```sh
# Base IC3
pono-src/build/pono -e ic3bits --dump-btor2-certificate witness.btor2 model.btor2

# k-induction
pono-src/build/pono -e ind --dump-btor2-certificate witness.btor2 model.btor2

# IC3IA + UF arithmetic abstraction
pono-src/build/pono -e ic3ia --ceg-bv-arith --dump-btor2-certificate witness.btor2 model.btor2
```

- Exit codes: `1` = safe, `0` = unsafe, `255` = unknown.

---

## 2. AVR

See [avr/README.md](avr/README.md) for details.

### Native build

```sh
git clone https://github.com/aman-goel/avr.git avr-src
git -C avr-src checkout 9a76dc632066c4416cebccda3a4974a4f8adede8
./scripts/apply_avr_certificates.sh avr-src
```

### Minimal Linux Docker build (Yices 2.6.4 + Btor2Tools)

```sh
docker build -t certifying-avr avr/
```

Example invocations (model and certificate paths must be absolute and **outside** `run/work_NAME`, which AVR recreates):

```sh
# Structural abstraction (sa)
python3 avr.py /abs/model.btor2 --backend y2 --abstract sa \
  -o /abs/run -n proof --dump-btor2-certificate /abs/witness.btor2

# Structural + UF abstraction (sa+uf, supports flat BV arrays)
python3 avr.py /abs/model.btor2 --backend y2 --abstract sa+uf \
  -o /abs/run -n proof --dump-btor2-certificate /abs/witness.btor2
```

---

## 3. ABC

See [abc/README.md](abc/README.md) for details.

```sh
# Build btor2abc and patched ABC (or apply scripts/apply_abc_certificates.sh to an existing ABC checkout)
make -C abc
```

Example invocations:

```sh
# Bit-blast BTOR2 -> AIGER, run ABC PDR with AIGER witness export (-W), lift to BTOR2 witness
abc/scripts/abc-cert model.btor2 witness.btor2

# Separate SAT trace and UNSAT witness circuit outputs, with combinational AIG rewriting
abc/scripts/abc-cert model.btor2 out.cex out.wit.btor2 --preproc "dc2; balance"
```
