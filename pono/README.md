# Pono Native Word-Level Safety Certificates

`certifying-pono.patch` + `certified-ufar.patch` add native BTOR2 safety-witness
generation (`--dump-btor2-certificate FILE`) to upstream
[Pono](https://github.com/stanford-centaur/pono) at commit
`fe3f751590262d12e420ea810af7d22eb74020c5`.

## Supported Engines

- `ic3bits` — word-level IC3 (exports inductive invariant directly)
- `ind` — word-level *k*-induction (exports stratified history witness from Yu et al., FMCAD 2022)
- `ic3ia --ceg-bv-arith` — CEGAR uninterpreted-function arithmetic abstraction (concretizes the learned abstract invariant back to bit-vectors)

## Apply and Build

```sh
git clone https://github.com/stanford-centaur/pono.git pono-src
git -C pono-src checkout fe3f751590262d12e420ea810af7d22eb74020c5
./scripts/apply_pono_certificates.sh pono-src

# Follow upstream Pono's build instructions (smt-switch, btor2tools, solvers)
cd pono-src
./contrib/setup-btor2tools.sh
./contrib/setup-smt-switch.sh
./configure.sh
cmake --build build -j
```

## Run

```sh
# IC3 (bit-level/word-level clauses)
pono-src/build/pono -e ic3bits --dump-btor2-certificate witness.btor2 model.btor2

# k-induction
pono-src/build/pono -e ind --dump-btor2-certificate witness.btor2 model.btor2

# IC3IA with UF arithmetic abstraction
pono-src/build/pono -e ic3ia --ceg-bv-arith --dump-btor2-certificate witness.btor2 model.btor2
```

## Notes

- **Exit codes:** `1` = safe (`unsat`), `0` = unsafe (`sat`), `255` = unknown.
- A witness file is written only after a safe proof succeeds. Use a fresh output path per run.
- With `--dump-btor2-certificate`, `ind` enforces ordinary property *k*-induction (disabling simple-path and initial-state induction exits).
- Prophecy-based array abstraction (`--ceg-prophecy-arrays`) and other state-space modifiers are explicitly rejected in certificate mode.
