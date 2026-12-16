# solved-conjectures-lean

[![Lean build](https://github.com/efekamak/solved-conjectures-lean/actions/workflows/build.yml/badge.svg)](https://github.com/efekamak/solved-conjectures-lean/actions/workflows/build.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25265691.svg)](https://doi.org/10.5281/zenodo.25265691)

Machine-checked Lean 4 + Mathlib proofs of four number-theory results.

**Formalization by efekamak, 16 December 2026.** As of 2026-12-16 none of these four results had a Lean proof
anywhere we could find: the source list marks all four as "no Lean", and the written proofs were not
independently reviewed. These files close that gap, and Lean's kernel checks every step.

What is new here:

- Complete Lean proofs of all four results, with no `sorry`, `axiom` or `native_decide`.
- `tuz_nonconsecutive` is proved for **every** k ≥ 4 by a new argument. The written proof only covers k ≥ 8 and
  takes 4 ≤ k ≤ 7 from tables of computed solutions; the Lean proof needs no table.
- The key block-splitting step for additive complements is proved by a route that splits it into 35 small,
  checkable lemmas.

The results were collected in Cinna Davis's
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures) (commit `ed71428`), which gives
written proofs but no Lean.

| File | Result | Main theorem |
|---|---|---|
| `SolvedConjectures/TuzOneOmission.lean` | Tengely–Ulas–Zygadło: solutions of the Erdős–Graham equation that omit exactly one index | `tuz_one_omission` |
| `SolvedConjectures/TuzLastIndex.lean` | Tengely–Ulas–Zygadło: the largest index of a k-term solution is at most 2^(k+1) − 2, reached only by the consecutive solution | `tuz_last_index` |
| `SolvedConjectures/TuzNonconsecutive.lean` | Tengely–Ulas–Zygadło: for k ≥ 4, a nonconsecutive solution has 5M ≤ 2^(k+2) + 6, with the equality case characterised | `tuz_nonconsecutive` |
| `SolvedConjectures/EventualComplements.lean` | van Doorn–Liu–Tang, Question 5.1: eventual unique representation forces a finite liminf of A(n)B(n) − n | `eventual_complements` |

The Erdős–Graham equation is n / 2^n = Σ_{a ∈ A} a / 2^a. The three Tengely–Ulas–Zygadło statements follow
Sections 1 and 3 of `results/tengely-ulas-zygadlo/PROOF.md` in the source repository; the additive-complements
statement follows `results/eventual-additive-complements/PROOF.md`. Each file starts with a docstring that states
the result in words and notes how it was formalised.

## Notes on the statements

- `eventual_complements` splits the finite liminf into two parts: A(n)B(n) − n is bounded below for all n, and
  A(n)B(n) − n ≤ C for infinitely many n. A(n) counts members of A up to n inclusive.
- The Tengely–Ulas–Zygadło files do not assume a > n for the indices; the source derives it, and the Lean statements
  do not need it as a hypothesis.

## Checking the proofs

```
lake exe cache get
lake build
lake env lean SolvedConjectures/Axioms.lean
```

`lake build` must finish with no errors. `Axioms.lean` prints the axioms each main theorem depends on; they
should be only `propext`, `Classical.choice` and `Quot.sound`.

## How these proofs were made

The proofs were produced with AI assistance and checked by Lean. Most lemmas were filled automatically by an
LLM-driven prover built on Claude Code; the hardest steps (the block-splitting lemma for additive complements and
the core bound for nonconsecutive solutions) needed a new proof route found with Claude and were then completed
the same way. The statements were written by hand from the source and checked against it. Correctness rests only
on Lean's kernel, not on the process.

## Sources

- C. Davis, *solved-conjectures*, https://github.com/1337isnot1337/solved-conjectures, commit `ed71428`.
- Tengely, Ulas, Zygadło, *On a Diophantine equation of Erdős and Graham*, arXiv:2008.01501.
- van Doorn, Liu, Tang, *On almost perfect additive complements*, arXiv:2610.35027.

## Citing

DOI: [10.5281/zenodo.25265691](https://doi.org/10.5281/zenodo.25265691) (all versions; v1.0.0 is 10.5281/zenodo.25265692). See also `CITATION.cff` or GitHub's "Cite this repository" button. Contact: efekamak.ai@gmail.com.

## License

Apache License 2.0, see `LICENSE`.
