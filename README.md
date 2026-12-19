# Conjecture 2.9 of Niu, Lei and Tian on nested difference schemes

Zenodo (permanent record of the note): [doi.org/10.5281/zenodo.25412085](https://doi.org/10.5281/zenodo.25412085)

Lean 4 proof for the note ([PDF](paper/Fong-NLT-Conjecture-2.9.pdf)) *Nested difference schemes of strength three: a proof of Conjecture 2.9 of Niu, Lei and Tian* by Matthew Fong (Tonbridge School, Tonbridge, UK), December 2026.

Conjecture 2.9 of Niu, Lei and Tian, *New results on nested orthogonal arrays* (arXiv:2612.25934), states that for every r ≥ 2 there is a difference scheme D₃((2r+1)², 4, 2r+1) containing a subarray D₃(r², 4, r).

`P043.main_theorem` in `Problems/P043.lean` proves this for every r ≥ 2, with both groups cyclic (ℤ/(2r+1) and ℤ/r) and each symbol 0, …, r−1 of the small scheme written as the same integer in the large one, in all four columns.

| Lean name | Meaning |
| --- | --- |
| `IsD3 A` | in any three distinct columns, subtracting one column from the other two gives every pair of group elements exactly once |
| `Nested r q` | a D₃(q², 4, q) and a D₃(r², 4, r), with r² distinct rows of the first equal, entry by entry, to the rows of the second |
| `main_theorem` | `∀ r ≥ 2, Nested r (2r+1)` |

**Scope.** The subarray is not required to come from a sub-Latin square in the corner of a Latin-square construction, and for r ≥ 3 the one constructed here does not. The conjecture as worded does not ask for this; the stronger form is not proved here.

## What is checked

Every push runs [`.github/workflows/lean.yml`](.github/workflows/lean.yml), which builds the file against a pinned Mathlib, confirms that it contains no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `opaque`, checks that the theorem uses only `propext`, `Classical.choice` and `Quot.sound`, and re-checks the compiled proof with `leanchecker`.

## Build it yourself

```bash
git clone https://github.com/matthewfongappdev-lgtm/nested-difference-schemes
cd nested-difference-schemes
lake exe cache get
lake build
bash scripts/check.sh
```

Lean `v4.37.0-rc2`, Mathlib commit `bdc725ffaa1df8a7d6e06c6ea92c75b5b98ffe96`.

## How the result was found

The result was found with an automated pipeline in which large language models (OpenAI GPT and Anthropic Claude models) proposed problems, wrote proofs, reviewed each other's work and produced this Lean formalisation. The author designed the pipeline, selected the problems and made all judgement calls. No result relies on trusting a model: the theorem is machine-checked.
