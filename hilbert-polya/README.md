# Hilbert–Pólya implies the Riemann hypothesis

If a self-adjoint operator has the numbers γ = (ρ − 1/2)/i as eigenvalues, one for each nontrivial zero ρ of the Riemann zeta function, then every nontrivial zero lies on the critical line. This folder states and proves that implication in Lean 4 against Mathlib's own `riemannZeta` and `RiemannHypothesis`.

This is the easy direction of the Hilbert–Pólya idea, and it is not progress toward the Riemann hypothesis. Its purpose is to fix the target exactly: any candidate operator can be checked against these hypotheses. If the Riemann hypothesis holds, a diagonal operator on ℓ² with the γ as entries satisfies them, so the existence of *some* such operator is equivalent to the Riemann hypothesis. The open problem is to find a natural one, for example a geometric Dirac operator.

## The statements

[Challenge.lean](Challenge.lean) holds the trusted statements, with `sorry` in place of proofs, and imports Mathlib alone. Both theorems conclude Mathlib's `RiemannHypothesis`: every zero `s` of `riemannZeta` that is not a trivial zero −2, −4, … and is not `s = 1` has `s.re = 1/2`. Their hypotheses quantify over the same set of `s`.

| Lean name | Hypothesis on the operator |
|---|---|
| `HilbertPolya.riemannHypothesis_of_symmetric` | `T : E →ₗ[ℂ] E` is symmetric (`⟪T x, y⟫ = ⟪x, T y⟫`) on a complex inner product space `E`, which need not be complete. An unbounded symmetric operator fits once it is restricted to a subspace of its domain that it maps into itself and that contains the eigenvectors, such as their span. Its whole domain need not be such a subspace. |
| `HilbertPolya.riemannHypothesis_of_isSelfAdjoint` | `A : H →ₗ.[ℂ] H` is a partially defined operator on a complex Hilbert space with `IsSelfAdjoint A`, that is `A† = A` in Mathlib's sense, with eigenvectors in its domain. |

In both, each nontrivial zero `s` must give a nonzero eigenvector with eigenvalue `(s - 1/2)/i`.

## The proofs

[Solution.lean](Solution.lean) repeats the statements word for word and proves them. An eigenvalue γ of a symmetric operator is real, because conj(γ)⟪v, v⟫ = ⟪Tv, v⟫ = ⟪v, Tv⟫ = γ⟪v, v⟫ with ⟪v, v⟫ ≠ 0. And Im((s − 1/2)/i) = 1/2 − Re s, so γ real means Re s = 1/2. For the self-adjoint form, `A† = A` gives symmetry on the domain through Mathlib's `LinearPMap.adjoint_isFormalAdjoint`, which applies because a self-adjoint operator is densely defined.

## Checking

With [elan](https://github.com/leanprover/elan) installed, in this folder:

    lake exe cache get
    lake build
    lake env lean scripts/PrintAxioms.lean

The build prints `sorry` warnings from Challenge.lean only. The last command should name no axiom other than `propext`, `Classical.choice` and `Quot.sound`. The fuller check, which compares the statements in Challenge.lean and Solution.lean with Comparator, is `bash ../.github/scripts/comparator-check.sh`, configured by [comparator.json](comparator.json).

Versions: Lean 4.34.1 (`leanprover/lean4:v4.34.1`), Mathlib tag `v4.34.1` (commit `d13f23b723b8a846827a245b89c10fc7d3f11612`), with the dependency pins in `lake-manifest.json`. These are the same pins as `isp-hilbert-spaces/`.

## License

Apache 2.0; see the repository's [LICENSE](../LICENSE). The Lean code was written by Claude (Anthropic).
