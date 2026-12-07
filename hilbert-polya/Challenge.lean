/-
Released under the Apache License, Version 2.0, as described in the file LICENSE at the root of
this repository.
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# Hilbert–Pólya implies the Riemann hypothesis: the trusted statements

This file states the theorems with `sorry` in place of their proofs, for the tool Comparator.
It imports Mathlib alone. `Solution.lean` repeats the statements with proofs.

The Hilbert–Pólya idea: write each nontrivial zero of ζ as `ρ = 1/2 + iγ`, so
`γ = (ρ - 1/2)/i`, and find a self-adjoint operator whose eigenvalues are the numbers `γ`.
Eigenvalues of a self-adjoint operator are real, and `γ` real means `Re ρ = 1/2`.

The conclusion is Mathlib's own `RiemannHypothesis`:
every `s` with `riemannZeta s = 0` that is not a trivial zero `-2, -4, -6, …` and is not
`s = 1` has `s.re = 1/2`. The hypotheses quantify over exactly the same set of `s`.

* `riemannHypothesis_of_symmetric` takes a symmetric linear operator `T` on any complex inner
  product space `E`, which need not be complete. An unbounded symmetric operator fits this form
  once it is restricted to a subspace of its domain that it maps into itself and that contains
  the eigenvectors, for example their span. Its whole domain need not be such a subspace.
* `riemannHypothesis_of_isSelfAdjoint` takes a self-adjoint, possibly unbounded, operator `A` on
  a complex Hilbert space `H`, in Mathlib's sense for partially defined operators
  (`A : H →ₗ.[ℂ] H` with `A† = A`), with eigenvectors taken in its domain.

Neither theorem says anything about whether such an operator exists. That existence is the
open problem.
-/

namespace HilbertPolya

/-- **Hilbert–Pólya, symmetric form.** If a symmetric operator `T` on a complex inner product
space has `(s - 1/2)/i` as an eigenvalue for every nontrivial zero `s` of ζ, then the Riemann
hypothesis holds. -/
theorem riemannHypothesis_of_symmetric
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric)
    (hzeros : ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
      ∃ v : E, v ≠ 0 ∧ T v = ((s - 1 / 2) / Complex.I) • v) :
    RiemannHypothesis := by
  sorry

/-- **Hilbert–Pólya, self-adjoint form.** If a self-adjoint (possibly unbounded) operator `A` on
a complex Hilbert space has, for every nontrivial zero `s` of ζ, an eigenvector in its domain
with eigenvalue `(s - 1/2)/i`, then the Riemann hypothesis holds. -/
theorem riemannHypothesis_of_isSelfAdjoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (hzeros : ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
      ∃ v : A.domain, v ≠ 0 ∧ A v = ((s - 1 / 2) / Complex.I) • (v : H)) :
    RiemannHypothesis := by
  sorry

end HilbertPolya
