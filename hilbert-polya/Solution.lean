/-
Released under the Apache License, Version 2.0, as described in the file LICENSE at the root of
this repository.
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# Hilbert–Pólya implies the Riemann hypothesis: the proofs

The statements are those of `Challenge.lean`, word for word; Comparator checks that they match.
The proofs use two facts:

1. `real_of_eigen`: an eigenvalue `γ` with eigenvector `v ≠ 0` of an operator that satisfies
   `⟪T v, v⟫ = ⟪v, T v⟫` is real, because `conj γ ⟪v, v⟫ = γ ⟪v, v⟫` and `⟪v, v⟫ ≠ 0`.
2. `re_eq_half_of_real`: if `(s - 1/2)/i` is real then `Re s = 1/2`, since
   `Im ((s - 1/2)/i) = 1/2 - Re s`.

For the self-adjoint form, `A† = A` gives `⟪A v, v⟫ = ⟪v, A v⟫` on the domain, by Mathlib's
`LinearPMap.adjoint_isFormalAdjoint`, which applies because a self-adjoint operator is densely
defined (`IsSelfAdjoint.dense_domain`).
-/

open scoped InnerProductSpace ComplexConjugate

namespace HilbertPolya

/-- If `(s - 1/2)/i` is real, then `Re s = 1/2`. -/
theorem re_eq_half_of_real {s : ℂ}
    (h : conj ((s - 1 / 2) / Complex.I) = (s - 1 / 2) / Complex.I) : s.re = 1 / 2 := by
  have him := Complex.conj_eq_iff_im.mp h
  rw [Complex.div_I] at him
  simp at him
  linarith

/-- An eigenvalue of an operator that is symmetric on the eigenvector is real. -/
theorem real_of_eigen {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {v w : V} {γ : ℂ} (hv : v ≠ 0) (hw : w = γ • v) (hsym : ⟪w, v⟫_ℂ = ⟪v, w⟫_ℂ) :
    conj γ = γ := by
  rw [hw, inner_smul_left, inner_smul_right] at hsym
  exact mul_right_cancel₀ (inner_self_ne_zero.mpr hv) hsym

/-- **Hilbert–Pólya, symmetric form.** If a symmetric operator `T` on a complex inner product
space has `(s - 1/2)/i` as an eigenvalue for every nontrivial zero `s` of ζ, then the Riemann
hypothesis holds. -/
theorem riemannHypothesis_of_symmetric
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric)
    (hzeros : ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
      ∃ v : E, v ≠ 0 ∧ T v = ((s - 1 / 2) / Complex.I) • v) :
    RiemannHypothesis := by
  intro s hs htriv hs1
  obtain ⟨v, hv, hTv⟩ := hzeros s hs htriv hs1
  exact re_eq_half_of_real (real_of_eigen hv hTv (hT v v))

/-- **Hilbert–Pólya, self-adjoint form.** If a self-adjoint (possibly unbounded) operator `A` on
a complex Hilbert space has, for every nontrivial zero `s` of ζ, an eigenvector in its domain
with eigenvalue `(s - 1/2)/i`, then the Riemann hypothesis holds. -/
theorem riemannHypothesis_of_isSelfAdjoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (hzeros : ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
      ∃ v : A.domain, v ≠ 0 ∧ A v = ((s - 1 / 2) / Complex.I) • (v : H)) :
    RiemannHypothesis := by
  -- `A† = A`, as an equality of domains and of values.
  have hadj : A.adjoint = A := hA
  obtain ⟨hdom, hval⟩ := LinearPMap.ext_iff.mp hadj
  -- So `A` is symmetric on its domain.
  have hsym : ∀ v : A.domain, ⟪A v, (v : H)⟫_ℂ = ⟪(v : H), A v⟫_ℂ := by
    intro v
    have hv' : (v : H) ∈ A.adjoint.domain := by rw [hdom]; exact v.2
    have h1 := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain ⟨v, hv'⟩ v
    rwa [hval] at h1
  intro s hs htriv hs1
  obtain ⟨v, hv, hAv⟩ := hzeros s hs htriv hs1
  have hv0 : (v : H) ≠ 0 := by
    simpa using hv
  exact re_eq_half_of_real (real_of_eigen hv0 hAv (hsym v))

end HilbertPolya
