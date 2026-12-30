import OrbifoldMordell.Diagonal
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace OrbifoldMordell

open MvPolynomial
open scoped BigOperators

variable {F : Type*} [Field F]

/-- The projective defining equation, including the specialization t=h of (2.3). -/
noncomputable def diagonalPolynomial (d : ℕ) (t : F) : MvPolynomial (Fin d) F :=
  ∑ i, C (t ^ i.val) * X i ^ d

theorem diagonalPolynomial_homogeneous (d : ℕ) (t : F) :
    (diagonalPolynomial d t).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X_pow _ _ _

theorem eval_diagonalPolynomial (d : ℕ) (t : F) (x : Fin d → F) :
    eval x (diagonalPolynomial d t) = diagonal d t x := by
  simp [diagonalPolynomial, diagonal]

theorem diagonal_partial (d : ℕ) (t : F) (i : Fin d) :
    pderiv i (diagonalPolynomial d t) = C (t ^ i.val) * ((d : MvPolynomial (Fin d) F) * X i ^ (d-1)) := by
  classical
  unfold diagonalPolynomial
  rw [map_sum, Finset.sum_eq_single i]
  · simp [pderiv_C_mul, pderiv_pow]
  · intro j _ hji
    simp [pderiv_C_mul, pderiv_pow, hji]
  · simp

/-- The Jacobian calculation, valid over any characteristic-zero field, hence
also after extension of constants. -/
theorem gradient_nonzero [CharZero F] {d : ℕ} (hd : 0 < d) {t : F} (ht : t ≠ 0)
    {x : Fin d → F} (hx : x ≠ 0) : ∃ i, eval x (pderiv i (diagonalPolynomial d t)) ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  exact ⟨i, by simp [diagonal_partial, ht, hi, hd.ne']⟩

private noncomputable def scaleVariables (d : ℕ) (s : F) :
    MvPolynomial (Fin d) F →ₐ[F] MvPolynomial (Fin d) F :=
  aeval (fun i => C (s ^ i.val) * X i)

/-- The invertible linear change of coordinates on the homogeneous coordinate ring. -/
noncomputable def fermatCoordinates (d : ℕ) (s : F) (hs : s ≠ 0) :
    MvPolynomial (Fin d) F ≃ₐ[F] MvPolynomial (Fin d) F := by
  apply AlgEquiv.ofAlgHom (scaleVariables d s) (scaleVariables d s⁻¹)
  all_goals
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, scaleVariables, aeval_X, map_mul, aeval_C, AlgHom.id_apply, ← mul_assoc, ← C_mul, ← mul_pow]
    simp [hs]
    rw [← map_pow, ← map_mul]
    simp [hs]

theorem fermatCoordinates_equation (d : ℕ) {s : F} (hs : s ≠ 0) :
    fermatCoordinates d s hs (diagonalPolynomial d 1) = diagonalPolynomial d (s ^ d) := by
  change scaleVariables d s _ = _
  unfold diagonalPolynomial
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [scaleVariables, map_mul, map_pow, aeval_C, aeval_X, one_pow, map_one, one_mul, mul_pow]
  simp only [← pow_mul, Nat.mul_comm d]

theorem fermatCoordinates_homogeneous {d m : ℕ} {s : F} (hs : s ≠ 0)
    {P : MvPolynomial (Fin d) F} (hP : P.IsHomogeneous m) :
    (fermatCoordinates d s hs P).IsHomogeneous m := by
  simpa only [one_mul] using hP.aeval (fun i => C (s ^ i.val) * X i)
    (fun i => isHomogeneous_C_mul_X _ i)

/-- Isomorphism of the hypersurface coordinate rings induced by the
degree-preserving change of variables, before applying Proj. -/
noncomputable def fermatCoordinateRing (d : ℕ) {s : F} (hs : s ≠ 0) :
    (MvPolynomial (Fin d) F ⧸ Ideal.span {diagonalPolynomial d (1 : F)}) ≃ₐ[F]
      (MvPolynomial (Fin d) F ⧸ Ideal.span {diagonalPolynomial d (s^d)}) := by
  apply Ideal.quotientEquivAlg _ _ (fermatCoordinates d s hs)
  rw [Ideal.map_span, Set.image_singleton]
  exact congrArg (fun P => Ideal.span {P}) (fermatCoordinates_equation d hs).symm

/-- For any nonzero parameter h there is a finite field extension carrying
the invertible degree-preserving Fermat substitution (also for h = φ(s)). -/
theorem fermat_over_finite_extension {d : ℕ} (hd : 0 < d) {h : F} (hh : h ≠ 0) :
    ∃ E : IntermediateField F (AlgebraicClosure F), FiniteDimensional F E ∧
      ∃ (s : E) (hs : s ≠ 0), s^d = algebraMap F E h ∧
        fermatCoordinates d s hs (diagonalPolynomial d 1) =
          diagonalPolynomial d (algebraMap F E h) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) h) hd
  let E := IntermediateField.adjoin F {a}
  let s : E := ⟨a, IntermediateField.subset_adjoin F _ (Set.mem_singleton a)⟩
  have he : s^d = algebraMap F E h := Subtype.ext ha
  have hs : s ≠ 0 := by
    intro hz
    have := (map_ne_zero (algebraMap F E)).mpr hh
    exact this (by simpa [hz, hd.ne'] using he.symm)
  refine ⟨E, IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a),
    s, hs, he, ?_⟩
  rw [fermatCoordinates_equation, he]

end OrbifoldMordell
