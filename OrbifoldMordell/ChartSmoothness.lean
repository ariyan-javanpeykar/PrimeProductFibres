import OrbifoldMordell.Polynomial
import Mathlib.RingTheory.Smooth.Basic

namespace OrbifoldMordell
open MvPolynomial
universe u

/-- The diagonal equation on an affine chart, divided by its nonzero
constant term. The variables correspond to coordinates other than xⱼ. -/
noncomputable def chartPolynomial {F : Type u} [Field F] {ι : Type} [Fintype ι]
    (d : ℕ) (c : ι → F) : MvPolynomial ι F :=
  1 + ∑ i, C (c i) * X i ^ d

private theorem scale_pow {B : Type*} [CommRing B] (w : B) (hw : w^2 = 0) (n : ℕ) :
    (1+w)^n = 1 + n*w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination (n : B) * hw

/-- Smoothness of the normalized diagonal affine hypersurface. Given a
solution modulo a square-zero ideal, rescaling all lifted coordinates by
1 + error/d cancels the error. -/
theorem chartAlgebra_smooth {F : Type u} [Field F] [CharZero F] {ι : Type} [Fintype ι]
    {d : ℕ} (hd : 0 < d) (c : ι → F) :
    Algebra.Smooth F (MvPolynomial ι F ⧸ Ideal.span {chartPolynomial d c}) := by
  classical
  let P := chartPolynomial d c
  let J := Ideal.span {P}
  refine ⟨⟨?_⟩, (Algebra.FinitePresentation.mvPolynomial F ι).quotient (Submodule.fg_span_singleton P)⟩
  intro B _ _ I hI f
  let q := Ideal.Quotient.mkₐ F I
  let g := f.comp (Ideal.Quotient.mkₐ F J)
  choose x hx using (fun i : ι => Ideal.Quotient.mk_surjective (g (X i)))
  have hcomp : q.comp (aeval x) = g := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa [q] using hx i
  let err := aeval x P
  have he : err ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (q.comp (aeval x)) P = 0
    rw [hcomp]
    change f (Ideal.Quotient.mk J P) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
  let w := err * algebraMap F B (d : F)⁻¹
  have hw : w ∈ I := I.mul_mem_right _ he
  have sqzero (y : B) (hy : y ∈ I) : y^2 = 0 := by
    have := Ideal.mul_mem_mul hy hy
    rwa [← sq, ← sq, hI, Submodule.mem_bot] at this
  have hd' : (d : F) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdw : (d : B) * w = err := by
    calc
      _ = err * (algebraMap F B ((d : F) * (d : F)⁻¹)) := by simp [w, mul_left_comm, mul_comm, mul_assoc]
      _ = err := by simp [hd']
  let y (i : ι) := (1+w) * x i
  have hy : aeval y P = 0 := by
    let A := ∑ i, algebraMap F B (c i) * (x i)^d
    have hA : err = 1 + A := by simp [err, P, chartPolynomial, A]
    have H : aeval y P = 1 + (1+w)^d * A := by
      simp only [P, chartPolynomial, map_add, map_one, map_sum, map_mul, aeval_C, map_pow, aeval_X,
        y, mul_pow, A, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [H, scale_pow _ (sqzero w hw), hdw]
    linear_combination (sqzero err he) - (1 + err) * hA
  have hker : J ≤ RingHom.ker (aeval y : MvPolynomial ι F →ₐ[F] B).toRingHom :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hy)
  refine ⟨Ideal.Quotient.liftₐ J (aeval y) (fun _ hz => hker hz), ?_⟩
  apply Ideal.Quotient.algHom_ext
  rw [AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp]
  apply MvPolynomial.algHom_ext
  intro i
  change q ((aeval y) (X i)) = g (X i)
  rw [aeval_X]
  simp only [y, map_mul, map_add, map_one, show q w = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hw,
    add_zero, one_mul]
  exact hx i

/-- On xⱼ ≠ 0 the normalized chart equation and the homogeneous
equation differ by precisely the invertible factor tʲ xⱼᵈ. -/
theorem diagonalChart_equation {F : Type u} [Field F] {d : ℕ} (t : F) (ht : t ≠ 0)
    (j : Fin d) (x : Fin d → F) (hj : x j ≠ 0) :
    diagonal d t x = t^j.val * (x j)^d *
      eval (fun i : {i : Fin d // i ≠ j} => x i.val / x j)
        (chartPolynomial d (fun i => t^i.val.val / t^j.val)) := by
  classical
  simp only [chartPolynomial, map_add, map_one, map_sum, map_mul, eval_C, map_pow, eval_X,
    mul_add, mul_one, Finset.mul_sum]
  have hterm (i : {i : Fin d // i ≠ j}) : t^j.val * x j^d *
      ((t^i.val.val / t^j.val) * (x i.val / x j)^d) = t^i.val.val * x i.val^d := by
    rw [div_pow]
    field_simp
  simp_rw [hterm]
  unfold diagonal
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i : Fin d => i = j)]
  simp
  rw [(default : {i : Fin d // i = j}).property]

/-- The j-th affine chart of (2.1), in the coordinates xᵢ/xⱼ for i ≠ j. -/
theorem diagonalChart_smooth {F : Type u} [Field F] [CharZero F] {d : ℕ}
    (hd : 0 < d) (t : F) (j : Fin d) :
    Algebra.Smooth F (MvPolynomial {i : Fin d // i ≠ j} F ⧸
      Ideal.span {chartPolynomial d (fun i : {i : Fin d // i ≠ j} => t^i.val.val / t^j.val)}) := by
  exact chartAlgebra_smooth hd _

end OrbifoldMordell
