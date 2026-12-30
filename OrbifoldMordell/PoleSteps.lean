import OrbifoldMordell.Vanishing

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry

section
variable {K : Type u} [Field K] {C : Scheme.{u}} [IsIntegral C] (π : C ⟶ Spec (.of K))

/-- Multiplication by the inverse of a uniformizer shifts the pole
filtration exactly one step. -/
theorem inverse_parameter_step (x : C) {w : C.presheaf.stalk x}
    (hw : w ≠ 0) (hm : maximalIdeal (C.presheaf.stalk x) = Ideal.span {w})
    (n : ℕ) {f : C.functionField} :
    (algebraMap (C.presheaf.stalk x) C.functionField w)⁻¹ * f ∈ poleBound π x (n+1) ↔
      f ∈ poleBound π x n := by
  let a := algebraMap (C.presheaf.stalk x) C.functionField
  have hn : a w ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hw
  rw [poleBound_parameter π x hm,poleBound_parameter π x hm,pow_succ,
    mul_assoc,← mul_assoc (a w),mul_inv_cancel₀ hn,one_mul]

/-- The reciprocal of a uniformizer has a simple pole. -/
theorem inverse_parameter_pole (x : C) {w : C.presheaf.stalk x}
    (hm : maximalIdeal (C.presheaf.stalk x) = Ideal.span {w}) (hw : w ≠ 0) :
    (algebraMap (C.presheaf.stalk x) C.functionField w)⁻¹ ∉ regularAt π x := by
  let R := C.presheaf.stalk x
  let a := algebraMap R C.functionField
  intro h
  obtain ⟨z,hz⟩ := (mem_regularAt π x).mp h
  have he : w*z = 1 := by
    apply IsFractionRing.injective R C.functionField
    rw [map_mul,hz,mul_inv_cancel₀ (IsFractionRing.to_map_eq_zero_iff.not.mpr hw),map_one]
  have hw' : w ∈ maximalIdeal R := hm.symm ▸ Ideal.mem_span_singleton_self w
  exact hw' (isUnit_of_mul_eq_one _ _ he)

/-- A unit times the (n+1)-st power of the reciprocal of a parameter
has pole order exactly n+1. -/
theorem exact_pole_power (x : C) {w : C.presheaf.stalk x}
    (hw : w ≠ 0) (hm : maximalIdeal (C.presheaf.stalk x) = Ideal.span {w})
    {f : C.functionField} (hf : f ≠ 0) (h : f ∈ regularAt π x) (hi : f⁻¹ ∈ regularAt π x)
    (n : ℕ) :
    let b := (algebraMap (C.presheaf.stalk x) C.functionField w)⁻¹
    b^(n+1)*f ∈ poleBound π x (n+1) ∧ b^(n+1)*f ∉ poleBound π x n := by
  intro b
  induction n with
  | zero =>
    rw [pow_one]
    refine ⟨(inverse_parameter_step π x hw hm 0).mpr h,fun hh => ?_⟩
    have H := regularAt_mul π (show b*f ∈ regularAt π x from hh) hi
    rw [mul_assoc,mul_inv_cancel₀ hf,mul_one] at H
    exact inverse_parameter_pole π x hm hw H
  | succ n ih =>
    rw [pow_succ' b (n+1),mul_assoc]
    exact ⟨(inverse_parameter_step π x hw hm (n+1)).mpr ih.1,
      fun h' => ih.2 ((inverse_parameter_step π x hw hm n).mp h')⟩

theorem clear_pole_by_power [IsProper π] (hd : topologicalKrullDim C = 1)
    (x : C) {h : C.functionField} (hh : vanishesAt x h) (g : C.functionField) :
    ∃ n : ℕ, ∀ m ≥ n, g*h^m ∈ regularAt π x := by
  obtain ⟨n,hn⟩ := some_pole_bound π x hd g
  obtain ⟨z,hz,rfl⟩ := hh
  refine ⟨n,fun m hm => ?_⟩
  have H := hn (z^m) (Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow hz m))
  rw [mem_regularAt,mul_comm,← map_pow]
  exact H

theorem uniform_finset_threshold {ι : Type*} (S : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ i ∈ S, ∃ n, ∀ m ≥ n, P i m) :
    ∃ n, ∀ m ≥ n, ∀ i ∈ S, P i m := by
  classical
  choose! n hn using h
  exact ⟨S.sup n,fun m hm i hi => hn i hi m ((Finset.le_sup hi).trans hm)⟩

/-- At x we can start with any pole order while maintaining
regularity on a specified finite set away from x. -/
theorem initial_pole [CharZero K] [IsSmooth π] [IsProper π] (hd : topologicalKrullDim C = 1)
    (x : ClosedPlace C) (S : Finset (ClosedPlace C)) (hx : x ∉ S) (n : ℕ) :
    ∃ f : C.functionField, (∀ y ∈ S, f ∈ regularAt π y.val) ∧
      f ∈ poleBound π x.val (n+1) ∧ f ∉ poleBound π x.val n := by
  obtain ⟨w,hw,hm⟩ := curve_uniformizer π hd _ x.property
  let b := (algebraMap (C.presheaf.stalk x.val) C.functionField w)⁻¹
  obtain ⟨h,h0,hx',hi,hS⟩ := simultaneous_vanishing π hd x S hx
  obtain ⟨N,hN⟩ := uniform_finset_threshold S
    (fun y m => b^(n+1)*h^m ∈ regularAt π y.val)
    (fun y hy => clear_pole_by_power π hd _ (hS y hy) (b^(n+1)))
  exact ⟨_,hN N le_rfl,exact_pole_power π x.val hw hm (pow_ne_zero N h0)
    (regularAt_pow π hx' N) (by rw [← inv_pow];exact regularAt_pow π hi N) n⟩

end
end OrbifoldMordell
