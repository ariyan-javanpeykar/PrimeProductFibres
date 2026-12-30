import OrbifoldMordell.CurveExpansion
import OrbifoldMordell.ModelIndices

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped AlgebraicGeometry

open private OrbifoldMordell.disk_unit_order from OrbifoldMordell.ParameterChange

namespace CurveExpansion
variable {K : Type u} [Field K] {C : Scheme.{u}} [IsIntegral C]
    {π : C ⟶ Spec (.of K)} {x : ClosedPlace C} {k : Type u} [Field k]
    {ι : C.residueField x.val →+* k} (A : CurveExpansion π x ι)

/-- The formal disk with the chosen coefficient field, viewed as a
morphism of schemes to the original curve. -/
noncomputable def disk : Spec (.of (PowerSeries k)) ⟶ C :=
  Spec.map (CommRingCat.ofHom A.E) ≫ C.fromSpecStalk x.val

/-- Reduction at the closed point is exactly the specified geometric
point over x. -/
theorem disk_closed :
    Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)) ≫ A.disk =
      Spec.map (CommRingCat.ofHom ι) ≫ C.fromSpecResidueField x.val := by
  rw [disk,Scheme.fromSpecResidueField,← Category.assoc,← Category.assoc,← Spec.map_comp,
    ← Spec.map_comp]
  exact congrArg (fun h => Spec.map h ≫ C.fromSpecStalk x.val)
    (CommRingCat.hom_ext (RingHom.ext A.centre))

/-- The generic point of the same disk induces the expansion of
the original function field. -/
theorem disk_generic :
    Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k)) ≫ A.disk =
      Spec.map (CommRingCat.ofHom A.fieldMap) ≫ C.fromSpecStalk (genericPoint C) := by
  let a := C.presheaf.stalkSpecializes (genericPoint_specializes x.val)
  rw [disk,← Category.assoc,← Spec.map_comp,
    ← Scheme.Spec_map_stalkSpecializes_fromSpecStalk (genericPoint_specializes x.val),
    ← Category.assoc,← Spec.map_comp]
  exact congrArg (fun h => Spec.map h ≫ C.fromSpecStalk x.val)
    (CommRingCat.hom_ext (RingHom.ext (fun y => (A.compat y).symm)))

theorem fieldMap_constants :
    letI := functionScalars π
    letI := stalkScalars π x.val
    ∀ c : K, A.fieldMap (algebraMap K C.functionField c) =
      HahnSeries.C (ι (residue _ (algebraMap K (C.presheaf.stalk x.val) c))) := by
  letI := functionScalars π
  letI := stalkScalars π x.val
  haveI := stalk_function_tower π x.val
  intro c
  rw [IsScalarTower.algebraMap_apply K (C.presheaf.stalk x.val) C.functionField,A.compat,
    A.constants,HahnSeries.ofPowerSeries_C]

/-- Pullback of a local equation whose principal ideal is the m-th
power of the maximal ideal has Laurent order exactly m. -/
theorem equation_order {z : C.presheaf.stalk x.val} {m : ℕ}
    (h : Ideal.span {z} = maximalIdeal (C.presheaf.stalk x.val) ^ m) :
    (A.fieldMap (algebraMap (C.presheaf.stalk x.val) C.functionField z)).order = m := by
  let R := C.presheaf.stalk x.val
  haveI : IsDomain R := Function.Injective.isDomain (algebraMap R C.functionField)
    (IsFractionRing.injective R C.functionField)
  rw [A.generates,Ideal.span_singleton_pow] at h
  obtain ⟨v,hv⟩ := Ideal.span_singleton_eq_span_singleton.mp h.symm
  have hu := v.isUnit.map A.E
  have hn := (hu.map (HahnSeries.ofPowerSeries ℤ k)).ne_zero
  have hx : HahnSeries.ofPowerSeries ℤ k (PowerSeries.X^m) ≠ 0 :=
    (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr (pow_ne_zero _ PowerSeries.X_ne_zero)
  rw [A.compat,← hv,map_mul,map_pow,A.parameter,map_mul,HahnSeries.order_mul hx hn,
    OrbifoldMordell.disk_unit_order _ hu,add_zero,map_pow,HahnSeries.ofPowerSeries_X,
    HahnSeries.order_pow,HahnSeries.order_single one_ne_zero,nsmul_eq_mul,mul_one]

theorem marked_order {D : Boundary C} {m : ℕ} {s : C.functionField}
    (h : ExactZeros D m s) (hx : x ∈ D.support) : (A.fieldMap s).order = m := by
  obtain ⟨z,hz,he⟩ := h.2.1 ⟨x,hx⟩
  exact hz ▸ A.equation_order he

private theorem integral_order (b : PowerSeries k) (hb : b ≠ 0) :
    0 ≤ (HahnSeries.ofPowerSeries ℤ k b).order := by
  have h := (map_ne_zero_iff _ (HahnSeries.ofPowerSeries_injective (Γ := ℤ))).mpr hb
  by_contra ht
  apply HahnSeries.coeff_order_ne_zero h
  generalize he : (HahnSeries.ofPowerSeries ℤ k b).order = i at *
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_notin_range
  rintro ⟨n,rfl⟩
  exact ht (Int.natCast_nonneg n)

/-- At an unmarked point s is a unit or has a pole. Both possibilities
give nonpositive Laurent order. -/
theorem away_order [CharZero K] [IsSmooth π] [IsProper π] (hd : topologicalKrullDim C = 1)
    {D : Boundary C} {m : ℕ} {s : C.functionField}
    (h : ExactZeros D m s) (hx : x ∉ D.support) : (A.fieldMap s).order ≤ 0 := by
  have hreg : s⁻¹ ∈ regularAt π x.val := by
    apply regular_inverse_of_not_vanishing π hd x
    rintro ⟨z,hz,he⟩
    exact h.2.2 x hx z hz he
  obtain ⟨z,hz⟩ := (mem_regularAt π x.val).mp hreg
  have he : A.fieldMap s⁻¹ = HahnSeries.ofPowerSeries ℤ k (A.E z) := by rw [← hz,A.compat]
  have h0 := (map_ne_zero A.fieldMap).mpr h.1
  have hi := (map_ne_zero A.fieldMap).mpr (inv_ne_zero h.1)
  have hn : A.E z ≠ 0 := by
    intro hh
    exact hi (by rw [he,hh,map_zero])
  have hl := integral_order _ hn
  rw [← he] at hl
  have H := HahnSeries.order_mul h0 hi
  rw [← map_mul,mul_inv_cancel₀ h.1,map_one,HahnSeries.order_one] at H
  omega

end CurveExpansion
end OrbifoldMordell
