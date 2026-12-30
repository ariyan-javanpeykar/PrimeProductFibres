import OrbifoldMordell.FinitePoles
import Mathlib.AlgebraicGeometry.ValuativeCriterion

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry

open private OrbifoldMordell.stalk_noetherian from OrbifoldMordell.FibreLengths

section
variable {K : Type u} [Field K] {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of K))

include π in
theorem curve_valuationRing [CharZero K] [IsSmooth π] [IsProper π]
    (hd : topologicalKrullDim C = 1) (x : ClosedPlace C) :
    letI : IsDomain (C.presheaf.stalk x.val) :=
      Function.Injective.isDomain (algebraMap (C.presheaf.stalk x.val) C.functionField)
        (IsFractionRing.injective _ _)
    ValuationRing (C.presheaf.stalk x.val) := by
  let R := C.presheaf.stalk x.val
  letI : IsDomain R := Function.Injective.isDomain (algebraMap R C.functionField)
    (IsFractionRing.injective _ _)
  haveI := noetherian_over_field π
  haveI := OrbifoldMordell.stalk_noetherian C x.val
  have hn : ¬ IsField R := fun h =>
    curve_maximal_ne_bot hd x.val x.property (isField_iff_maximalIdeal_eq.mp h)
  obtain ⟨w,_,hw⟩ := curve_uniformizer π hd _ x.property
  exact ((IsDiscreteValuationRing.TFAE R hn).out 4 1 rfl rfl).mp ⟨w,hw⟩

private theorem factor_of_range {R S F : Type u} [CommRing R] [CommRing S] [Field F]
    (a : R →+* F) (b : S →+* F) (hb : Function.Injective b) (h : a.range ≤ b.range) :
    ∃ c : R →+* S, ∀ z, b (c z) = a z := by
  let e := RingEquiv.ofBijective b.rangeRestrict
    ⟨fun x y h => hb (congrArg Subtype.val h),b.rangeRestrict_surjective⟩
  let l := a.codRestrict b.range (fun z => h (RingHom.mem_range_self a z))
  exact ⟨e.symm.toRingHom.comp l,fun z => congrArg Subtype.val (e.apply_symm_apply (l z))⟩

/-- Distinct closed points give incomparable valuation rings in the
function field. Inclusion would give two centres for one valuation. -/
theorem pole_separates [CharZero K] [IsSmooth π] [IsProper π]
    (hd : topologicalKrullDim C = 1) (x y : ClosedPlace C) (hxy : x ≠ y) :
    ∃ f ∈ regularAt π x.val, f ∉ regularAt π y.val := by
  let R := C.presheaf.stalk x.val
  let S := C.presheaf.stalk y.val
  let F := C.functionField
  let a := algebraMap R F
  let b := algebraMap S F
  by_contra! h
  have hle : a.range ≤ b.range := fun f hf =>
    (mem_regularAt π _).mp (h f ((mem_regularAt π _).mpr hf))
  obtain ⟨c,hc⟩ := factor_of_range a b (IsFractionRing.injective S F) hle
  letI : IsDomain S := Function.Injective.isDomain b (IsFractionRing.injective S F)
  haveI : ValuationRing S := curve_valuationRing π hd y
  let α := Spec.map (CommRingCat.ofHom c) ≫ C.fromSpecStalk x.val
  let β := C.fromSpecStalk y.val
  let η := Spec.map (CommRingCat.ofHom b)
  have he : η ≫ α = η ≫ β := by
    unfold α β η
    rw [← Category.assoc,← Spec.map_comp,
      show CommRingCat.ofHom c ≫ CommRingCat.ofHom b = C.presheaf.stalkSpecializes
        (genericPoint_specializes x.val) from CommRingCat.hom_ext (RingHom.ext hc),
      Scheme.Spec_map_stalkSpecializes_fromSpecStalk]
    exact (Scheme.Spec_map_stalkSpecializes_fromSpecStalk (genericPoint_specializes y.val)).symm
  have hs : α ≫ π = β ≫ π := by
    unfold α β
    rw [Category.assoc,spec_stalkScalars,spec_stalkScalars,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    apply IsFractionRing.injective S F
    letI := functionScalars π
    letI := stalkScalars π x.val
    letI := stalkScalars π y.val
    haveI := stalk_function_tower π x.val
    haveI := stalk_function_tower π y.val
    change b (c (algebraMap K R z)) = b (algebraMap K S z)
    rw [hc]
    exact (IsScalarTower.algebraMap_apply K R F z).symm.trans
      (IsScalarTower.algebraMap_apply K S F z)
  let sq : ValuativeCommSq π :=
    { R := S
      K := F
      i₁ := η ≫ β
      i₂ := β ≫ π
      commSq := ⟨Category.assoc _ _ _⟩ }
  let l₁ : sq.commSq.LiftStruct := ⟨α,he,hs⟩
  let l₂ : sq.commSq.LiftStruct := ⟨β,rfl,rfl⟩
  have heq : α = β := congrArg CommSq.LiftStruct.l
    ((IsSeparated.valuativeCriterion π sq).elim l₁ l₂)
  have hmem : y.val ∈ Set.range (C.fromSpecStalk x.val).base := by
    refine ⟨(Spec.map (CommRingCat.ofHom c)).base (closedPoint S),?_⟩
    change α.base (closedPoint S) = y.val
    rw [heq]
    exact Scheme.fromSpecStalk_closedPoint
  rw [C.range_fromSpecStalk] at hmem
  have H := (show y.val ⤳ x.val from hmem).mem_closure
  rw [y.property.closure_eq] at H
  exact hxy (Subtype.ext (Set.mem_singleton_iff.mp H))

end
end OrbifoldMordell
