import OrbifoldMordell.RegularTaylor

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory IsLocalRing TensorProduct
open scoped AlgebraicGeometry

open private OrbifoldMordell.stalk_noetherian from OrbifoldMordell.FibreLengths

/-- Smooth finite type schemes over a field of characteristic zero
are regular, including at their nonclosed points. -/
theorem regular_of_smooth {K : Type u} [Field K] [CharZero K] {V : Scheme.{u}}
    (ρ : V ⟶ Spec (.of K)) [IsSmooth ρ] [LocallyOfFiniteType ρ] [QuasiCompact ρ] : RegularScheme V := by
  haveI := noetherian_over_field ρ
  intro x
  haveI := OrbifoldMordell.stalk_noetherian V x
  obtain ⟨_,_⟩ := smooth_stalk_algebra ρ x
  exact ⟨inferInstance,regular_of_projective_differentials K⟩

/-- The ideal criterion for flatness over a principal ideal domain. -/
theorem flat_of_pid_injective {R S : Type u} [CommRing R] [CommRing S]
    [IsPrincipalIdealRing R] [IsDomain S] (f : R →+* S) (hf : Function.Injective f) : f.Flat := by
  letI : Algebra R S := f.toAlgebra
  apply Module.Flat.iff_lift_lsmul_comp_subtype_injective.mpr
  intro I _
  obtain ⟨x,hx⟩ := Submodule.IsPrincipal.principal I
  have h : x ∈ I := hx.symm ▸ Ideal.mem_span_singleton_self x
  let v : I := ⟨x,h⟩
  have H (t : I ⊗[R] S) : ∃ z, t = v ⊗ₜ[R] z := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0,by simp⟩
    | add a b ha hb =>
      obtain ⟨a,rfl⟩ := ha
      obtain ⟨b,rfl⟩ := hb
      exact ⟨a+b,(tmul_add ..).symm⟩
    | tmul a b =>
      obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp (show a.val ∈ Ideal.span {x} by
        exact hx ▸ a.property)
      have he : a = r • v := Subtype.ext (hr.trans (mul_comm _ _))
      exact ⟨r • b,by rw [he,smul_tmul]⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  obtain ⟨z,rfl⟩ := H t
  rw [lift.tmul] at ht
  change x • z = 0 at ht
  rw [Algebra.smul_def] at ht
  rcases mul_eq_zero.mp ht with h | h
  · have hv : v = 0 := Subtype.ext (hf (h.trans (map_zero f).symm))
    rw [hv,zero_tmul]
  · rw [h,tmul_zero]

theorem flat_from_stalk (C : Scheme.{u}) (x : C) : Flat (C.fromSpecStalk x) := by
  let U := (C.affineOpenCover.map x).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange _
  have hx : x ∈ U := C.affineOpenCover.covers x
  letI := (C.presheaf.germ U x hx).hom.toAlgebra
  haveI := hU.isLocalization_stalk ⟨x,hx⟩
  haveI : Flat (Spec.map (C.presheaf.germ U x hx)) := by
    apply (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
    exact IsLocalization.flat (C.presheaf.stalk x) (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hx, IsAffineOpen.fromSpecStalk]
  exact Flat.comp _ _

namespace CurveExpansion
variable {K : Type u} [Field K] {C : Scheme.{u}} [IsIntegral C]
    {π : C ⟶ Spec (.of K)} {x : ClosedPlace C} {k : Type u} [Field k]
    {ι : C.residueField x.val →+* k} (A : CurveExpansion π x ι)

theorem disk_flat [IsProper π] (hd : topologicalKrullDim C = 1) : Flat A.disk := by
  let R := C.presheaf.stalk x.val
  haveI : IsDomain R := Function.Injective.isDomain (algebraMap R C.functionField)
    (IsFractionRing.injective _ _)
  haveI := noetherian_over_field π
  haveI := OrbifoldMordell.stalk_noetherian C x.val
  have hn : ¬ IsField R := fun h =>
    curve_maximal_ne_bot hd x.val x.property (isField_iff_maximalIdeal_eq.mp h)
  haveI : IsDiscreteValuationRing R := ((IsDiscreteValuationRing.TFAE R hn).out 4 0 rfl rfl).mp
    ⟨A.w,A.generates⟩
  have hi : Function.Injective A.E := by
    intro a b hab
    apply IsFractionRing.injective R C.functionField
    apply A.fieldMap.injective
    rw [A.compat,A.compat,hab]
  haveI : Flat (Spec.map (CommRingCat.ofHom A.E)) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (flat_of_pid_injective A.E hi)
  haveI := flat_from_stalk C x.val
  exact Flat.comp _ _

end CurveExpansion
end OrbifoldMordell
