import OrbifoldMordell.Taylor
import OrbifoldMordell.LargePoles

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry

section
variable {K : Type u} [Field K] {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of K))

omit [IsIntegral C] in
/-- The smooth structure on the stalk is compatible with the ground
field action coming from the chosen structure morphism. -/
theorem smooth_stalk_scalars [IsSmooth π] (x : C) :
    letI := stalkScalars π x
    Algebra.FormallySmooth K (C.presheaf.stalk x) := by
  obtain ⟨⟨U,hU⟩,V,hx,e,h⟩ := IsSmooth.exists_isStandardSmooth (f := π) x
  have hu : U = ⊤ := by
    refine top_unique (fun z _ => ?_)
    rw [show z = π.base x from Subsingleton.elim (α := PrimeSpectrum K) _ _]
    exact e hx
  subst U
  let E : K ≃+* Γ(Spec (.of K),⊤) := (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  let A := Γ(C,V.val)
  let R := C.presheaf.stalk x
  let f : K →+* A := (π.appLE ⊤ V.val e).hom.comp E.toRingHom
  let g : A →+* R := (C.presheaf.germ V.val x hx).hom
  letI : Algebra K A := f.toAlgebra
  letI : Algebra A R := g.toAlgebra
  letI := stalkScalars π x
  haveI : IsScalarTower K A R := by
    apply IsScalarTower.of_algebraMap_eq
    intro z
    let r := (Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop
    exact (C.presheaf.germ_res_apply (homOfLE (show V.val ≤ ⊤ from le_top))
      x hx (r z)).symm
  haveI : Algebra.IsStandardSmooth K A := (RingHom.isStandardSmooth_respectsIso.right _ E h).toAlgebra
  haveI := V.property.isLocalization_stalk ⟨x,hx⟩
  haveI : Algebra.FormallySmooth A R := Algebra.FormallySmooth.of_isLocalization
    (V.property.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
  exact Algebra.FormallySmooth.comp K A R

/-- An expansion of the curve at a geometric point over x. The
stalk parameter goes to u, reduction realizes the chosen embedding of
the residue field and the fraction map realizes the same expansion. -/
structure CurveExpansion (x : ClosedPlace C) {k : Type u} [Field k]
    (ι : C.residueField x.val →+* k) where
  w : C.presheaf.stalk x.val
  nonzero : w ≠ 0
  generates : maximalIdeal (C.presheaf.stalk x.val) = Ideal.span {w}
  E : C.presheaf.stalk x.val →+* PowerSeries k
  parameter : E w = PowerSeries.X
  centre : ∀ a, PowerSeries.constantCoeff k (E a) = ι (residue _ a)
  constants : letI := stalkScalars π x.val
              ∀ c : K, E (algebraMap K (C.presheaf.stalk x.val) c) =
                PowerSeries.C k (ι (residue _ (algebraMap K (C.presheaf.stalk x.val) c)))
  fieldMap : C.functionField →+* LaurentSeries k
  compat : ∀ a, fieldMap (algebraMap (C.presheaf.stalk x.val) C.functionField a) =
    HahnSeries.ofPowerSeries ℤ k (E a)

/-- The formal disk at each chosen geometric point, already defined
over its residue field if the embedding is the identity. -/
theorem curve_expansion [CharZero K] [IsSmooth π] [IsProper π]
    (hd : topologicalKrullDim C = 1) (x : ClosedPlace C) {k : Type u} [Field k] [CharZero k]
    (ι : C.residueField x.val →+* k) : Nonempty (CurveExpansion π x ι) := by
  classical
  let R := C.presheaf.stalk x.val
  letI := stalkScalars π x.val
  haveI := smooth_stalk_scalars π x.val
  haveI : IsDomain R := Function.Injective.isDomain (algebraMap R C.functionField)
    (IsFractionRing.injective R C.functionField)
  obtain ⟨w,hw,hm⟩ := curve_uniformizer π hd _ x.property
  let ρ := ι.comp (residue R)
  have hz : ρ w = 0 := by
    exact (congrArg ι ((residue_eq_zero_iff _).mpr
      (show w ∈ maximalIdeal R from hm.symm ▸ Ideal.mem_span_singleton_self w))).trans (map_zero ι)
  obtain ⟨E,he,hc,hk⟩ := parameter_taylor (K := K) ρ w hw hm hz
  have hinj : Function.Injective E := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    by_contra hn
    have H := curve_radical hd x.val a hn (show w ∈ maximalIdeal R from
      hm.symm ▸ Ideal.mem_span_singleton_self w)
    obtain ⟨n,h⟩ := Ideal.mem_radical_iff.mp H
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp h
    have H' := congrArg E hb
    rw [map_pow,he,map_mul,ha,zero_mul] at H'
    exact pow_ne_zero _ PowerSeries.X_ne_zero H'
  let j := (HahnSeries.ofPowerSeries ℤ k).comp E
  have hj : Function.Injective j := HahnSeries.ofPowerSeries_injective.comp hinj
  exact ⟨⟨w,hw,hm,E,he,hc,hk,IsFractionRing.lift hj,IsFractionRing.lift_algebraMap hj⟩⟩

end
end OrbifoldMordell
