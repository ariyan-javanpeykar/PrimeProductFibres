import OrbifoldMordell.ProjectiveModel

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped AlgebraicGeometry

private theorem principal_localization {R S : Type u} [CommRing R] [CommRing S]
    [IsPrincipalIdealRing R] [Algebra R S] (M : Submonoid R) [IsLocalization M S] :
    IsPrincipalIdealRing S := by
  constructor
  intro I
  obtain ⟨z,hz⟩ := Submodule.IsPrincipal.principal (I.comap (algebraMap R S))
  have H := IsLocalization.map_comap M S I
  rw [show I.comap (algebraMap R S) = Ideal.span {z} from hz,Ideal.map_span,Set.image_singleton] at H
  exact ⟨algebraMap R S z,H.symm⟩

theorem affine_stalk_pid {R : Type u} [CommRing R] [IsPrincipalIdealRing R] (x : PrimeSpectrum R) :
    IsPrincipalIdealRing ((Spec (.of R)).presheaf.stalk x) := by
  haveI : IsPrincipalIdealRing (Localization.AtPrime x.asIdeal) :=
    principal_localization x.asIdeal.primeCompl
  let e := (StructureSheaf.stalkIso R x).commRingCatIsoToRingEquiv.symm
  exact IsPrincipalIdealRing.of_surjective e e.surjective

/-- Flatness on a principal affine base follows from a point above the
generic point and integrality of the source. -/
theorem affine_model_flat {R L : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Field L] {Y : Scheme.{u}} [IsIntegral Y]
    (ψ : Y ⟶ Spec (.of R)) (a : R →+* L) (ha : Function.Injective a)
    (h : Nonempty (pullback ψ (Spec.map (CommRingCat.ofHom a)) : Scheme.{u})) : Flat ψ := by
  let b := Spec.map (CommRingCat.ofHom a)
  let y := h.some
  let z := (pullback.fst ψ b).base y
  have he : ψ.base z = genericPoint (Spec (.of R)) := by
    have H : ψ.base z = b.base (⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum L) := by
      unfold z
      rw [← Scheme.comp_base_apply,pullback.condition,Scheme.comp_base_apply]
      exact congrArg b.base (Subsingleton.elim (α := PrimeSpectrum L) _ _)
    rw [H]
    apply Specializes.antisymm _ (genericPoint_specializes _) |>.eq
    apply (PrimeSpectrum.le_iff_specializes _ _).mp
    show Ideal.comap a ⊥ ≤ (genericPoint (Spec (.of R)) : PrimeSpectrum R).asIdeal
    intro w hw
    have e : w = 0 := ha ((show a w = 0 from hw).trans (map_zero a).symm)
    rw [e]
    exact Ideal.zero_mem _
  apply Flat.of_stalkMap
  intro x
  haveI := affine_stalk_pid (R := R) (ψ.base x)
  haveI : IsDomain (Y.presheaf.stalk x) := Function.Injective.isDomain
    (algebraMap (Y.presheaf.stalk x) Y.functionField) (IsFractionRing.injective _ _)
  exact flat_of_pid_injective _ (dominant_stalk_injective ψ ⟨z,he⟩ x)

/-- A k-rational point gives the same scheme-theoretic fibre as the
underlying scheme point with its own residue field. -/
theorem rational_fibre_degrees {k : Type u} [Field k] {C X : Scheme.{u}} (f : X ⟶ C)
    (π : C ⟶ Spec (.of k)) (P : Spec (.of k) ⟶ C) (h : P ≫ π = 𝟙 _) :
    componentDegrees (f.fiber (P.base (closedPoint k))) = componentDegrees (pullback f P) := by
  let y := P.base (closedPoint k)
  let β := Spec.preimage (C.fromSpecResidueField y ≫ π)
  let γ := (Scheme.SpecToEquivOfField k C P).2
  have H : Spec.map γ ≫ C.fromSpecResidueField y = P :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k C P
  have hβγ : β ≫ γ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc, H, h,Spec.map_id]
  have hi : Function.Injective γ.hom :=
    (show C.residueField y →+* k from γ.hom).injective
  have hγβ : γ ≫ β = 𝟙 _ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    apply hi
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hβγ) (γ.hom z)
  haveI : IsIso γ := ⟨β,hγβ,hβγ⟩
  let a := pullback.map f P f (C.fromSpecResidueField y) (𝟙 _) (Spec.map γ) (𝟙 _)
    (by simp) (by rw [H,Category.comp_id])
  exact componentDegrees_iso (asIso a).symm

end OrbifoldMordell
