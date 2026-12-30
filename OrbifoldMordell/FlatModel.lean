import OrbifoldMordell.SmoothModel

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped AlgebraicGeometry

open private OrbifoldMordell.stalk_noetherian from OrbifoldMordell.FibreLengths

variable {K : Type u} [Field K] {C X : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of K)) (f : X ⟶ C)

/-- A model with nonempty generic fibre meets the generic point. -/
theorem meets_generic {V : Scheme.{u}} [Nonempty V] {ρ : V ⟶ Spec (.of C.functionField)}
    (h : HasGenericFibre f ρ) : genericPoint C ∈ Set.range f.base := by
  let η := C.fromSpecStalk (genericPoint C)
  obtain ⟨i,_⟩ := h
  let z := i.inv.base (Classical.arbitrary V)
  refine ⟨(pullback.fst f η).base z,?_⟩
  rw [← Scheme.comp_base_apply,pullback.condition,Scheme.comp_base_apply]
  have hη : η.base ((pullback.snd f η).base z) ∈ Set.range η.base := Set.mem_range_self _
  rw [show Set.range η.base = _ from C.range_fromSpecStalk] at hη
  exact (Specializes.antisymm hη (genericPoint_specializes _)).eq

theorem surjective_of_generic [IsProper f] (hg : genericPoint C ∈ Set.range f.base) :
    Surjective f := by
  apply (surjective_iff _).mpr
  exact fun z => (genericPoint_specializes z).mem_closed f.isClosedMap.isClosed_range hg

theorem dominant_stalk_injective [IsIntegral X] (hg : genericPoint C ∈ Set.range f.base) (x : X) :
    Function.Injective (f.stalkMap x).hom := by
  obtain ⟨z,hz⟩ := hg
  have he : f.base (genericPoint X) = genericPoint C :=
    (((genericPoint_specializes z).map f.continuous).trans
      (show f.base z ⤳ genericPoint C from hz ▸ specializes_refl _)).antisymm
      (genericPoint_specializes _) |>.eq
  have hx : genericPoint X ∈ Set.range (X.fromSpecStalk x).base := by
    rw [X.range_fromSpecStalk]
    exact genericPoint_specializes _
  obtain ⟨p,hp⟩ := hx
  let R := C.presheaf.stalk (f.base x)
  haveI : IsDomain R := Function.Injective.isDomain (algebraMap R C.functionField)
    (IsFractionRing.injective _ _)
  let q : PrimeSpectrum R := ⟨⊥,Ideal.bot_prime⟩
  let g := C.fromSpecStalk (f.base x)
  have h : g.base (PrimeSpectrum.comap (f.stalkMap x).hom p) = genericPoint C := by
    change g.base ((Spec.map (f.stalkMap x)).base p) = genericPoint C
    rw [← Scheme.comp_base_apply,Scheme.Spec_map_stalkMap_fromSpecStalk,
      Scheme.comp_base_apply,hp,he]
  have hl : PrimeSpectrum.comap (f.stalkMap x).hom p ≤ q := by
    apply (PrimeSpectrum.le_iff_specializes _ _).mpr
    apply g.isEmbedding.isInducing.specializes_iff.mp
    rw [h]; exact genericPoint_specializes _
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  exact (show Ideal.comap (f.stalkMap x).hom p.asIdeal ≤ (⊥ : Ideal R) from hl)
    (show (f.stalkMap x).hom a ∈ p.asIdeal by rw [ha];exact p.asIdeal.zero_mem)

include π in
theorem curve_stalk_pid [CharZero K] [IsProper π] [IsSmooth π]
    (hd : topologicalKrullDim C = 1) (x : C) : IsPrincipalIdealRing (C.presheaf.stalk x) := by
  rcases closed_or_generic hd x with hx | rfl
  · let R := C.presheaf.stalk x
    haveI : IsDomain R := Function.Injective.isDomain (algebraMap R C.functionField)
      (IsFractionRing.injective _ _)
    haveI := noetherian_over_field π
    haveI := OrbifoldMordell.stalk_noetherian C x
    have hn : ¬ IsField R := fun h =>
      curve_maximal_ne_bot hd x hx (isField_iff_maximalIdeal_eq.mp h)
    obtain ⟨w,_,hw⟩ := curve_uniformizer π hd _ hx
    haveI : IsDiscreteValuationRing R := ((IsDiscreteValuationRing.TFAE R hn).out 4 0 rfl rfl).mp
      ⟨w,hw⟩
    infer_instance
  · exact inferInstanceAs (IsPrincipalIdealRing C.functionField)

include π in
/-- A dominant map from an integral scheme to a smooth proper
integral curve is flat, checked stalk by stalk. -/
theorem flat_of_dominant_curve [CharZero K] [IsProper π] [IsSmooth π]
    [IsIntegral X] (hd : topologicalKrullDim C = 1) (hg : genericPoint C ∈ Set.range f.base) :
    Flat f := by
  apply Flat.of_stalkMap
  intro x
  haveI := curve_stalk_pid π hd (f.base x)
  haveI : IsDomain (X.presheaf.stalk x) := Function.Injective.isDomain
    (algebraMap (X.presheaf.stalk x) X.functionField) (IsFractionRing.injective _ _)
  exact flat_of_pid_injective _ (dominant_stalk_injective f hg x)

end OrbifoldMordell
