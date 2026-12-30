import OrbifoldMordell.FlatLength

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped AlgebraicGeometry

open private OrbifoldMordell.generic_of_no_generalization from OrbifoldMordell.ComponentStalks
open private OrbifoldMordell.stalk_noetherian from OrbifoldMordell.FibreLengths

open private OrbifoldMordell.flat_generalizing from OrbifoldMordell.FlatGeneric

theorem flat_maps_generic {Y V : Scheme.{u}} (p : Y ⟶ V) [Flat p] (y : genericPoints Y) :
    p.base y.val ∈ genericPoints V := by
  apply OrbifoldMordell.generic_of_no_generalization
  intro x hx
  obtain ⟨z,hz,rfl⟩ := OrbifoldMordell.flat_generalizing p hx
  have H := y.property.2 isIrreducible_singleton.closure hz.closure_subset
  exact congrArg p.base (hz.antisymm (specializes_iff_closure_subset.mpr H)).eq

/-- All component multiplicities, as a set, are invariant under a
separable algebraic field extension. A component may split. -/
theorem componentDegrees_scalar {K : Type u} [Field K] [CharZero K]
    (L : Type u) [Field L] [Algebra K L] [Algebra.IsSeparable K L]
    {V : Scheme.{u}} (ρ : V ⟶ Spec (.of K)) [LocallyOfFiniteType ρ] [QuasiCompact ρ] :
    let b := Spec.map (CommRingCat.ofHom (algebraMap K L))
    componentDegrees (pullback ρ b) = componentDegrees V := by
  intro b
  let Y := pullback ρ b
  let p := pullback.fst ρ b
  let q := pullback.snd ρ b
  haveI : Flat b := by
    apply (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
    unfold RingHom.Flat
    infer_instance
  haveI : Flat p := inferInstanceAs (Flat (pullback.fst ρ b))
  haveI := noetherian_over_field ρ
  haveI : LocallyOfFiniteType q := MorphismProperty.pullback_snd (P := @LocallyOfFiniteType) ρ b inferInstance
  haveI : QuasiCompact q := MorphismProperty.pullback_snd (P := @QuasiCompact) ρ b inferInstance
  haveI := noetherian_over_field q
  have H (y : Y) (hy : p.base y ∈ genericPoints V) :
      Module.length (Y.presheaf.stalk y) (Y.presheaf.stalk y) =
      Module.length (V.presheaf.stalk (p.base y)) (V.presheaf.stalk (p.base y)) := by
    haveI := OrbifoldMordell.stalk_noetherian V (p.base y)
    haveI := OrbifoldMordell.stalk_noetherian Y y
    haveI := genericStalk_dimension_zero V ⟨p.base y,hy⟩
    haveI : CharZero (ResidueField (V.presheaf.stalk (p.base y))) := residue_charZero ρ _
    apply flat_local_length _ (Flat.stalkMap p y)
    exact map_maximal_of_rigid _ (scalar_fibre_rigid (L := L) ρ y)
  ext n
  constructor
  · rintro ⟨y,hy⟩
    have h := flat_maps_generic p y
    exact ⟨⟨p.base y.val,h⟩,(H y.val h).symm.trans hy⟩
  · rintro ⟨x,hx⟩
    have h : x.val ∈ Set.range p.base := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨(⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum L),Subsingleton.elim (α := PrimeSpectrum K) _ _⟩
    obtain ⟨y,he⟩ := h
    have hy : p.base y ∈ genericPoints V := he.symm ▸ x.property
    have hl := H y hy
    rw [he] at hl
    have hl' := hl.trans hx
    exact ⟨⟨y,genericPoint_of_finite_stalk _ (hl' ▸ ENat.coe_ne_top n)⟩,hl'⟩

end OrbifoldMordell
