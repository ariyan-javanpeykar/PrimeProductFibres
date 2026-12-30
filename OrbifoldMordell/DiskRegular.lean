import OrbifoldMordell.DiskRigid

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped AlgebraicGeometry

open private OrbifoldMordell.stalk_noetherian from OrbifoldMordell.FibreLengths

private theorem regular_of_equiv {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    (e : R ≃+* S) (hr : ringKrullDim R = (maximalIdeal R).spanFinrank) :
    ringKrullDim S = (maximalIdeal S).spanFinrank := by
  let f := e.toRingHom
  haveI : IsLocalHom f := ⟨fun x hx => by simpa [f] using (hx.map e.symm)⟩
  have h : Ideal.comap f (maximalIdeal S) = maximalIdeal R :=
    ((local_hom_TFAE f).out 0 4 rfl rfl).mp ‹_›
  exact regular_flat_ascent f (RingHom.Flat.of_bijective e.bijective)
    (by rw [← h,Ideal.map_comap_of_surjective f e.surjective]) hr

private theorem noetherian_disk {k : Type u} [Field k] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (.of (PowerSeries k))) [LocallyOfFiniteType π] : IsLocallyNoetherian Y := by
  constructor
  intro V
  let U := (Spec (.of (PowerSeries k))).affineOpens
  let W : U := ⟨⊤, isAffineOpen_top _⟩
  have h : V.val ≤ π ⁻¹ᵁ W.val := by simp [W]
  letI : Algebra Γ(Spec (.of (PowerSeries k)), W.val) Γ(Y, V.val) :=
    (π.appLE W.val V.val h).hom.toAlgebra
  haveI : Algebra.FiniteType Γ(Spec (.of (PowerSeries k)), W.val) Γ(Y,V.val) :=
    HasRingHomProperty.appLE @LocallyOfFiniteType π ‹_› W V h
  haveI := IsLocallyNoetherian.component_noetherian W
  exact Algebra.FiniteType.isNoetherianRing Γ(Spec (.of (PowerSeries k)), W.val) _

/-- On the punctured disk regularity follows from smoothness of the
generic fibre. This compares the actual stalks using the open immersion. -/
theorem regular_on_punctured_disk {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    (ψ : Y ⟶ Spec (.of (PowerSeries k))) [IsProper ψ] :
    let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
    IsSmooth (pullback.snd ψ η) → ∀ y : Y, ψ.base y ≠ closedPoint (PowerSeries k) →
      let S := Y.presheaf.stalk y
      IsNoetherianRing S ∧ ringKrullDim S = (maximalIdeal S).spanFinrank := by
  intro η hs y hy
  haveI : CharZero (LaurentSeries k) :=
    charZero_of_injective_algebraMap (algebraMap k (LaurentSeries k)).injective
  haveI : IsProper (pullback.snd ψ η) :=
    MorphismProperty.pullback_snd (P := @IsProper) ψ η inferInstance
  have hr := regular_of_smooth (pullback.snd ψ η)
  haveI : IsOpenImmersion η := IsOpenImmersion.of_isLocalization (S := LaurentSeries k) PowerSeries.X
  have h : y ∈ Set.range (pullback.fst ψ η).base := by
    rw [Scheme.Pullback.range_fst]
    change ψ.base y ∈ Set.range (PrimeSpectrum.comap (algebraMap (PowerSeries k) (LaurentSeries k)))
    rw [PrimeSpectrum.localization_away_comap_range (LaurentSeries k) PowerSeries.X]
    apply (PrimeSpectrum.mem_basicOpen _ _).mpr
    intro ht
    apply hy
    apply PrimeSpectrum.ext
    apply le_antisymm (le_maximalIdeal (ψ.base y).isPrime.ne_top)
    change maximalIdeal (PowerSeries k) ≤ _
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact (Ideal.span_singleton_le_iff_mem _).mpr ht
  obtain ⟨z,rfl⟩ := h
  haveI := noetherian_disk ψ
  haveI := OrbifoldMordell.stalk_noetherian Y ((pullback.fst ψ η).base z)
  haveI := (hr z).1
  let e := (asIso ((pullback.fst ψ η).stalkMap z)).commRingCatIsoToRingEquiv
  exact ⟨inferInstance,regular_of_equiv e.symm (hr z).2⟩

end OrbifoldMordell
