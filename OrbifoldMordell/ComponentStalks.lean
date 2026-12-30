import OrbifoldMordell.StalkComparison

/-! The local ring of the special fibre at a prime above t.

The construction uses the universal properties of local spectra,
localization and pullback. Finite length identifies component generic points.
No smoothness or factoriality assumption is needed for the stalk quotient.
-/

namespace OrbifoldMordell

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped AlgebraicGeometry
universe u

section
variable {M Y : Scheme.{u}} {x : M}

private theorem generic_of_no_generalization (y : Y) (h : ∀ z : Y, z ⤳ y → z = y) :
    y ∈ genericPoints Y := by
  let c : irreducibleComponents Y := ⟨_,irreducibleComponent_mem_irreducibleComponents y⟩
  let g := genericPoints.ofComponent c
  have H : g.val ⤳ y := by
    rw [specializes_iff_mem_closure, (genericPoints.isGenericPoint_ofComponent c).def]
    exact mem_irreducibleComponent
  exact h _ H ▸ g.property

private theorem localize_at_centre {R T : CommRingCat.{u}} [IsLocalRing T]
    (I : Ideal R) [I.IsPrime] (g : R ⟶ T)
    (hI : (Spec.map g).base (closedPoint T) = (⟨I,inferInstance⟩ : PrimeSpectrum R)) :
    ∃ a : CommRingCat.of (Localization.AtPrime I) ⟶ T,
      CommRingCat.ofHom (algebraMap R (Localization.AtPrime I)) ≫ a = g := by
  have hc : Ideal.comap g.hom (maximalIdeal T) = I := congrArg PrimeSpectrum.asIdeal hI
  have hs : ∀ z : I.primeCompl, IsUnit (g.hom z.val) := by
    intro z
    apply not_mem_maximalIdeal.mp
    change z.val ∉ Ideal.comap g.hom (maximalIdeal T)
    rw [hc]
    exact z.property
  let a := IsLocalization.lift (S := Localization.AtPrime I) hs
  refine ⟨CommRingCat.ofHom a, CommRingCat.hom_ext (RingHom.ext fun z => ?_)⟩
  exact IsLocalization.lift_eq hs z

private theorem to_stalk_of_specializes {T : CommRingCat.{u}} [IsLocalRing T]
    (f : Spec T ⟶ M) (h : f.base (closedPoint T) ⤳ x) :
    ∃ g : M.presheaf.stalk x ⟶ T, Spec.map g ≫ M.fromSpecStalk x = f := by
  refine ⟨M.presheaf.stalkSpecializes h ≫ Scheme.stalkClosedPointTo f, ?_⟩
  rw [Spec.map_comp, Category.assoc, Scheme.Spec_map_stalkSpecializes_fromSpecStalk,
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

/-- At the image y of the closed point of Spec A → M, a morphism
Spec T → M centred at y factors through the corresponding localization
of the stalk at x. -/
private theorem through_localization (x : M) (I : Ideal (M.presheaf.stalk x)) [I.IsPrime]
    {T : CommRingCat.{u}} [IsLocalRing T] (f : Spec T ⟶ M)
    (hf : f.base (closedPoint T) = (M.fromSpecStalk x).base (⟨I,inferInstance⟩ :
      PrimeSpectrum (M.presheaf.stalk x))) :
    ∃ a : CommRingCat.of (Localization.AtPrime I) ⟶ T,
      Spec.map a ≫ Spec.map (CommRingCat.ofHom (algebraMap (M.presheaf.stalk x)
        (Localization.AtPrime I))) ≫ M.fromSpecStalk x = f := by
  have h : f.base (closedPoint T) ⤳ x := by
    change f.base (closedPoint T) ∈ {y : M | y ⤳ x}
    rw [← Scheme.range_fromSpecStalk]
    exact ⟨_,hf.symm⟩
  obtain ⟨g,hg⟩ := to_stalk_of_specializes f h
  have hg' : (Spec.map g).base (closedPoint T) = (⟨I,inferInstance⟩ :
      PrimeSpectrum (M.presheaf.stalk x)) := by
    apply (M.fromSpecStalk x).isEmbedding.injective
    exact (congrArg (fun z : Spec T ⟶ M => z.base (closedPoint T)) hg).trans hf
  obtain ⟨a,ha⟩ := localize_at_centre I g hg'
  refine ⟨a,?_⟩
  rw [← Category.assoc, ← Spec.map_comp, ha, hg]

end

section
variable {k : Type u} [Field k] {M : Scheme.{u}}
    (π : M ⟶ Spec (.of (PowerSeries k)))

private theorem spec_fibre_parameter (x : M) :
    M.fromSpecStalk x ≫ π = Spec.map ((Scheme.ΓSpecIso (.of (PowerSeries k))).inv ≫
      π.appTop ≫ M.presheaf.germ ⊤ x trivial) := by
  rw [← Scheme.Spec_map_stalkMap_fromSpecStalk, Scheme.Spec_fromSpecStalk, ← Spec.map_comp,
    Category.assoc, Scheme.stalkMap_germ]
  rfl

/-- The categorical special fibre is cut out on the local spectrum at x
by the single germ of the parameter. -/
theorem local_specialFibre_lift (x : M) {T : CommRingCat.{u}} (a : M.presheaf.stalk x ⟶ T) :
    let b := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k))
    (∃ h : Spec T ⟶ pullback π b, h ≫ pullback.fst π b = Spec.map a ≫ M.fromSpecStalk x) ↔
      a.hom (fibreParameter π x) = 0 := by
  intro b
  let c := (Scheme.ΓSpecIso (.of (PowerSeries k))).inv ≫ π.appTop ≫ M.presheaf.germ ⊤ x trivial
  have H : (Spec.map a ≫ M.fromSpecStalk x) ≫ π = Spec.map (c ≫ a) := by
    rw [Category.assoc, spec_fibre_parameter, ← Spec.map_comp]
  constructor
  · rintro ⟨h,hh⟩
    let d := Spec.preimage (h ≫ pullback.snd π b)
    have hcd : c ≫ a = CommRingCat.ofHom (PowerSeries.constantCoeff k) ≫ d := by
      apply Spec.map_injective
      rw [← H, ← hh, Category.assoc, pullback.condition, Spec.map_comp,
        show Spec.map d = _ from Spec.map_preimage _, Category.assoc]
    have hz := congrArg (fun z : CommRingCat.of (PowerSeries k) ⟶ T =>
      z.hom PowerSeries.X) hcd
    exact hz.trans (by change d.hom (PowerSeries.constantCoeff k PowerSeries.X) = 0; simp)
  · intro ht
    let d := CommRingCat.ofHom (PowerSeries.C k) ≫ c ≫ a
    have H' : c ≫ a = CommRingCat.ofHom (PowerSeries.constantCoeff k) ≫ d := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro z
      let g := (c ≫ a).hom
      change g z = g (PowerSeries.C k (PowerSeries.constantCoeff k z))
      rw [← sub_eq_zero, ← map_sub]
      have hd : PowerSeries.X ∣ z - PowerSeries.C k (PowerSeries.constantCoeff k z) := by
        rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
      obtain ⟨v,hv⟩ := hd
      rw [hv, map_mul, show g PowerSeries.X = 0 from ht, zero_mul]
    have he : (Spec.map a ≫ M.fromSpecStalk x) ≫ π = Spec.map d ≫ b := by
      rw [H,H', Spec.map_comp]
    exact ⟨pullback.lift _ _ he, pullback.lift_fst _ _ _⟩

end
section
variable {M Y : Scheme.{u}} {A : Type u} [CommRing A] [IsLocalRing A]

/-- Passing to the quotient of a localized test ring gives the actual
stalk of the closed subscheme. The universal property is checked on
arbitrary local test rings. -/
private theorem quotient_stalk (j : Y ⟶ M) [Mono j] (s : Spec (.of A) ⟶ M) [Mono s]
    (hs : ∀ {T : CommRingCat.{u}} [IsLocalRing T] (f : Spec T ⟶ M),
      f.base (closedPoint T) = s.base (closedPoint A) →
      ∃ a : CommRingCat.of A ⟶ T, Spec.map a ≫ s = f)
    (t : A) (ht : t ∈ maximalIdeal A)
    (hcut : ∀ {T : CommRingCat.{u}} (a : CommRingCat.of A ⟶ T),
      (∃ h : Spec T ⟶ Y, h ≫ j = Spec.map a ≫ s) ↔ a.hom t = 0) :
    ∃ (y : Y) (q : A →+* Y.presheaf.stalk y), Function.Surjective q ∧
      RingHom.ker q = Ideal.span {t} := by
  let J := Ideal.span {t}
  have hJ : J ≤ maximalIdeal A := (Ideal.span_singleton_le_iff_mem _).mpr ht
  let B := A ⧸ J
  haveI : Nontrivial B := Ideal.Quotient.nontrivial
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hJ)
  let b := Ideal.Quotient.mk J
  haveI : IsLocalRing B := IsLocalRing.of_surjective' b Ideal.Quotient.mk_surjective
  let b' := CommRingCat.ofHom b
  haveI : IsLocalHom b'.hom := isLocalHom_of_le_jacobson_bot J
    (hJ.trans (maximalIdeal_le_jacobson _))
  obtain ⟨α,hα⟩ := (hcut b').mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t))
  let y := α.base (closedPoint B)
  let S := Y.presheaf.stalk y
  let g := Y.fromSpecStalk y ≫ j
  have hg : g.base (closedPoint S) = s.base (closedPoint A) := by
    change j.base ((Y.fromSpecStalk y).base (closedPoint S)) = _
    rw [Scheme.fromSpecStalk_closedPoint]
    exact (congrArg (fun z : Spec (.of B) ⟶ M => z.base (closedPoint B)) hα).trans
      (congrArg s.base (show (Spec.map b').base (closedPoint B) = closedPoint A from Spec_closedPoint))
  obtain ⟨a,ha⟩ := hs g hg
  have ht0 : a.hom t = 0 := (hcut a).mp ⟨Y.fromSpecStalk y, ha.symm⟩
  let u := Scheme.stalkClosedPointTo α
  have hu : Spec.map u ≫ g = Spec.map b' ≫ s := by
    unfold g
    rw [← Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    exact hα
  have hau : a ≫ u = b' := by
    apply Spec.map_injective
    rw [Spec.map_comp]
    apply (cancel_mono s).mp
    rw [Category.assoc, ha, hu]
  have hker : RingHom.ker a.hom = J := by
    apply le_antisymm
    · intro z hz
      have H := congrArg (fun v : CommRingCat.of A ⟶ CommRingCat.of B => v.hom z) hau
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact H.symm.trans (by change u.hom (a.hom z) = 0; rw [RingHom.mem_ker.mp hz, map_zero])
    · exact (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr ht0)
  let v : CommRingCat.of B ⟶ S := CommRingCat.ofHom
    (Ideal.Quotient.lift J a.hom fun z hz => RingHom.mem_ker.mp (hker.symm ▸ hz))
  have hb : b' ≫ v = a := CommRingCat.hom_ext (RingHom.ext fun z => rfl)
  have huv : u ≫ v = 𝟙 S := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id]
    haveI : Mono g := by unfold g; infer_instance
    apply (cancel_mono g).mp
    rw [Category.assoc, hu, ← Category.assoc, ← Spec.map_comp, hb, ha, Category.id_comp]
  refine ⟨y,a.hom, fun z => ?_,hker⟩
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (u.hom z)
  refine ⟨x,?_⟩
  change v.hom (b x) = z
  rw [show b x = _ from hx]
  exact congrArg (fun e : S ⟶ S => e.hom z) huv

end

/-- A point with a finite-length stalk has no proper generalization.
Thus it is the generic point of an irreducible component. -/
theorem genericPoint_of_finite_stalk {Y : Scheme.{u}} (y : Y)
    (h : Module.length (Y.presheaf.stalk y) (Y.presheaf.stalk y) ≠ ⊤) :
    y ∈ genericPoints Y := by
  let R := Y.presheaf.stalk y
  haveI : IsArtinianRing R :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp h)).2
  apply generic_of_no_generalization
  intro z hz
  have he : z ∈ Set.range (Y.fromSpecStalk y).base := by
    rw [Scheme.range_fromSpecStalk]
    exact hz
  obtain ⟨p,rfl⟩ := he
  have hp : p = closedPoint R := PrimeSpectrum.ext ((isMaximal_iff R).mp
    ((IsArtinianRing.isPrime_iff_isMaximal _).mp p.isPrime))
  rw [hp]
  exact Scheme.fromSpecStalk_closedPoint

section
variable {k : Type u} [Field k] {M : Scheme.{u}} (π : M ⟶ Spec (.of (PowerSeries k)))

/-- Localization at any prime containing t, followed by reduction modulo
t, computes the corresponding local ring on the special fibre. -/
theorem specialFibre_quotient_at_prime (x : M) (I : Ideal (M.presheaf.stalk x)) [I.IsPrime]
    (ht : fibreParameter π x ∈ I) :
    let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
    ∃ (y : Y) (q : Localization.AtPrime I →+* Y.presheaf.stalk y),
      Function.Surjective q ∧ RingHom.ker q =
        Ideal.span {algebraMap (M.presheaf.stalk x) (Localization.AtPrime I) (fibreParameter π x)} := by
  let b := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k))
  let j := pullback.fst π b
  let R := M.presheaf.stalk x
  let A := Localization.AtPrime I
  let a := CommRingCat.ofHom (algebraMap R A)
  let s := Spec.map a ≫ M.fromSpecStalk x
  haveI : IsClosedImmersion b := IsClosedImmersion.spec_of_surjective _
    (fun z => ⟨PowerSeries.C k z,PowerSeries.constantCoeff_C z⟩)
  haveI : IsClosedImmersion j := MorphismProperty.pullback_fst (P := @IsClosedImmersion) π b inferInstance
  haveI : IsPreimmersion (Spec.map a) := IsPreimmersion.of_isLocalization I.primeCompl
  haveI : Mono s := by unfold s; infer_instance
  apply quotient_stalk j s _ (a.hom (fibreParameter π x))
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff A I _).mpr ht)
  · intro T g
    have H := local_specialFibre_lift π x (a ≫ g)
    rw [Spec.map_comp, Category.assoc] at H
    exact H
  · intro T _ f hf
    apply through_localization x I f
    refine hf.trans (congrArg (M.fromSpecStalk x).base ?_)
    exact PrimeSpectrum.ext (IsLocalization.AtPrime.comap_maximalIdeal A I)

/-- For a local prime factor of t the quotient above is Artinian, so
the point of the fibre is a component generic point. -/
theorem componentStalkQuotients [Flat π] [AlgebraicGeometry.IsIntegral M]
    (hreg : RegularScheme M) : ComponentStalkQuotients π := by
  intro x p hp hd I hI heq
  haveI : IsNoetherianRing (M.presheaf.stalk x) := (hreg x).1
  haveI : IsDomain (M.presheaf.stalk x) := Function.Injective.isDomain
    (algebraMap (M.presheaf.stalk x) M.functionField)
    (IsFractionRing.injective (M.presheaf.stalk x) M.functionField)
  have ht : fibreParameter π x ∈ I := by rw [heq,Ideal.mem_span_singleton]; exact hd
  obtain ⟨y,q,hs,hq⟩ := specialFibre_quotient_at_prime π x I ht
  obtain ⟨c,hc,hnd⟩ :=
    (FiniteMultiplicity.of_prime_left hp (fibreParameter_ne_zero π x)).exists_eq_pow_mul_and_not_dvd
  have hl := prime_local_quotient_length I hp heq hc hnd q hs hq
  have hy := genericPoint_of_finite_stalk y (by rw [hl]; exact ENat.coe_ne_top _)
  exact ⟨⟨y,hy⟩,q,hs,hq⟩

/-- The multisection degree formula in Lemma 2.1 requires no
component-realization hypothesis. Here the remaining input is precisely
local factoriality of the model. -/
theorem closed_degree_sum_of_factorial [IsProper π] [Flat π] [AlgebraicGeometry.IsIntegral M]
    [CharZero k] [IsAlgClosed k] (hreg : RegularScheme M) (hfac : FactorialStalks M) :
    let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
    let ρ := pullback.snd π η
    let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
    ∀ n ∈ closedDegrees ρ, 0 < n ∧ ∃ l : List ℕ,
      (∀ a ∈ l, a ∈ componentDegrees Y) ∧ l.sum = n := by
  classical
  intro η ρ Y n hn
  haveI : IsProper ρ := MorphismProperty.pullback_snd (P := @IsProper) π η inferInstance
  have h := closedDegrees_subset_localDegrees ρ hn
  have hf := fibreFactorization_of_quotients π hreg hfac (componentStalkQuotients π hreg)
  obtain ⟨hfin,_⟩ := specialFibre_minimum π
  obtain ⟨l,hl,heq⟩ := degreeSum_of_fibreFactorization π hf hfin.toFinset
    (fun _ ha => hfin.mem_toFinset.mpr ha) n h
  exact ⟨h.choose,l,fun i hi => hfin.mem_toFinset.mp (hl i hi),heq⟩

/-- Only the local factoriality theorem and component realization remain
as inputs in this reduction of the paper's local index lemma. -/
theorem localIndex_of_factorial_and_realization (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (geometry : ∀ (M : Scheme.{u}) (π : M ⟶ Spec (.of (PowerSeries k))),
      let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
      let ρ := pullback.snd π η
      AlgebraicGeometry.IsIntegral M → RegularScheme M → IsProper π → Flat π →
        GeometricallyIntegral ρ → IsSmooth ρ → FactorialStalks M ∧ ComponentRealization π) :
    LocalIndexStatement k := by
  apply localIndex_of_stalk_quotients
  intro M π η ρ hi hreg hp hflat hg hs
  obtain ⟨hfac,hr⟩ := geometry M π hi hreg hp hflat hg hs
  exact ⟨hfac,componentStalkQuotients π hreg,hr⟩

end
end OrbifoldMordell
