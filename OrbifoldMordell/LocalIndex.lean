import OrbifoldMordell.Intersection

namespace OrbifoldMordell

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

/-- Lemma 2.1 for the generic fibre of the given model. Its proof
does not require smoothness or geometric integrality of that fibre. -/
theorem localIndex_regular {k : Type u} [Field k] [CharZero k]
    [IsAlgClosed k] {M : Scheme.{u}} (π : M ⟶ Spec (.of (PowerSeries k)))
    [IsProper π] [Flat π] [AlgebraicGeometry.IsIntegral M] (hreg : RegularScheme M) :
    let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
    let ρ := pullback.snd π η
    let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
    (∃ n, IsLeast (componentDegrees Y) n ∧ IsLeast (localDegrees ρ) n) ∧
      (∀ a, (∀ n ∈ componentDegrees Y, a ∣ n) ↔ ∀ n ∈ closedDegrees ρ, a ∣ n) := by
  classical
  intro η ρ Y
  have hr := componentRealization π hreg
  haveI : IsProper ρ := MorphismProperty.pullback_snd (P := @IsProper) π η inferInstance
  obtain ⟨hfin,n,_,hn⟩ := specialFibre_minimum π
  let A := hfin.toFinset
  have hA : A.Nonempty := ⟨n,hfin.mem_toFinset.mpr hn.1⟩
  have heq : ∀ i, i ∈ A ↔ i ∈ componentDegrees Y := fun _ => hfin.mem_toFinset
  have hd := degreeSum_of_regular π hreg A fun i hi => (heq i).mpr hi
  have hreal : ∀ i ∈ A, i ∈ localDegrees ρ := fun i hi =>
    closedDegrees_subset_localDegrees ρ (hr ((heq i).mp hi))
  obtain ⟨hl,hdvd⟩ := degree_min_and_divisors A hA (localDegrees ρ) hreal
    (fun e he => ⟨he.choose,hd e he⟩)
  refine ⟨⟨A.min' hA, ⟨(heq _).mp (A.min'_mem hA), fun i hi => A.min'_le i ((heq i).mpr hi)⟩,hl⟩,
    fun a => ?_⟩
  rw [closed_divisors_iff_local ρ, ← hdvd, Finset.dvd_gcd_iff]
  simp only [heq, id_eq]

/-- At a prime-product place the larger prime occurs as a component
length too. Knowing the minimum and gcd alone would not give this. -/
theorem prime_components_regular {k : Type u} [Field k] [CharZero k]
    [IsAlgClosed k] {M : Scheme.{u}} (π : M ⟶ Spec (.of (PowerSeries k)))
    [IsProper π] [Flat π] [AlgebraicGeometry.IsIntegral M] (hreg : RegularScheme M)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
    let ρ := pullback.snd π η
    let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
    localDegrees ρ = {e : ℕ | 0 < e ∧ (p ∣ e ∨ q ∣ e)} →
      IsLeast (componentDegrees Y) p ∧ q ∈ componentDegrees Y ∧
        ∀ a, (∀ n ∈ componentDegrees Y, a ∣ n) → a ∣ 1 := by
  classical
  intro η ρ Y H
  have hr := componentRealization π hreg
  haveI : IsProper ρ := MorphismProperty.pullback_snd (P := @IsProper) π η inferInstance
  obtain ⟨⟨m,hm,hl⟩,hd⟩ := localIndex_regular π hreg
  have hs : IsLeast (localDegrees ρ) p := H.symm ▸ least_prime_degree hp.pos hpq.le
  have hq' : q ∈ localDegrees ρ := H.symm ▸ (show q ∈ {e : ℕ | 0 < e ∧ (p ∣ e ∨ q ∣ e)}
    from ⟨hq.pos,.inr dvd_rfl⟩)
  obtain ⟨hfin,_⟩ := specialFibre_minimum π
  let A := hfin.toFinset
  have hsum : DegreeSum A q := degreeSum_of_regular π hreg A
    (fun _ hi => hfin.mem_toFinset.mpr hi) q hq'
  have ha (i : ℕ) (hi : i ∈ A) : 0 < i ∧ (p ∣ i ∨ q ∣ i) := by
    have H' := closedDegrees_subset_localDegrees ρ (hr (hfin.mem_toFinset.mp hi))
    rwa [H] at H'
  have hcop := (Nat.coprime_primes hp hq).mpr hpq.ne
  refine ⟨(hl.unique hs) ▸ hm, hfin.mem_toFinset.mp
    (component_of_degree_sum (hp.coprime_iff_not_dvd.mp hcop) ha hsum), fun a h => ?_⟩
  exact index_one_of_coprime_localDegrees ρ hs.1 hq' hcop a ((hd a).mp h)

/-- Both equalities of Lemma 2.1 with the hypotheses of LocalIndexStatement. -/
theorem localIndex (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] :
    LocalIndexStatement k := by
  intro M π η V ρ Y hi hreg hp hflat _ _
  exact localIndex_regular π hreg

/-- Transport the positive ramification degrees through an isomorphism
over the Laurent series field. -/
theorem localDegrees_over_iso {k : Type u} [Field k] {V W : Scheme.{u}}
    (ρ : V ⟶ Spec (.of (LaurentSeries k))) (σ : W ⟶ Spec (.of (LaurentSeries k)))
    (i : V ≅ W) (hi : i.hom ≫ σ = ρ) : localDegrees ρ = localDegrees σ := by
  ext e
  constructor
  · rintro ⟨he,P,hP⟩
    exact ⟨he,P ≫ i.hom,by rw [Category.assoc,hi,hP]⟩
  · rintro ⟨he,P,hP⟩
    exact ⟨he,P ≫ i.inv,by rw [← hi,Category.assoc,Iso.inv_hom_id_assoc,hP]⟩

/-- Lemma 2.1 for a separately specified variety and model, with the
identification of the generic fibre over K included explicitly. -/
theorem localIndex_of_model {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {M V : Scheme.{u}} (π : M ⟶ Spec (.of (PowerSeries k)))
    [IsProper π] [Flat π] [AlgebraicGeometry.IsIntegral M] (hreg : RegularScheme M)
    (ρ : V ⟶ Spec (.of (LaurentSeries k))) [IsProper ρ] :
    let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
    let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
    ∀ i : pullback π η ≅ V, i.hom ≫ ρ = pullback.snd π η →
      (∃ n, IsLeast (componentDegrees Y) n ∧ IsLeast (localDegrees ρ) n) ∧
        (∀ a, (∀ n ∈ componentDegrees Y, a ∣ n) ↔ ∀ n ∈ closedDegrees ρ, a ∣ n) := by
  intro η Y i hi
  haveI : IsProper (pullback.snd π η) :=
    MorphismProperty.pullback_snd (P := @IsProper) π η inferInstance
  have H := localDegrees_over_iso _ _ i hi
  obtain ⟨⟨n,h₁,h₂⟩,hd⟩ := localIndex_regular π hreg
  refine ⟨⟨n,h₁,H ▸ h₂⟩,fun a => ?_⟩
  rw [hd,closed_divisors_iff_local,closed_divisors_iff_local,H]

end OrbifoldMordell
