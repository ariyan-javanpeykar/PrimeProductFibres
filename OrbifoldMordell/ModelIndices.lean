import OrbifoldMordell.LocalIndex

namespace OrbifoldMordell

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

section
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {M : Scheme.{u}} (π : M ⟶ Spec (.of (PowerSeries k)))
    [IsProper π] [Flat π] [AlgebraicGeometry.IsIntegral M]

/-- Transfer a least ramification degree to the least multiplicity
in any regular proper flat integral model over the complete base. -/
theorem model_minimum (hreg : RegularScheme M)
    {V : Scheme.{u}} (ρ : V ⟶ Spec (.of (LaurentSeries k)))
    {n : ℕ} (hn : IsLeast (localDegrees ρ) n) :
    let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
    let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
    ∀ i : pullback π η ≅ V, i.hom ≫ ρ = pullback.snd π η → IsLeast (componentDegrees Y) n := by
  intro η Y i hi
  obtain ⟨⟨m,hm,h⟩,_⟩ := localIndex_regular π hreg
  rw [localDegrees_over_iso _ _ i hi] at h
  exact h.unique hn ▸ hm

omit [IsAlgClosed k] in
private theorem diagonal_order_one (a : RatFunc k →+* LaurentSeries k)
    (ha : a ∈ ({ramifiedRationalMap k (by decide : 0 < 1),
      ramifiedInfinityMap k (by decide : 0 < 1)} : Set _)) :
    (a RatFunc.X).order.natAbs = 1 := by
  rcases ha with rfl | ha
  · simp [ramifiedRationalMap, RatFunc.coe_X, HahnSeries.order_single]
  · obtain rfl := Set.mem_singleton_iff.mp ha
    rw [ramifiedInfinityMap_X]
    have heq : (ramifiedParameter k 1)⁻¹ = HahnSeries.single (-1 : ℤ) (1 : k) := by
      apply inv_eq_of_mul_eq_one_right
      simp [ramifiedParameter, HahnSeries.single_mul_single, HahnSeries.single_zero_one]
    simp [heq, HahnSeries.order_single]

/-- Both places of (2.1), in arbitrary degree greater than one. -/
theorem diagonal_model_minimum (hreg : RegularScheme M) (r : ℕ) (hr : 1 < r+1)
    (a : RatFunc k →+* LaurentSeries k)
    (ha : a ∈ ({ramifiedRationalMap k (by decide : 0 < 1),
      ramifiedInfinityMap k (by decide : 0 < 1)} : Set _)) :
    let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
    let b := Spec.map (CommRingCat.ofHom a)
    let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
    ∀ i : pullback π η ≅ pullback (diagonalFamily k r) b,
      i.hom ≫ pullback.snd (diagonalFamily k r) b = pullback.snd π η →
      IsLeast (componentDegrees Y) (r+1).minFac := by
  intro η b Y
  apply model_minimum π hreg (pullback.snd (diagonalFamily k r) b)
  have ho := diagonal_order_one a ha
  have H (e : ℕ) (he : 0 < e) :
      e ∈ localDegrees (pullback.snd (diagonalFamily k r) b) ↔ 1 < e.gcd (r+1) := by
    simpa only [ho,Nat.mul_one] using projectivePullbackSpectrum (diagonalFamily k r)
      r RatFunc.X RatFunc.X_ne_zero (projectiveHypersurface_cutOutBy ..) a he
  have hp := Nat.minFac_prime hr.ne'
  constructor
  · apply (H _ hp.pos).mpr
    rw [Nat.gcd_eq_left (Nat.minFac_dvd _)]
    exact hp.one_lt
  · intro e he
    have hg := (H e he.choose).mp he
    exact (Nat.minFac_le_of_dvd hg (Nat.gcd_dvd_right _ _)).trans
      (Nat.le_of_dvd he.choose (Nat.gcd_dvd_left _ _))

/-- The two multiplicities and gcd in Remark 2.3 over the completed
local base at zero and infinity. -/
theorem diagonal_model_components (hreg : RegularScheme M) (r : ℕ)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hd : r+1 = p*q)
    (a : RatFunc k →+* LaurentSeries k)
    (ha : a ∈ ({ramifiedRationalMap k (by decide : 0 < 1),
      ramifiedInfinityMap k (by decide : 0 < 1)} : Set _)) :
    let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
    let b := Spec.map (CommRingCat.ofHom a)
    let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
    ∀ i : pullback π η ≅ pullback (diagonalFamily k r) b,
      i.hom ≫ pullback.snd (diagonalFamily k r) b = pullback.snd π η →
      IsLeast (componentDegrees Y) p ∧ q ∈ componentDegrees Y ∧
        ∀ a, (∀ n ∈ componentDegrees Y, a ∣ n) → a ∣ 1 := by
  intro η b Y i hi
  apply prime_components_regular π hreg hp hq hpq
  rw [localDegrees_over_iso _ _ i hi]
  have ho := diagonal_order_one a ha
  ext e
  have H (he : 0 < e) :
      e ∈ localDegrees (pullback.snd (diagonalFamily k r) b) ↔ p ∣ e ∨ q ∣ e := by
    simpa only [ho,Nat.mul_one,hd,gcd_prime_product hp hq] using
      projectivePullbackSpectrum (diagonalFamily k r) r RatFunc.X RatFunc.X_ne_zero
        (projectiveHypersurface_cutOutBy ..) a he
  exact ⟨fun h => ⟨h.choose,(H h.choose).mp h⟩,fun h => (H h.1).mpr h.2⟩

/-- At each prescribed zero of s the special fibre of a regular
model of (2.3) has minimum p, a component of multiplicity q, and gcd one. -/
theorem marked_model_components (hreg : RegularScheme M)
    {F : Type u} [Field F] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {s : F} (hs : s ≠ 0) (h1 : s ≠ 1) (a : F →+* LaurentSeries k)
    {n : ℕ} (hn : 0 < n) (hc : n.Coprime (p*q)) (ho : (a s).order = n) :
    let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
    let b := Spec.map (CommRingCat.ofHom a)
    let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
    ∀ i : pullback π η ≅ pullback (branchFamily p q s) b,
      i.hom ≫ pullback.snd (branchFamily p q s) b = pullback.snd π η →
      IsLeast (componentDegrees Y) p ∧ q ∈ componentDegrees Y ∧
        ∀ a, (∀ n ∈ componentDegrees Y, a ∣ n) → a ∣ 1 := by
  intro η b Y i hi
  apply prime_components_regular π hreg hp hq hpq
  rw [localDegrees_over_iso _ _ i hi]
  exact (branchFamily_marked hp hq hpq hs h1 a hn hc ho).1

/-- At every remaining place of (2.3) over a complete disk, including
poles and units, the least component multiplicity is one. -/
theorem away_model_minimum (hreg : RegularScheme M)
    {F : Type u} [Field F] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {s : F} (hs : s ≠ 0) (h1 : s ≠ 1) (a : F →+* LaurentSeries k)
    (ho : (a s).order ≤ 0) :
    let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
    let b := Spec.map (CommRingCat.ofHom a)
    let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
    ∀ i : pullback π η ≅ pullback (branchFamily p q s) b,
      i.hom ≫ pullback.snd (branchFamily p q s) b = pullback.snd π η →
      IsLeast (componentDegrees Y) 1 :=
  model_minimum π hreg _ (branchFamily_away hp hq hpq hs h1 a ho).1

end
end OrbifoldMordell
