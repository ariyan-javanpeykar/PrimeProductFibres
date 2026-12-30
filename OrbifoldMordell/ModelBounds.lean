import OrbifoldMordell.Realization
import OrbifoldMordell.LeastClosed

namespace OrbifoldMordell

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u

section Models
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {M : Scheme.{u}} (π : M ⟶ Spec (.of (PowerSeries k)))
    [IsProper π] [Flat π] [AlgebraicGeometry.IsIntegral M]

/-- Every length on the special fibre belongs to the local spectrum
of any identified generic fibre. -/
theorem componentDegrees_subset_local (hreg : RegularScheme M)
    {V : Scheme.{u}} (ρ : V ⟶ Spec (.of (LaurentSeries k))) :
    let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
    let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
    ∀ i : pullback π η ≅ V, i.hom ≫ ρ = pullback.snd π η →
      componentDegrees Y ⊆ localDegrees ρ := by
  intro η Y i hi e he
  haveI : IsProper (pullback.snd π η) :=
    MorphismProperty.pullback_snd (P := @IsProper) π η inferInstance
  obtain ⟨hp,P,hP⟩ := closedDegrees_subset_localDegrees (pullback.snd π η)
    (componentRealization π hreg he)
  exact ⟨hp,P ≫ i.hom,by rw [Category.assoc,hi,hP]⟩

/-- Remark 2.3 over the completed base. All component multiplicities
are divisible by p or q, so every multiplicity is at least p. See
ModelIndices for attainment and the gcd calculation. -/
theorem diagonal_model_component_bound (hreg : RegularScheme M) (r : ℕ)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hd : r+1 = p*q)
    (a : RatFunc k →+* LaurentSeries k)
    (ha : a ∈ ({ramifiedRationalMap k (by decide : 0 < 1),
      ramifiedInfinityMap k (by decide : 0 < 1)} : Set _)) :
    let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
    let b := Spec.map (CommRingCat.ofHom a)
    let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
    ∀ i : pullback π η ≅ pullback (diagonalFamily k r) b,
      i.hom ≫ pullback.snd (diagonalFamily k r) b = pullback.snd π η →
      ∀ e ∈ componentDegrees Y, p ≤ e ∧ (p ∣ e ∨ q ∣ e) := by
  intro η b Y i hi e he
  have h := componentDegrees_subset_local π hreg _ i hi he
  have ho : (a RatFunc.X).order.natAbs = 1 := by
    rcases ha with rfl | ha
    · simp [ramifiedRationalMap, RatFunc.coe_X, HahnSeries.order_single]
    · obtain rfl := Set.mem_singleton_iff.mp ha
      rw [ramifiedInfinityMap_X]
      have heq : (ramifiedParameter k 1)⁻¹ = HahnSeries.single (-1 : ℤ) (1 : k) := by
        apply inv_eq_of_mul_eq_one_right
        simp [ramifiedParameter, HahnSeries.single_mul_single, HahnSeries.single_zero_one]
      simp [heq, HahnSeries.order_single]
  have H := (projectivePullbackSpectrum (diagonalFamily k r) r RatFunc.X RatFunc.X_ne_zero
    (projectiveHypersurface_cutOutBy ..) a h.choose).mp h
  rw [ho,Nat.mul_one,hd,gcd_prime_product hp hq] at H
  exact ⟨(least_prime_degree hp.pos hpq.le).2 ⟨h.choose,H⟩,H⟩

/-- The marked-place lower bound for an integral regular proper flat
model of the completion of (2.3). The generic fibre is identified over
k((u)), with the zero order required in the paper. -/
theorem marked_model_component_bound (hreg : RegularScheme M)
    {F : Type u} [Field F] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {s : F} (hs : s ≠ 0) (h1 : s ≠ 1) (a : F →+* LaurentSeries k)
    {n : ℕ} (hn : 0 < n) (hc : n.Coprime (p*q)) (ho : (a s).order = n) :
    let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
    let b := Spec.map (CommRingCat.ofHom a)
    let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
    ∀ i : pullback π η ≅ pullback (branchFamily p q s) b,
      i.hom ≫ pullback.snd (branchFamily p q s) b = pullback.snd π η →
      ∀ e ∈ componentDegrees Y, p ≤ e ∧ (p ∣ e ∨ q ∣ e) := by
  intro η b Y i hi e he
  have h := componentDegrees_subset_local π hreg _ i hi he
  obtain ⟨H,hl,_⟩ := branchFamily_marked hp hq hpq hs h1 a hn hc ho
  refine ⟨hl.2 h,?_⟩
  rw [H] at h
  exact h.2

end Models
end OrbifoldMordell
