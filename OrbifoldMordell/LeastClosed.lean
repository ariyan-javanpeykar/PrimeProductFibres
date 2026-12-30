import OrbifoldMordell.ClosedComparison
import OrbifoldMordell.BranchFamily

namespace OrbifoldMordell
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u

section Applications
variable {F k : Type u} [Field F] [Field k] [CharZero k] [IsAlgClosed k]

private theorem projective_over_properties {V : Scheme.{u}} (π : V ⟶ Spec (.of F))
    [IsSmooth π] (h : ProjectiveOver π) : IsSeparated π ∧ LocallyOfFiniteType π := by
  obtain ⟨r,i,hi,hπ⟩ := h
  letI : IsClosedImmersion i := hi
  constructor
  · rw [← hπ,projectiveSpaceMap]
    infer_instance
  · have hft : LocallyOfFinitePresentation π := inferInstance
    rw [HasRingHomProperty.eq_affineLocally @LocallyOfFinitePresentation] at hft
    rw [HasRingHomProperty.eq_affineLocally @LocallyOfFiniteType]
    exact affineLocally_le RingHom.FiniteType.of_finitePresentation π hft

/-- At the two distinguished places of equation (2.1), even for a
composite degree with many prime factors, the least closed-point degree
is the smallest prime factor of d. -/
theorem diagonalFamily_leastClosed (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (r : ℕ) (hr : 1 < r+1) (a : RatFunc k →+* LaurentSeries k)
    (ha : a ∈ ({ramifiedRationalMap k (by decide : 0 < 1),
      ramifiedInfinityMap k (by decide : 0 < 1)} : Set _)) :
    let ρ := pullback.snd (diagonalFamily k r) (Spec.map (CommRingCat.ofHom a))
    IsLeast (closedDegrees ρ) (r+1).minFac := by
  intro ρ
  haveI := diagonalFamily_smoothDimension k r
  haveI : IsSmooth (diagonalFamily k r) := IsSmoothOfRelativeDimension.isSmooth (r-1) _
  obtain ⟨hsep,hft⟩ := projective_over_properties _ (diagonalFamily_projective k r)
  haveI : IsSeparated ρ := MorphismProperty.pullback_snd (P := @IsSeparated) _ _ hsep
  haveI : LocallyOfFiniteType ρ := MorphismProperty.pullback_snd (P := @LocallyOfFiniteType) _ _ hft
  have ho : (a RatFunc.X).order.natAbs = 1 := by
    rcases ha with rfl | ha
    · simp [ramifiedRationalMap, RatFunc.coe_X, HahnSeries.order_single]
    · obtain rfl := Set.mem_singleton_iff.mp ha
      rw [ramifiedInfinityMap_X]
      have heq : (ramifiedParameter k 1)⁻¹ = HahnSeries.single (-1 : ℤ) (1 : k) := by
        apply inv_eq_of_mul_eq_one_right
        simp [ramifiedParameter, HahnSeries.single_mul_single, HahnSeries.single_zero_one]
      simp [heq, HahnSeries.order_single]
  have H (e : ℕ) (he : 0 < e) : e ∈ localDegrees ρ ↔ 1 < e.gcd (r+1) := by
    simpa only [ho,Nat.mul_one] using projectivePullbackSpectrum (diagonalFamily k r)
      r RatFunc.X RatFunc.X_ne_zero (projectiveHypersurface_cutOutBy ..) a he
  apply (least_closed_iff_local ρ _).mpr
  have hp := Nat.minFac_prime hr.ne'
  constructor
  · apply (H _ hp.pos).mpr
    rw [Nat.gcd_eq_left (Nat.minFac_dvd _)]
    exact hp.one_lt
  · intro e he
    have hg := (H e he.choose).mp he
    exact (Nat.minFac_le_of_dvd hg (Nat.gcd_dvd_right e (r+1))).trans
      (Nat.le_of_dvd he.choose (Nat.gcd_dvd_left _ _))

/-- The least *closed* degree on the completed generic fibre of (2.3)
at a marked point is p. In particular every residue degree is at least p. -/
theorem branchFamily_leastClosed {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {s : F} (hs : s ≠ 0) (h1 : s ≠ 1) (a : F →+* LaurentSeries k)
    {m : ℕ} (hm : 0 < m) (hc : m.Coprime (p*q)) (ho : (a s).order = m) :
    let ρ := pullback.snd (branchFamily p q s) (Spec.map (CommRingCat.ofHom a))
    IsLeast (closedDegrees ρ) p ∧
      ∀ e ∈ closedDegrees ρ, p ∣ e ∨ q ∣ e := by
  intro ρ
  letI : CharZero (LaurentSeries k) := charZero_of_injective_algebraMap (algebraMap k (LaurentSeries k)).injective
  letI : CharZero F := a.charZero
  haveI : IsSmooth (branchFamily p q s) := (branchFamily_generic F hp hq hs h1).2.1
  have hproj : ProjectiveOver (branchFamily p q s) := by
    obtain ⟨i,hi,hπ,_⟩ := projectiveHypersurface_cutOutBy
      (diagonalPolynomial (p*q-1+1) (branchParameter p q s)) (diagonalPolynomial_homogeneous ..)
    exact ⟨_,i,hi,hπ⟩
  obtain ⟨hsep,hft⟩ := projective_over_properties _ hproj
  haveI : IsSeparated ρ := MorphismProperty.pullback_snd (P := @IsSeparated) _ _ hsep
  haveI : LocallyOfFiniteType ρ := MorphismProperty.pullback_snd (P := @LocallyOfFiniteType) _ _ hft
  obtain ⟨H,hl,_⟩ := branchFamily_marked hp hq hpq hs h1 a hm hc ho
  refine ⟨(least_closed_iff_local ρ p).mpr hl, fun e he => ?_⟩
  have h := closedDegrees_subset_localDegrees ρ he
  rw [H] at h
  exact h.2

end Applications

end OrbifoldMordell
