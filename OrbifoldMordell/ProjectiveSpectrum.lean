import OrbifoldMordell.HypersurfaceCharts
import OrbifoldMordell.ReciprocalParameter
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

namespace OrbifoldMordell
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u

/-- Proposition 2.2(ii) for the actual structure map of (2.1) over k(t).
The two morphisms use t = uᵉ and t = u⁻ᵉ on the same hypersurface. -/
theorem projectiveLocalSpectrum {k : Type u} [Field k] [IsAlgClosed k]
    {V : Scheme.{u}} (π : V ⟶ Spec (.of (RatFunc k))) (r : ℕ)
    (h : CutOutBy π r (r+1) (diagonalPolynomial _ RatFunc.X) (diagonalPolynomial_homogeneous _ _))
    {e : ℕ} (he : 0 < e) :
    ((∃ P, P ≫ π = Spec.map (CommRingCat.ofHom (ramifiedRationalMap k he))) ↔ 1 < e.gcd (r+1)) ∧
    ((∃ P, P ≫ π = Spec.map (CommRingCat.ofHom (ramifiedInfinityMap k he))) ↔ 1 < e.gcd (r+1)) := by
  have hx : ramifiedRationalMap k he RatFunc.X = ramifiedParameter k e := by
    simp [ramifiedRationalMap, RatFunc.coe_X, ramify_single, ramifiedParameter]
  rw [diagonalHypersurfacePoint_iff _ _ _ _ RatFunc.X_ne_zero h,
    diagonalHypersurfacePoint_iff _ _ _ _ RatFunc.X_ne_zero h, hx, ramifiedInfinityMap_X]
  exact ⟨localSpectrum (Nat.succ_pos r), localSpectrumInfinity (Nat.succ_pos r)⟩

/-- Testing cyclic local degrees after a scheme-theoretic base change can
equivalently be done by composing the two field maps. -/
theorem baseChange_localDegrees {F k : Type u} [Field F] [Field k] {V : Scheme.{u}}
    (π : V ⟶ Spec (.of F)) (a : F →+* LaurentSeries k) {e : ℕ} (he : 0 < e) :
    e ∈ localDegrees (pullback.snd π (Spec.map (CommRingCat.ofHom a))) ↔
      ∃ P, P ≫ π = Spec.map (CommRingCat.ofHom ((ramify k he).comp a)) := by
  let b := Spec.map (CommRingCat.ofHom a)
  let c := Spec.map (CommRingCat.ofHom (ramify k he))
  change _ ↔ ∃ P, P ≫ π = Spec.map (CommRingCat.ofHom a ≫ CommRingCat.ofHom (ramify k he))
  rw [Spec.map_comp]
  constructor
  · rintro ⟨_,Q,hQ⟩
    refine ⟨Q ≫ pullback.fst π b,?_⟩
    rw [Category.assoc, pullback.condition, ← Category.assoc, hQ]
  · rintro ⟨P,hP⟩
    exact ⟨he, pullback.lift P c hP, pullback.lift_snd _ _ _⟩

/-- The order-of-parameter calculation in B for the genuine base-changed
projective scheme, with no choice of regular model. -/
theorem projectivePullbackSpectrum {F k : Type u} [Field F] [Field k] [CharZero k] [IsAlgClosed k]
    {V : Scheme.{u}} (π : V ⟶ Spec (.of F)) (r : ℕ) (t : F) (ht : t ≠ 0)
    (h : CutOutBy π r (r+1) (diagonalPolynomial _ t) (diagonalPolynomial_homogeneous _ _))
    (a : F →+* LaurentSeries k) {e : ℕ} (he : 0 < e) :
    e ∈ localDegrees (pullback.snd π (Spec.map (CommRingCat.ofHom a))) ↔
      1 < (e * (a t).order.natAbs).gcd (r+1) := by
  rw [baseChange_localDegrees _ _ he, diagonalHypersurfacePoint_iff _ _ _ _ ht h]
  exact pullbackSpectrum (Nat.succ_pos r) he (a t) ((map_ne_zero a).mpr ht)

/-- At a place where the order of the parameter has absolute value one,
the completed projective hypersurface of degree pq has closed points of
degrees p and q and has index one. -/
theorem projectivePrimeClosedPoints {F k : Type u} [Field F] [Field k] [CharZero k] [IsAlgClosed k]
    {V : Scheme.{u}} (π : V ⟶ Spec (.of F)) (r : ℕ) (t : F) (ht : t ≠ 0)
    (h : CutOutBy π r (r+1) (diagonalPolynomial _ t) (diagonalPolynomial_homogeneous _ _))
    (a : F →+* LaurentSeries k) (ha : (a t).order.natAbs = 1)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hd : r+1 = p*q) :
    let ρ := pullback.snd π (Spec.map (CommRingCat.ofHom a))
    p ∈ closedDegrees ρ ∧ q ∈ closedDegrees ρ ∧
      (∀ n : ℕ, (∀ m ∈ closedDegrees ρ, n ∣ m) → n ∣ 1) := by
  let ρ := pullback.snd π (Spec.map (CommRingCat.ofHom a))
  haveI : IsSeparated π := by
    obtain ⟨i,hi,hπ,_⟩ := h
    letI : IsClosedImmersion i := hi
    rw [← hπ, projectiveSpaceMap]
    infer_instance
  haveI : IsSeparated ρ := MorphismProperty.pullback_snd (P := @IsSeparated) π _ inferInstance
  have H (e : ℕ) (he : 0 < e) : e ∈ localDegrees ρ ↔ p ∣ e ∨ q ∣ e := by
    simpa only [ha, Nat.mul_one, hd, gcd_prime_product hp hq] using
      projectivePullbackSpectrum π r t ht h a he
  have h1 : 1 ∉ localDegrees ρ := fun w =>
    ((H 1 (by decide)).mp w).elim (fun v => hp.ne_one (Nat.dvd_one.mp v))
      (fun v => hq.ne_one (Nat.dvd_one.mp v))
  have h₁ := (H p hp.pos).mpr (Or.inl dvd_rfl)
  have h₂ := (H q hq.pos).mpr (Or.inr dvd_rfl)
  exact ⟨prime_closedDegree_of_localDegree ρ hp h₁ h1, prime_closedDegree_of_localDegree ρ hq h₂ h1,
    index_one_of_coprime_localDegrees ρ h₁ h₂ ((Nat.coprime_primes hp hq).mpr hpq.ne)⟩


/-- The generic fibres completed at each of the two places in Remark 2.3
have closed points of degrees p and q and index one. -/
theorem projectivePrimeClosedPoints_bothPlaces {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {V : Scheme.{u}} (π : V ⟶ Spec (.of (RatFunc k))) (r : ℕ)
    (h : CutOutBy π r (r+1) (diagonalPolynomial _ RatFunc.X) (diagonalPolynomial_homogeneous _ _))
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hd : r+1 = p*q)
    (a : RatFunc k →+* LaurentSeries k)
    (ha : a ∈ ({ramifiedRationalMap k (by decide : 0 < 1), ramifiedInfinityMap k (by decide : 0 < 1)} : Set _)) :
    let ρ := pullback.snd π (Spec.map (CommRingCat.ofHom a))
    p ∈ closedDegrees ρ ∧ q ∈ closedDegrees ρ ∧
      (∀ n : ℕ, (∀ m ∈ closedDegrees ρ, n ∣ m) → n ∣ 1) := by
  apply projectivePrimeClosedPoints π r RatFunc.X RatFunc.X_ne_zero h a _ hp hq hpq hd
  rcases ha with rfl | ha
  · simp [ramifiedRationalMap, RatFunc.coe_X, HahnSeries.order_single]
  · obtain rfl := Set.mem_singleton_iff.mp ha
    rw [ramifiedInfinityMap_X]
    have heq : (ramifiedParameter k 1)⁻¹ = HahnSeries.single (-1 : ℤ) (1 : k) := by
      apply inv_eq_of_mul_eq_one_right
      simp [ramifiedParameter, HahnSeries.single_mul_single, HahnSeries.single_zero_one]
    simp [heq, HahnSeries.order_single]

end OrbifoldMordell
