import OrbifoldMordell.GeometricIntegrality
import OrbifoldMordell.ExactZeros
import OrbifoldMordell.BranchOrders

/-! Equation (2.3) as a projective scheme over the function field. This
module treats the generic fibre and its completions. No regular model
or comparison of special-fibre multiplicities is assumed. -/

namespace OrbifoldMordell

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u

variable {F k : Type u} [Field F] [Field k] {p q : ℕ}

/-- The projective scheme of equation (2.3) over the function field, with
h = s^(q-p) (s-1)^p. The variables are indexed by Fin (pq-1+1). -/
noncomputable abbrev branchFamily (p q : ℕ) (s : F) :=
  projectiveHypersurfaceMap (diagonalPolynomial (p*q-1+1) (branchParameter p q s))
    (diagonalPolynomial_homogeneous ..)

private theorem branch_ne (p q : ℕ) {s : F} (hs : s ≠ 0) (h1 : s ≠ 1) :
    branchParameter p q s ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ (sub_ne_zero.mpr h1))

/-- The full generic-fibre conjunction in B(i) for the actual equation (2.3),
before constructing a smooth proper model over the base curve. -/
theorem branchFamily_generic (K : Type u) [Field K] [Algebra K F] [CharZero F]
    (hp : p.Prime) (hq : q.Prime) {s : F} (hs : s ≠ 0) (h1 : s ≠ 1) :
    let π := branchFamily p q s
    GeometricallyIntegral π ∧ IsSmooth π ∧ DegreeHypersurface π (p*q-1) (p*q) ∧
      IsotrivialGeneric (K := K) π := by
  have hd : 2 ≤ p*q-1 := by
    have hfour := Nat.mul_le_mul hp.two_le hq.two_le
    omega
  have H := diagonalHypersurface_generic K (π := branchFamily p q s) hd
    (branch_ne p q hs h1) (projectiveHypersurface_cutOutBy ..)
  obtain ⟨hg,hm,hdeg,hi⟩ := H
  have e : p*q-1+1 = p*q := Nat.sub_add_cancel (Nat.mul_pos hp.pos hq.pos)
  exact ⟨hg,hm,(congrArg (DegreeHypersurface (branchFamily p q s) (p*q-1)) e).mp hdeg,hi⟩

/-- Under the two local and linear-system inputs on C, the zero divisor
and all of the generic properties hold simultaneously for the same s. -/
theorem exists_branchFamily_of_eventual_bounds {K : Type u} [Field K] [NumberField K]
    {C : Scheme.{u}} [IsIntegral C] (π : C ⟶ Spec (.of K)) (D : Boundary C) {g : ℕ}
    (hg : g ≤ 1) (hlog : positiveLogDegree π D g) (hp : p.Prime) (hq : q.Prime)
    (hw : HasUniformizers D)
    (h : ∃ N : ℕ, ∀ n ≥ N, ∀ i : D.support,
      ∃ f ∈ boundedPoles π D (n+1), f ∉ poleBound π i.val.val n) :
    letI := functionScalars π
    ∀ B : ℕ, ∃ m ≥ B, 0 < m ∧ m.Coprime (p*q) ∧
      ∃ s : C.functionField, ExactZeros D m s ∧ s ∉ (algebraMap K C.functionField).range ∧
        let ρ := branchFamily p q s
        GeometricallyIntegral ρ ∧ IsSmooth ρ ∧ DegreeHypersurface ρ (p*q-1) (p*q) ∧
          IsotrivialGeneric (K := K) ρ := by
  letI := functionScalars π
  letI : CharZero C.functionField :=
    charZero_of_injective_algebraMap (algebraMap K C.functionField).injective
  intro B
  obtain ⟨m,hm,hm',hc,s,hs,hn⟩ := exists_parameter_of_eventual_bounds π D hg hlog
    (Nat.mul_pos hp.pos hq.pos) hw h B
  have h1 : s ≠ 1 := fun e => hn ⟨1,(map_one _).trans e.symm⟩
  exact ⟨m,hm,hm',hc,s,hs,hn,branchFamily_generic K hp hq hs.1 h1⟩

variable [CharZero k] [IsAlgClosed k]

omit [CharZero k] [IsAlgClosed k] in
private theorem branch_localPoints (hp : p.Prime) (hq : q.Prime)
    {s : F} (hs : s ≠ 0) (h1 : s ≠ 1) (a : F →+* LaurentSeries k) {e : ℕ} (he : 0 < e) :
    e ∈ localDegrees (pullback.snd (branchFamily p q s) (Spec.map (CommRingCat.ofHom a))) ↔
      (diagonalLocus (p*q) (ramify k he (branchParameter p q (a s)))).Nonempty := by
  rw [baseChange_localDegrees _ _ he,
    diagonalHypersurfacePoint_iff _ _ (p*q-1) _ (branch_ne p q hs h1)
      (projectiveHypersurface_cutOutBy ..)]
  have hlen : p*q-1+1 = p*q := Nat.sub_add_cancel (Nat.mul_pos hp.pos hq.pos)
  simp only [RingHom.comp_apply, branchParameter, map_mul, map_pow, map_sub, map_one]
  rw [hlen]

private theorem branch_separated (p q : ℕ) (s : F) : IsSeparated (branchFamily p q s) := by
  unfold branchFamily projectiveHypersurfaceMap projectiveSpaceMap
  haveI := zeroScheme_isClosedImmersion (projectiveEquationIdeal
    (diagonalPolynomial (p*q-1+1) (branchParameter p q s)) (diagonalPolynomial_homogeneous ..))
  infer_instance

/-- The completed generic fibre at a marked parameter has the prescribed
local spectrum, two prime closed-point degrees and index one. -/
theorem branchFamily_marked (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {s : F} (hs : s ≠ 0) (h1 : s ≠ 1) (a : F →+* LaurentSeries k)
    {m : ℕ} (hm : 0 < m) (hc : m.Coprime (p*q)) (ho : (a s).order = m) :
    let ρ := pullback.snd (branchFamily p q s) (Spec.map (CommRingCat.ofHom a))
    localDegrees ρ = {e : ℕ | 0 < e ∧ (p ∣ e ∨ q ∣ e)} ∧
      IsLeast (localDegrees ρ) p ∧ p ∈ closedDegrees ρ ∧ q ∈ closedDegrees ρ ∧
        ∀ n : ℕ, (∀ j ∈ closedDegrees ρ, n ∣ j) → n ∣ 1 := by
  let π := branchFamily p q s
  let ρ := pullback.snd π (Spec.map (CommRingCat.ofHom a))
  haveI : IsSeparated π := branch_separated p q s
  haveI : IsSeparated ρ := MorphismProperty.pullback_snd (P := @IsSeparated) π _ inferInstance
  have hs' := (map_ne_zero a).mpr hs
  have h1' : a s ≠ 1 := fun h => h1 (a.injective (h.trans (map_one a).symm))
  have H (e : ℕ) (he : 0 < e) : e ∈ localDegrees ρ ↔ p ∣ e ∨ q ∣ e :=
    (branch_localPoints hp hq hs h1 a he).trans (branchSpectrumAtZero hp hq hpq hm hc he hs' h1' ho)
  have heq : localDegrees ρ = {e : ℕ | 0 < e ∧ (p ∣ e ∨ q ∣ e)} := by
    ext e
    constructor
    · rintro ⟨he,h⟩
      exact ⟨he,(H e he).mp ⟨he,h⟩⟩
    · exact fun h => (H e h.1).mpr h.2
  have hone : 1 ∉ localDegrees ρ := fun w =>
    ((H 1 (by decide)).mp w).elim (fun v => hp.ne_one (Nat.dvd_one.mp v))
      (fun v => hq.ne_one (Nat.dvd_one.mp v))
  have h₁ := (H p hp.pos).mpr (Or.inl dvd_rfl)
  have h₂ := (H q hq.pos).mpr (Or.inr dvd_rfl)
  refine ⟨heq,?_,prime_closedDegree_of_localDegree ρ hp h₁ hone,
    prime_closedDegree_of_localDegree ρ hq h₂ hone,
    index_one_of_coprime_localDegrees ρ h₁ h₂ ((Nat.coprime_primes hp hq).mpr hpq.ne)⟩
  exact heq.symm ▸ least_prime_degree hp.pos hpq.le

/-- At every other nonconstant germ the completed generic fibre already
has a rational point and hence a degree-one closed point. -/
theorem branchFamily_away (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {s : F} (hs : s ≠ 0) (h1 : s ≠ 1) (a : F →+* LaurentSeries k) (ho : (a s).order ≤ 0) :
    let ρ := pullback.snd (branchFamily p q s) (Spec.map (CommRingCat.ofHom a))
    IsLeast (localDegrees ρ) 1 ∧ 1 ∈ closedDegrees ρ := by
  let π := branchFamily p q s
  let ρ := pullback.snd π (Spec.map (CommRingCat.ofHom a))
  haveI : IsSeparated π := branch_separated p q s
  haveI : IsSeparated ρ := MorphismProperty.pullback_snd (P := @IsSeparated) π _ inferInstance
  have h1' : a s ≠ 1 := fun h => h1 (a.injective (h.trans (map_one a).symm))
  have h : 1 ∈ localDegrees ρ := by
    apply (branch_localPoints hp hq hs h1 a (by decide : 0 < 1)).mpr
    rw [ramify_one, RingHom.id_apply]
    exact branchPointAway hp hq hpq ((map_ne_zero a).mpr hs) h1' ho
  obtain ⟨j,hj,_,hd⟩ := closedDegree_dvd_localDegree ρ h
  obtain rfl := Nat.dvd_one.mp hd
  refine ⟨⟨h,?_⟩,hj⟩
  rintro e ⟨he,_⟩
  exact he

/-- The categorical base change of a diagonal hypersurface is the diagonal
hypersurface with the mapped parameter. The isomorphism is over Spec E. -/
theorem diagonal_baseChangeIso {E : Type u} [Field E] {V Z : Scheme.{u}}
    {π : V ⟶ Spec (.of F)} {ρ : Z ⟶ Spec (.of E)} {r : ℕ} {t : F} (a : F →+* E)
    (hπ : CutOutBy π r (r+1) (diagonalPolynomial _ t) (diagonalPolynomial_homogeneous ..))
    (hρ : CutOutBy ρ r (r+1) (diagonalPolynomial _ (a t)) (diagonalPolynomial_homogeneous ..)) :
    let l := Spec.map (CommRingCat.ofHom a)
    ∃ i : pullback π l ≅ Z, i.hom ≫ ρ = pullback.snd π l := by
  obtain ⟨D⟩ := ChartTest.presentation_of_cutOutBy hπ
  obtain ⟨D'⟩ := ChartTest.presentation_of_cutOutBy hρ
  let b := Spec.map (CommRingCat.ofHom (RingHom.id E))
  have hb : b = 𝟙 _ := Spec.map_id _
  haveI : IsIso b := by rw [hb]; infer_instance
  obtain ⟨e,he⟩ := (ChartTest.baseChangeAtlas D a).scaleIso
    (ChartTest.baseChangeAtlas D' (RingHom.id E)) (s := 1) (by simp) one_ne_zero
  have H : pullback.fst ρ b ≫ ρ = pullback.snd ρ b := by
    rw [pullback.condition]
    exact (congrArg (pullback.snd ρ b ≫ ·) hb).trans (Category.comp_id _)
  refine ⟨e ≪≫ asIso (pullback.fst ρ b),?_⟩
  rw [Iso.trans_hom, asIso_hom, Category.assoc, H]
  exact he

/-- Under t ↦ φ(s), the original family (2.1) pulls back to (2.3).
Here a is the embedding of the function fields of the given base change. -/
theorem branchFamily_baseChangeIso {K : Type u} [Field K] (p q : ℕ) (s : F)
    (a : RatFunc K →+* F) (ha : a RatFunc.X = branchParameter p q s) :
    let l := Spec.map (CommRingCat.ofHom a)
    let W := zeroScheme (projectiveEquationIdeal
      (diagonalPolynomial (p*q-1+1) (branchParameter p q s)) (diagonalPolynomial_homogeneous ..))
    ∃ i : pullback (diagonalFamily K (p*q-1)) l ≅ W,
      i.hom ≫ branchFamily p q s = pullback.snd (diagonalFamily K (p*q-1)) l := by
  refine diagonal_baseChangeIso (π := diagonalFamily K (p*q-1)) (ρ := branchFamily p q s)
    (r := p*q-1) (t := RatFunc.X) a (projectiveHypersurface_cutOutBy ..) ?_
  rw [ha]
  exact projectiveHypersurface_cutOutBy ..

end OrbifoldMordell
