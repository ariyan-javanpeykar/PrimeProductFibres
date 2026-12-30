import OrbifoldMordell.ChartSmoothness
import OrbifoldMordell.ResidueDegrees

namespace OrbifoldMordell
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped AlgebraicGeometry
universe u

/-- Structure morphism of the affine scheme defined by the normalized
chart equation, over the original coefficient field. -/
noncomputable abbrev affineChartMap {F : Type u} [Field F] {ι : Type} [Fintype ι]
    (d : ℕ) (c : ι → F) :=
  let A := MvPolynomial ι F ⧸ Ideal.span {chartPolynomial d c}
  Spec.map (CommRingCat.ofHom (algebraMap F A))

/-- The j-th standard affine equation in the coordinates xᵢ/xⱼ. -/
noncomputable abbrev diagonalChartMap {F : Type u} [Field F] (d : ℕ) (t : F) (j : Fin d) :=
  affineChartMap d (fun i : {i : Fin d // i ≠ j} => t^i.val.val / t^j.val)

private theorem affineChartPoint_iff {F L : Type u} [Field F] [Field L] (a : F →+* L)
    {ι : Type} [Fintype ι] (d : ℕ) (c : ι → F) :
    (∃ P, P ≫ affineChartMap d c = Spec.map (CommRingCat.ofHom a)) ↔
      ∃ y : ι → L, 1 + ∑ i, a (c i) * (y i)^d = 0 := by
  letI : Algebra F L := a.toAlgebra
  let f := chartPolynomial d c
  let J := Ideal.span {f}
  let A := MvPolynomial ι F ⧸ J
  constructor
  · rintro ⟨P, hP⟩
    let h := Spec.preimage P
    have comm : CommRingCat.ofHom (algebraMap F A) ≫ h = CommRingCat.ofHom a := by
      apply Spec.map_injective
      simpa [Spec.map_comp, h] using hP
    let g : A →ₐ[F] L := ⟨h.hom, fun z => congrArg (fun φ : CommRingCat.of F ⟶ CommRingCat.of L => φ.hom z) comm⟩
    let ψ := g.comp (Ideal.Quotient.mkₐ F J)
    refine ⟨fun i => ψ (X i), ?_⟩
    have hf : ψ f = 0 := by
      change g (Ideal.Quotient.mk J f) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
    have hc (z : F) : ψ (C z) = a z := ψ.commutes z
    simpa only [f, chartPolynomial, map_add, map_one, map_sum, map_mul, map_pow, hc] using hf
  · rintro ⟨y, hy⟩
    have hval : aeval y f = 0 := by
      simpa only [f, chartPolynomial, map_add, map_one, map_sum, map_mul, aeval_C, map_pow, aeval_X] using hy
    have hk : J ≤ RingHom.ker (aeval y : MvPolynomial ι F →ₐ[F] L).toRingHom :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hval)
    let g := Ideal.Quotient.liftₐ J (aeval y) (fun _ hz => hk hz)
    refine ⟨Spec.map (CommRingCat.ofHom g.toRingHom), ?_⟩
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    congr 1
    ext z
    exact g.commutes z

/-- Field-valued scheme points of a specified affine chart are precisely
solutions of the homogeneous equation with that coordinate set equal to 1. -/
theorem diagonalChartPoint_iff {F L : Type u} [Field F] [Field L] (a : F →+* L)
    (d : ℕ) (t : F) (ht : t ≠ 0) (j : Fin d) :
    (∃ P, P ≫ diagonalChartMap d t j =
      Spec.map (CommRingCat.ofHom a)) ↔
      ∃ x : Fin d → L, x j = 1 ∧ diagonal d (a t) x = 0 := by
  classical
  rw [affineChartPoint_iff]
  have ht' := (map_ne_zero a).mpr ht
  have eqn (x : Fin d → L) (hx : x j = 1) :
      diagonal d (a t) x = (a t)^j.val * (1 + ∑ i : {i : Fin d // i ≠ j},
        a (t^i.val.val / t^j.val) * (x i.val)^d) := by
    simpa [hx, chartPolynomial] using diagonalChart_equation (a t) ht' j x (hx ▸ one_ne_zero)
  constructor
  · rintro ⟨y, hy⟩
    let x (i : Fin d) := if h : i = j then (1 : L) else y ⟨i,h⟩
    have hj : x j = 1 := by simp [x]
    refine ⟨x, hj, ?_⟩
    rw [eqn x hj]
    have hxy (i : {i : Fin d // i ≠ j}) : x i.val = y i := by simp [x, i.property]
    simp only [hxy, hy, mul_zero]
  · rintro ⟨x, hx, he⟩
    refine ⟨fun i => x i.val, ?_⟩
    rw [eqn x hx] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ ht')

/-- Over k((t)), the standard affine open x₀ ≠ 0 of the diagonal
hypersurface already has the entire extension-degree spectrum. -/
theorem affineLocalSpectrum {k : Type u} [Field k] [IsAlgClosed k] {d e : ℕ}
    (hd : 0 < d) (he : 0 < e) :
    e ∈ localDegrees (diagonalChartMap d (ramifiedParameter k 1) ⟨0,hd⟩) ↔
      1 < e.gcd d := by
  let j : Fin d := ⟨0,hd⟩
  let t := ramifiedParameter k 1
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hs : ramify k he t = ramifiedParameter k e := by
    simpa [t, ramifiedParameter] using ramify_single (k := k) he 1 (1 : k)
  constructor
  · rintro ⟨_, P, hP⟩
    obtain ⟨x, hx, h⟩ := (diagonalChartPoint_iff (ramify k he) d t ht j).mp ⟨P,hP⟩
    rw [hs] at h
    apply (localSpectrum (k := k) (e := e) hd).mp
    refine (locus_nonempty_iff _ _).mpr ⟨x, ?_, h⟩
    intro hz
    exact one_ne_zero (hx.symm.trans (congrFun hz j))
  · intro hg
    obtain ⟨x, hx, h⟩ := normalizedLocalPoint (k := k) hd hg
    refine ⟨he, (diagonalChartPoint_iff (ramify k he) d t ht j).mpr ⟨x, hx j rfl, ?_⟩⟩
    rwa [hs]

/-- The first affine chart of Vₚq over k((t)) has actual closed points
of degrees p and q. Consequently the gcd of its closed-point degrees is one. -/
theorem primeChart_closedPoints {k : Type u} [Field k] [IsAlgClosed k]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    let hd := Nat.mul_pos hp.pos hq.pos
    let π := diagonalChartMap (p*q) (ramifiedParameter k 1) ⟨0,hd⟩
    p ∈ closedDegrees π ∧ q ∈ closedDegrees π ∧
      (∀ a : ℕ, (∀ n ∈ closedDegrees π, a ∣ n) → a ∣ 1) := by
  let hd := Nat.mul_pos hp.pos hq.pos
  let π := diagonalChartMap (p*q) (ramifiedParameter k 1) ⟨0,hd⟩
  have H (e : ℕ) (he : 0 < e) : e ∈ localDegrees π ↔ p ∣ e ∨ q ∣ e :=
    (affineLocalSpectrum hd he).trans (gcd_prime_product hp hq)
  have h1 : 1 ∉ localDegrees π := fun h =>
    ((H 1 (by decide)).mp h).elim (fun w => hp.ne_one (Nat.dvd_one.mp w))
      (fun w => hq.ne_one (Nat.dvd_one.mp w))
  have pdeg := (H p hp.pos).mpr (Or.inl dvd_rfl)
  have qdeg := (H q hq.pos).mpr (Or.inr dvd_rfl)
  exact ⟨prime_closedDegree_of_localDegree π hp pdeg h1,
    prime_closedDegree_of_localDegree π hq qdeg h1,
    index_one_of_coprime_localDegrees π pdeg qdeg ((Nat.coprime_primes hp hq).mpr hpq.ne)⟩

/-- A point in any standard affine chart, over the indicated field embedding. -/
def HasDiagonalChartPoint {F L : Type u} [Field F] [Field L] (a : F →+* L) (d : ℕ) (t : F) :
    Prop := ∃ (j : Fin d) (P : Spec (.of L) ⟶ _),
      P ≫ diagonalChartMap d t j = Spec.map (CommRingCat.ofHom a)

theorem hasChartPoint_iff {F L : Type u} [Field F] [Field L] (a : F →+* L)
    (d : ℕ) (t : F) (ht : t ≠ 0) :
    HasDiagonalChartPoint a d t ↔ (diagonalLocus d (a t)).Nonempty := by
  rw [locus_nonempty_iff]
  constructor
  · rintro ⟨j, P, hP⟩
    obtain ⟨x, hj, he⟩ := (diagonalChartPoint_iff a d t ht j).mp ⟨P,hP⟩
    exact ⟨x, fun hz => one_ne_zero (hj.symm.trans (congrFun hz j)), he⟩
  · rintro ⟨x, hx, he⟩
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    refine ⟨j, (diagonalChartPoint_iff a d t ht j).mpr ⟨(x j)⁻¹ • x, ?_, ?_⟩⟩
    · simp [Pi.smul_apply, hj]
    · rw [diagonal_smul, he, mul_zero]

/-- The embedding k(t) → k((u)) for t = uᵉ. At infinity use the same
embedding on the rational coordinate v = 1/t. -/
noncomputable def ramifiedRationalMap (k : Type u) [Field k] {e : ℕ} (he : 0 < e) :
    RatFunc k →+* LaurentSeries k := (ramify k he).comp (RatFunc.coeAlgHom k).toRingHom

/-- Proposition 2.2(ii) using morphisms from Spec of the local field
to the explicit affine hypersurface charts defined over the rational function field. -/
theorem rationalChartSpectrum {k : Type u} [Field k] [IsAlgClosed k] {d e : ℕ}
    (hd : 0 < d) (he : 0 < e) :
    (HasDiagonalChartPoint (ramifiedRationalMap k he) d RatFunc.X ↔ 1 < e.gcd d) ∧
    (HasDiagonalChartPoint (ramifiedRationalMap k he) d RatFunc.X⁻¹ ↔ 1 < e.gcd d) := by
  have hx : ramifiedRationalMap k he RatFunc.X = ramifiedParameter k e := by
    simp [ramifiedRationalMap, RatFunc.coe_X, ramify_single, ramifiedParameter]
  rw [hasChartPoint_iff _ _ _ RatFunc.X_ne_zero, hasChartPoint_iff _ _ _ (inv_ne_zero RatFunc.X_ne_zero),
    map_inv₀, hx]
  exact ⟨localSpectrum hd, localSpectrumInfinity hd⟩

end OrbifoldMordell
