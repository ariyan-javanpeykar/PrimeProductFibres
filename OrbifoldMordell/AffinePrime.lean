import OrbifoldMordell.PolynomialDisk

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {Y : Scheme.{u}} (ψ : Y ⟶ Spec (.of (Polynomial k))) [IsProper ψ] [IsIntegral Y]

/-- Comparison at the origin of an affine chart. The field F and
parameter t can refer to either orientation of the projective line. -/
theorem affine_prime_fibre (hr : RegularScheme Y)
    {F : Type u} [Field F] [CharZero F] {V : Scheme.{u}} (ρ : V ⟶ Spec (.of F))
    {r p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hd : r+1 = p*q)
    (t : F) (ht : t ≠ 0)
    (h : CutOutBy ρ r (r+1) (diagonalPolynomial _ t) (diagonalPolynomial_homogeneous ..))
    (a : Polynomial k →+* F) (ha : Function.Injective a)
    (b : F →+* LaurentSeries k) (hb : (b t).order.natAbs = 1)
    (hc : b.comp a = (HahnSeries.ofPowerSeries ℤ k).comp Polynomial.coeToPowerSeries.ringHom) :
    let l := Spec.map (CommRingCat.ofHom a)
    let o := Spec.map (CommRingCat.ofHom (Polynomial.constantCoeff (R := k)))
    ∀ j : pullback ψ l ≅ V, j.hom ≫ ρ = pullback.snd ψ l →
      let A := componentDegrees (pullback ψ o)
      IsLeast A p ∧ q ∈ A ∧ ∀ z, (∀ n ∈ A, z ∣ n) → z ∣ 1 := by
  intro l o j hj
  have hdim : 2 ≤ r := by
    have := Nat.mul_le_mul hp.two_le hq.two_le
    omega
  haveI := diagonalHypersurface_integral hdim ht h
  haveI : Flat ψ := affine_model_flat ψ a ha ⟨j.inv.base (Classical.arbitrary V)⟩
  let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
  let v := Spec.map (CommRingCat.ofHom b)
  let c := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k))
  let π := pullback.snd ψ (origin_disk k)
  haveI : IsProper π := MorphismProperty.pullback_snd (P := @IsProper) ψ _ inferInstance
  haveI : Flat π := MorphismProperty.pullback_snd (P := @Flat) ψ _ inferInstance
  have hη : η ≫ origin_disk k = v ≫ l := by
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext hc.symm)
  obtain ⟨e,he⟩ := iterated_fibre_iso ψ _ _ _ _ hη
  obtain ⟨e',he'⟩ := pullback_over_iso _ _ v j hj
  let i := e ≪≫ e'
  have hi : i.hom ≫ pullback.snd ρ v = pullback.snd π η := by
    unfold i;rw [Iso.trans_hom,Category.assoc,he'];exact he
  letI : CharZero (LaurentSeries k) :=
    charZero_of_injective_algebraMap (algebraMap k (LaurentSeries k)).injective
  let σ := projectiveHypersurfaceMap (diagonalPolynomial (r+1) (b t))
    (diagonalPolynomial_homogeneous ..)
  obtain ⟨w,hw⟩ := diagonal_baseChangeIso (ρ := σ) b h (projectiveHypersurface_cutOutBy ..)
  haveI := diagonalHypersurface_integral (π := σ) hdim ((map_ne_zero b).mpr ht)
    (projectiveHypersurface_cutOutBy ..)
  haveI := integral_of_iso (i ≪≫ w).symm
  have hs : IsSmooth (pullback.snd π η) := by
    haveI := diagonalHypersurface_smoothDimension ρ r t ht h
    have hs' := IsSmoothOfRelativeDimension.isSmooth (r-1) ρ
    haveI := isSmooth_isStableUnderBaseChange.{u}
    rw [← hi,MorphismProperty.cancel_left_of_respectsIso @IsSmooth i.hom]
    exact MorphismProperty.pullback_snd (P := @IsSmooth) ρ v hs'
  have hreg := polynomial_disk_regular ψ hr hs
  haveI := integral_of_flat_regular π (HahnSeries.ofPowerSeries ℤ k)
    HahnSeries.ofPowerSeries_injective hreg inferInstance
  have h0 : c ≫ origin_disk k = o := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    change PowerSeries.constantCoeff k (z : PowerSeries k) = Polynomial.constantCoeff z
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe]
    rfl
  have H := componentDegrees_iso (pullbackLeftPullbackSndIso ψ (origin_disk k) c)
  have H2 := H.trans (congrArg (fun z => componentDegrees (pullback ψ z)) h0)
  dsimp only at H2 ⊢
  rw [← H2]
  apply prime_components_regular π hreg hp hq hpq
  rw [localDegrees_over_iso _ _ i hi]
  ext n
  have hn (hn : 0 < n) :
      n ∈ localDegrees (pullback.snd ρ v) ↔ p ∣ n ∨ q ∣ n := by
    simpa only [hb,Nat.mul_one,hd,gcd_prime_product hp hq] using
      projectivePullbackSpectrum ρ r t ht h b hn
  exact ⟨fun h => ⟨h.choose,(hn h.choose).mp h⟩,fun h => (hn h.1).mpr h.2⟩

end OrbifoldMordell
