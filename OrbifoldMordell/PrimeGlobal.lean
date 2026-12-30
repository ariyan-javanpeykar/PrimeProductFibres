import OrbifoldMordell.LineOpen

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open private OrbifoldMordell.regular_of_equiv from OrbifoldMordell.DiskRegular

theorem regular_open {X Y : Scheme.{u}} (g : Y ⟶ X) [IsOpenImmersion g]
    (hr : RegularScheme X) : RegularScheme Y := by
  intro y
  let e := (asIso (g.stalkMap y)).commRingCatIsoToRingEquiv
  haveI := (hr (g.base y)).1
  haveI := isNoetherianRing_of_surjective _ _ e.toRingHom e.surjective
  exact ⟨inferInstance, OrbifoldMordell.regular_of_equiv e (hr (g.base y)).2⟩

private theorem restrict_pullback {X C U T : Scheme.{u}} (f : X ⟶ C)
    (u : U ⟶ C) (v : T ⟶ U) (t : T ⟶ C) (h : v ≫ u = t) :
    ∃ j : pullback (pullback.snd f u) v ≅ pullback f t,
      j.hom ≫ pullback.snd f t = pullback.snd (pullback.snd f u) v := by
  subst t
  exact ⟨_,pullbackLeftPullbackSndIso_hom_snd f u v⟩

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

/-- Passing to the affine chart preserves the fibre over the specified
point and identifies the generic equation over the given field. -/
theorem global_prime_fibre_chart {M : Scheme.{u}} (f : M ⟶ projectiveSpace k 1)
    (hr : RegularScheme M) [IsIntegral M] (hproj : ProjectiveOver (f ≫ projectiveSpaceMap k 1))
    {F : Type u} [Field F] [CharZero F] (η : Spec (.of F) ⟶ projectiveSpace k 1)
    {r p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hd : r+1 = p*q)
    (t : F) (ht : t ≠ 0)
    (h : CutOutBy (pullback.snd f η) r (r+1) (diagonalPolynomial _ t) (diagonalPolynomial_homogeneous ..))
    (a : Polynomial k →+* F) (ha : Function.Injective a)
    (b : F →+* LaurentSeries k) (hb : (b t).order.natAbs = 1)
    (hc : b.comp a = (HahnSeries.ofPowerSeries ℤ k).comp Polynomial.coeToPowerSeries.ringHom)
    (P : Spec (.of k) ⟶ projectiveSpace k 1) (hP : P ≫ projectiveSpaceMap k 1 = 𝟙 _)
    (u : Spec (.of (Polynomial k)) ⟶ projectiveSpace k 1) [IsOpenImmersion u]
    (ho : Spec.map (CommRingCat.ofHom (Polynomial.constantCoeff (R := k))) ≫ u = P)
    (hη : Spec.map (CommRingCat.ofHom a) ≫ u = η) :
    let A := componentDegrees (f.fiber (P.base (IsLocalRing.closedPoint k)))
    IsLeast A p ∧ q ∈ A ∧ ∀ z, (∀ n ∈ A, z ∣ n) → z ∣ 1 := by
  haveI := projectiveSpace_proper k 1
  haveI := model_proper _ f hproj
  let ψ := pullback.snd f u
  haveI : IsProper ψ := MorphismProperty.pullback_snd (P := @IsProper) f u inferInstance
  have hdim : 2 ≤ r := by
    have := Nat.mul_le_mul hp.two_le hq.two_le
    omega
  haveI := diagonalHypersurface_integral hdim ht h
  obtain ⟨j,hj⟩ := restrict_pullback f u _ _ hη
  obtain ⟨i,_⟩ := restrict_pullback f u _ _ ho
  let Y : Scheme := pullback f u
  haveI : Nonempty Y :=
    ⟨(pullback.fst ψ _).base (j.inv.base (Classical.arbitrary _))⟩
  haveI := isIntegral_of_isOpenImmersion (pullback.fst f u)
  dsimp only
  rw [rational_fibre_degrees f _ P hP,← componentDegrees_iso i]
  exact affine_prime_fibre ψ (regular_open (pullback.fst f u) hr) (pullback.snd f η)
    hp hq hpq hd t ht h a ha b hb hc j hj

end OrbifoldMordell
