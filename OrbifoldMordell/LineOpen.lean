import OrbifoldMordell.LineChart

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial ChartTest
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
open private OrbifoldMordell.chartLift OrbifoldMordell.chartVars from OrbifoldMordell.ProjectiveCharts

private noncomputable def otherIndex (j l : Fin 2) (hl : l ≠ j) :
    {i : Fin 2 // i ≠ j} ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ => ⟨l,hl⟩
  left_inv := by
    rintro ⟨i,hi⟩
    apply Subtype.ext
    dsimp
    omega
  right_inv := by intro z; cases z; rfl

/-- Identify the affine coordinate ring in this chart with k[T],
and track its origin and an arbitrary point with coordinates in L. -/
theorem line_open (k L : Type u) [Field k] [Field L] [Algebra k L]
    (j l : Fin 2) (hl : l ≠ j) (x : Fin 2 → k) (hx : x j = 1) (hx' : x l = 0)
    (y : Fin 2 → L) (hy : y j = 1) (a : Polynomial k →+* L)
    (ha : ∀ c, a (Polynomial.C c) = algebraMap k L c) (hay : a Polynomial.X = y l) :
    ∃ u : Spec (.of (Polynomial k)) ⟶ projectiveSpace k 1, IsOpenImmersion u ∧
      Spec.map (CommRingCat.ofHom (Polynomial.constantCoeff (R := k))) ≫ u =
        lineChartPoint (k := k) x j (hx ▸ one_ne_zero) ∧
      Spec.map (CommRingCat.ofHom a) ≫ u = lineChartPoint (k := k) y j (hy ▸ one_ne_zero) := by
  let G := homogeneousSubmodule (Fin 2) k
  let φ := (renameEquiv k (otherIndex j l hl)).trans (pUnitAlgEquiv k)
  let e := (standardChartRingEquiv k j).trans φ.toRingEquiv
  let g := Proj.awayι G (X j) (isHomogeneous_X k j) zero_lt_one
  let u := Spec.map e.toCommRingCatIso.hom ≫ g
  have H (F : Type u) [Field F] [Algebra k F] (z : Fin 2 → F)
      (hz : z j = 1) (b : Polynomial k →+* F)
      (hb : ∀ c, b (Polynomial.C c) = algebraMap k F c) (hb' : b Polynomial.X = z l) :
      Spec.map (CommRingCat.ofHom b) ≫ u = lineChartPoint (k := k) z j (hz ▸ one_ne_zero) := by
    let ev := MvPolynomial.eval₂Hom (algebraMap k F) z
    let loc : Localization.Away (X (R := k) j) →+* F := IsLocalization.Away.lift (X j)
      (g := ev) (by simp [ev,hz])
    have he : b.comp (φ.toRingEquiv.toRingHom.comp (OrbifoldMordell.chartLift j)) = loc := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (X (R := k) j))
      have He (P : MvPolynomial (Fin 2) k) :
          OrbifoldMordell.chartLift j (algebraMap _ (Localization.Away (X (R := k) j)) P) =
            dehomogenize j P := IsLocalization.Away.lift_eq _ _ _
      have He' (P : MvPolynomial (Fin 2) k) :
          loc (algebraMap _ (Localization.Away (X (R := k) j)) P) = ev P :=
        IsLocalization.Away.lift_eq _ _ _
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, He, He', ev, dehomogenize, eval₂Hom_C]
        simpa [φ, pUnitAlgEquiv_apply] using hb c
      · intro i
        simp only [RingHom.comp_apply, He, He', ev, dehomogenize, eval₂Hom_X']
        by_cases hi : i = j
        · simp [OrbifoldMordell.chartVars,hi,hz]
        have hi' : i = l := by omega
        subst i
        simp [OrbifoldMordell.chartVars,hl,φ,pUnitAlgEquiv_apply,hb']
    unfold u
    rw [← Category.assoc, ← Spec.map_comp]
    apply congrArg (· ≫ g)
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro w
    exact DFunLike.congr_fun he w.val
  refine ⟨u,?_,H k x hx _ ?_ ?_, H L y hy a ha hay⟩
  · unfold u g; infer_instance
  · intro c; simp
  · simp [hx']

end OrbifoldMordell
