import OrbifoldMordell.AffinePrime
import OrbifoldMordell.PrimeFibres

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial ChartTest
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
open private OrbifoldMordell.chartConst OrbifoldMordell.val_const
  OrbifoldMordell.coordRatio OrbifoldMordell.val_ratio_mul OrbifoldMordell.chartLift
  OrbifoldMordell.chartVars from OrbifoldMordell.ProjectiveCharts

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem lineChartPoint_over (x : Fin 2 → L) (j : Fin 2) (hj : x j ≠ 0) :
    lineChartPoint (k := k) x j hj ≫ projectiveSpaceMap k 1 =
      Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
  let ev := MvPolynomial.eval₂Hom (algebraMap k L) x
  let loc : Localization.Away (X (R := k) j) →+* L := IsLocalization.Away.lift (X j)
    (g := ev) (by simpa [ev] using isUnit_iff_ne_zero.mpr hj)
  unfold lineChartPoint
  dsimp only
  rw [Category.assoc, projectiveSpaceMap, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change loc (OrbifoldMordell.chartConst j c).val = algebraMap k L c
  rw [OrbifoldMordell.val_const]
  exact (IsLocalization.Away.lift_eq _ _ _).trans (eval₂Hom_C _ _ _)

theorem lineChartPoint_coords (x : Fin 2 → L) (j : Fin 2) (hj : x j ≠ 0) :
    let f := lineChartPoint (k := k) x j hj
    let E := (Scheme.ΓSpecIso (.of L)).commRingCatIsoToRingEquiv
    ∃ h : InChart f j, ∀ i, E (coord f j h i) * x j = x i := by
  intro f E
  let G := homogeneousSubmodule (Fin 2) k
  let U := Proj.basicOpen G (X j)
  let hx := isHomogeneous_X k j
  let hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ hx zero_lt_one
  let a := Proj.awayToSection G (X j)
  let g := Proj.awayι G (X j) hx zero_lt_one
  let D := Proj.basicOpenIsoAway G (X j) hx zero_lt_one
  have hfac : hU.fromSpec = Spec.map a ≫ g := by
    rw [← cancel_epi hU.isoSpec.hom]
    change U.toSpecΓ ≫ hU.fromSpec = U.toSpecΓ ≫ Spec.map a ≫ g
    rw [hU.toSpecΓ_fromSpec, ← Category.assoc]
    change U.ι = (Proj.basicOpenIsoSpec G (X j) hx zero_lt_one).hom ≫
      (Proj.basicOpenIsoSpec G (X j) hx zero_lt_one).inv ≫ U.ι
    simp
  let ev := MvPolynomial.eval₂Hom (algebraMap k L) x
  let loc : Localization.Away (X (R := k) j) →+* L := IsLocalization.Away.lift (X j)
    (g := ev) (by simpa [ev] using isUnit_iff_ne_zero.mpr hj)
  let b := CommRingCat.ofHom (loc.comp (algebraMap (VariableChartRing k j) _))
  let φ := D.inv ≫ b
  have hf : f = Spec.map φ ≫ hU.fromSpec := by
    rw [hfac, ← Category.assoc, ← Spec.map_comp]
    change Spec.map b ≫ g = Spec.map (D.hom ≫ D.inv ≫ b) ≫ g
    rw [D.hom_inv_id_assoc]
  have H := onChart_comp (Spec.map φ) hU.fromSpec hU.fromSpec_preimage_self.ge
  rw [fromSpec_sections, ← Scheme.ΓSpecIso_inv_naturality] at H
  rw [hf]
  refine ⟨?_,?_⟩
  · intro y _; exact hU.fromSpec_preimage_self.ge (show (Spec.map φ).base y ∈ ⊤ from trivial)
  intro i
  rw [coord,H]
  let z := OrbifoldMordell.coordRatio (F := k) j i
  change E (E.symm (b (D.commRingCatIsoToRingEquiv.symm (D.commRingCatIsoToRingEquiv z)))) * _ = _
  rw [RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply]
  have he (l : Fin 2) : loc (algebraMap _ (Localization.Away (X (R := k) j)) (X l)) = x l :=
    (IsLocalization.Away.lift_eq _ _ _).trans (eval₂Hom_X' _ _ _)
  have he' := congrArg loc (OrbifoldMordell.val_ratio_mul (F := k) j i)
  rw [map_mul, he, he] at he'
  exact he'

/-- The projective point [x:1] can equally be evaluated as [1:1/x]. -/
theorem lineChartPoint_inverse (x : L) (hx : x ≠ 0) :
    lineChartPoint (k := k) ![x,1] 1 (by simp) =
      lineChartPoint (k := k) ![1,x⁻¹] 0 (by simp) := by
  let f := lineChartPoint (k := k) ![x,1] 1 (by simp)
  let g := lineChartPoint (k := k) ![1,x⁻¹] 0 (by simp)
  let E := (Scheme.ΓSpecIso (.of L)).commRingCatIsoToRingEquiv
  obtain ⟨h,hf⟩ := lineChartPoint_coords (k := k) ![x,1] 1 (by simp)
  obtain ⟨l,hg⟩ := lineChartPoint_coords (k := k) ![1,x⁻¹] 0 (by simp)
  have he : E (coord f 1 h 0) = x := by simpa [f,E] using hf 0
  have hi : InChart f 0 := by
    refine coord_inChart f 1 0 h ?_
    have hu := (isUnit_iff_ne_zero.mpr hx).map E.symm
    rwa [← he, RingEquiv.symm_apply_apply] at hu
  refine projective_chart_ext f g 0 hi l (by unfold f g; rw [lineChartPoint_over,lineChartPoint_over]) ?_
  intro i
  fin_cases i
  · exact (coord_self f 0 hi).trans (coord_self g 0 l).symm
  · apply E.injective
    have H := congrArg E (coord_change f 1 0 h hi 1)
    rw [coord_self,map_one,map_mul,he] at H
    have H' : E (coord g 0 l 1) = x⁻¹ := by simpa [g,E] using hg 1
    change E (coord f 0 hi 1) = E (coord g 0 l 1)
    rw [H']
    exact mul_left_cancel₀ hx (H.symm.trans (mul_inv_cancel₀ hx).symm)

end OrbifoldMordell
