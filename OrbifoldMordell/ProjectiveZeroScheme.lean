import OrbifoldMordell.HypersurfaceCharts
import OrbifoldMordell.ClosedSubscheme
import Mathlib.AlgebraicGeometry.Noetherian

namespace OrbifoldMordell
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry
universe u

attribute [local instance] MvPolynomial.gradedAlgebra
variable {F : Type u} [Field F] {r n : ℕ}

private noncomputable abbrev affineCoordinate (i : Fin (r+1)) :
    (projectiveSpace F r).affineOpens :=
  ⟨variableOpen F i, Proj.isAffineOpen_basicOpen _ _ (isHomogeneous_X F i) zero_lt_one⟩

private theorem chartSection_value (i : Fin (r+1)) (P : MvPolynomial (Fin (r+1)) F)
    (hP : P.IsHomogeneous n) (p : variableOpen F i) :
    let M := p.val.1.toIdeal.primeCompl
    ((chartSection i P hP).val p).val =
      IsLocalization.mk' (Localization M) P ⟨(X i)^n, M.pow_mem (show X i ∈ M from p.2) n⟩ := by
  let G := homogeneousSubmodule (Fin (r+1)) F
  let b := HomogeneousLocalization.Away.mk G (isHomogeneous_X F i) n P (by simpa using hP)
  exact (ProjectiveSpectrum.Proj.awayToSection_apply G (X i) b p).trans (by
    rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk']
    rfl)

private theorem eqnOnOverlap (i j : Fin (r+1)) (P : MvPolynomial (Fin (r+1)) F)
    (hP : P.IsHomogeneous n) :
    let U := variableOpen F i
    let V := variableOpen F j
    let W := U ⊓ V
    let ri := (projectiveSpace F r).presheaf.map (homOfLE (show W ≤ U from inf_le_left)).op
    let rj := (projectiveSpace F r).presheaf.map (homOfLE (show W ≤ V from inf_le_right)).op
    ri (chartSection i P hP) =
      ri (chartSection i (X j ^ n) (by simpa using (isHomogeneous_X F j).pow n)) *
      rj (chartSection j P hP) := by
  apply Subtype.ext
  funext p
  apply HomogeneousLocalization.val_injective
  let pi : variableOpen F i := ⟨p.val,p.property.1⟩
  let pj : variableOpen F j := ⟨p.val,p.property.2⟩
  change ((chartSection i P hP).val pi).val =
    (((chartSection i (X j ^ n) (by simpa using (isHomogeneous_X F j).pow n)).val pi) *
      (chartSection j P hP).val pj).val
  rw [HomogeneousLocalization.val_mul]
  let M := p.val.1.toIdeal.primeCompl
  rw [chartSection_value, chartSection_value, chartSection_value]
  rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq]
  apply congrArg (algebraMap (MvPolynomial (Fin (r+1)) F) (Localization M))
  exact mul_assoc _ _ _


private noncomputable abbrev affineQuotientMap {X : Scheme.{u}} (U : X.affineOpens)
    (J : Ideal Γ(X,U)) : Spec (.of (Γ(X,U) ⧸ J)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ U.2.fromSpec

private theorem affineQuotient_ker_app {X : Scheme.{u}} (U : X.affineOpens) (J : Ideal Γ(X,U)) :
    RingHom.ker ((affineQuotientMap U J).app U.1).hom = J := by
  let φ := CommRingCat.ofHom (Ideal.Quotient.mk J)
  let g := Spec.map φ
  let e := (Spec (.of (Γ(X,U) ⧸ J))).presheaf.mapIso
    ((TopologicalSpace.Opens.map g.base).mapIso (eqToIso U.2.fromSpec_preimage_self)).op
  have H : (affineQuotientMap U J).app U.1 = φ ≫ (Scheme.ΓSpecIso _).inv ≫ e.hom := by
    rw [Scheme.comp_app, U.2.fromSpec_app_self, Category.assoc, g.naturality]
    change (Scheme.ΓSpecIso _).inv ≫ (Spec.map φ).appTop ≫ _ = _
    rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
    rfl
  ext x
  change ((affineQuotientMap U J).app U.1) x = 0 ↔ x ∈ J
  rw [H]
  change ((Scheme.ΓSpecIso _).inv ≫ e.hom) (Ideal.Quotient.mk J x) = 0 ↔ _
  rw [map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1, Ideal.Quotient.eq_zero_iff_mem]

private noncomputable abbrev localEquationMap (P : MvPolynomial (Fin (r+1)) F)
    (hP : P.IsHomogeneous n) (i : Fin (r+1)) :=
  affineQuotientMap (affineCoordinate i) (Ideal.span {chartSection i P hP})

private theorem vanishes_of_overlap {X Y : Scheme.{u}} (f : Y ⟶ X)
    (U V : X.Opens) (hV : f ⁻¹ᵁ V = ⊤) (s : Γ(X,U)) (w : Γ(X,V)) (z : Γ(X,U ⊓ V))
    (h : X.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op s =
      z * X.presheaf.map (homOfLE (show U ⊓ V ≤ V from inf_le_right)).op w)
    (hz : f.app V w = 0) : f.app U s = 0 := by
  let W := U ⊓ V
  let T := f ⁻¹ᵁ U
  have hTW : T ≤ f ⁻¹ᵁ W := by
    intro x hx
    exact ⟨hx, show x ∈ f ⁻¹ᵁ V from hV ▸ trivial⟩
  let g := f.appLE W T hTW
  let ri := X.presheaf.map (homOfLE (show W ≤ U from inf_le_left)).op
  let rj := X.presheaf.map (homOfLE (show W ≤ V from inf_le_right)).op
  have hi : ri ≫ g = f.app U := by
    rw [f.map_appLE, Scheme.Hom.appLE_eq_app]
  have hj : rj ≫ g = f.appLE V T (le_top.trans hV.ge) := f.map_appLE _ _
  have hz' : g (rj w) = 0 := by
    change (rj ≫ g) _ = _
    rw [hj]
    change Y.presheaf.map (homOfLE (show T ≤ f ⁻¹ᵁ V from le_top.trans hV.ge)).op (f.app V w) = 0
    rw [hz, map_zero]
  rw [← hi]
  change g (ri s) = 0
  exact (congrArg g h).trans (by rw [g.hom.map_mul, hz', mul_zero])

private theorem localEquation_vanishes (P : MvPolynomial (Fin (r+1)) F)
    (hP : P.IsHomogeneous n) (i j : Fin (r+1)) :
    (localEquationMap P hP j).app (variableOpen F i) (chartSection i P hP) = 0 := by
  apply vanishes_of_overlap (localEquationMap P hP j) (variableOpen F i) (variableOpen F j)
    _ (chartSection i P hP) (chartSection j P hP) _ (eqnOnOverlap i j P hP)
  · change chartSection j P hP ∈ RingHom.ker ((localEquationMap P hP j).app (variableOpen F j)).hom
    rw [affineQuotient_ker_app]
    exact Ideal.subset_span (Set.mem_singleton _)
  · let V := affineCoordinate (F := F) j
    let J := Ideal.span {chartSection j P hP}
    change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ⁻¹ᵁ (V.2.fromSpec ⁻¹ᵁ V.1) = ⊤
    rw [V.2.fromSpec_preimage_self]
    rfl

/-- The ideal sheaf defined by the homogeneous equation on the standard
affine cover. A section lies in the ideal exactly when it vanishes on all
the affine quotient schemes. -/
noncomputable def projectiveEquationIdeal (P : MvPolynomial (Fin (r+1)) F) (hP : P.IsHomogeneous n) :
    (projectiveSpace F r).IdealSheafData :=
  ⨅ j : Fin (r+1), (localEquationMap P hP j).ker

/-- On D₊(xᵢ) the compatible local kernels intersect in exactly (P/xᵢⁿ). -/
theorem projectiveEquationIdeal_chart (P : MvPolynomial (Fin (r+1)) F) (hP : P.IsHomogeneous n)
    (i : Fin (r+1)) :
    (projectiveEquationIdeal P hP).ideal (affineCoordinate i) = Ideal.span {chartSection i P hP} := by
  have hqc (j : Fin (r+1)) : QuasiCompact (localEquationMap P hP j) := by
    let V := affineCoordinate (F := F) j
    haveI : IsNoetherianRing Γ(projectiveSpace F r,V) :=
      isNoetherianRing_of_ringEquiv _ (projectiveChartSections F j).symm
    let J := Ideal.span {chartSection j P hP}
    haveI : IsNoetherianRing (Γ(projectiveSpace F r,V) ⧸ J) := inferInstance
    exact @quasiCompact_of_noetherianSpace_source (Spec (.of (Γ(projectiveSpace F r,V) ⧸ J))) _ inferInstance _
  rw [projectiveEquationIdeal, Scheme.IdealSheafData.ideal_iInf, iInf_apply]
  apply le_antisymm
  · apply (iInf_le _ i).trans
    rw [Scheme.Hom.ker_apply, affineQuotient_ker_app]
  · apply le_iInf
    intro j
    rw [Scheme.Hom.ker_apply]
    apply Ideal.span_le.mpr
    exact Set.singleton_subset_iff.mpr (localEquation_vanishes P hP i j)

/-- Structure map of the projective zero scheme of the homogeneous polynomial P. -/
noncomputable abbrev projectiveHypersurfaceMap (P : MvPolynomial (Fin (r+1)) F)
    (hP : P.IsHomogeneous n) :=
  zeroSchemeι (projectiveEquationIdeal P hP) ≫ projectiveSpaceMap F r

/-- Construction of a closed projective hypersurface with the scheme-theoretic
equations of the manuscript on every standard affine open. -/
theorem projectiveHypersurface_cutOutBy (P : MvPolynomial (Fin (r+1)) F)
    (hP : P.IsHomogeneous n) : CutOutBy (projectiveHypersurfaceMap P hP) r n P hP := by
  refine ⟨_, zeroScheme_isClosedImmersion _, rfl, ?_⟩
  intro i
  change (zeroSchemeι (projectiveEquationIdeal P hP)).ker.ideal (affineCoordinate i) = _
  rw [zeroScheme_ker]
  exact projectiveEquationIdeal_chart P hP i

end OrbifoldMordell
