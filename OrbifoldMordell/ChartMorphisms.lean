import OrbifoldMordell.ProjectiveZeroScheme

/-! Standard projective charts on arbitrary test schemes. The chart equations
are checked in rings of regular functions, including nonreduced rings. -/

namespace OrbifoldMordell
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u

namespace ChartTest
variable {T X Y : Scheme.{u}} {A B : CommRingCat.{u}} {U : X.Opens}

/-- Pull the coefficients of a map to an affine scheme back to functions on T. -/
noncomputable def scalars (f : T ⟶ Spec A) : A ⟶ Γ(T, ⊤) :=
  (Scheme.ΓSpecIso A).inv ≫ f.appTop

theorem scalars_comp (g : Y ⟶ T) (f : T ⟶ Spec A) :
    scalars (g ≫ f) = scalars f ≫ g.appTop := by
  rw [scalars, scalars, Scheme.comp_appTop, Category.assoc]

theorem scalars_spec (f : T ⟶ Spec A) (a : B ⟶ A) :
    scalars (f ≫ Spec.map a) = a ≫ scalars f := by
  rw [scalars, scalars, Scheme.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc]

theorem scalars_recover (f : T ⟶ Spec A) :
    T.toSpecΓ ≫ Spec.map (scalars f) = f := by
  rw [scalars, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
    ← SpecMap_ΓSpecIso_hom]
  rw [Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]

theorem scalars_toSpec (φ : A ⟶ Γ(T, ⊤)) :
    scalars (T.toSpecΓ ≫ Spec.map φ) = φ := by
  rw [scalars_spec, scalars, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]

/-- A map whose image lies in U gives a map on sections on all of T. -/
noncomputable def onChart (f : T ⟶ X) (U : X.Opens) (h : ⊤ ≤ f ⁻¹ᵁ U) : Γ(X,U) ⟶ Γ(T,⊤) :=
  f.appLE U ⊤ h

theorem onChart_congr {f g : T ⟶ X} (e : f = g) {hf : ⊤ ≤ f ⁻¹ᵁ U} {hg : ⊤ ≤ g ⁻¹ᵁ U} :
    onChart f U hf = onChart g U hg := by
  subst g
  rfl

theorem onChart_comp (g : Y ⟶ T) (f : T ⟶ X) (h : ⊤ ≤ f ⁻¹ᵁ U) :
    onChart (g ≫ f) U (fun y _ => h (show g.base y ∈ (⊤ : T.Opens) from trivial)) =
      onChart f U h ≫ g.appTop := by
  exact ((congrArg (onChart f U h ≫ ·) (Scheme.Hom.app_eq_appLE g (U := ⊤))).trans
    (Scheme.appLE_comp_appLE g f U ⊤ ⊤ h le_rfl)).symm

theorem fromSpec_sections (hU : IsAffineOpen U) :
    onChart hU.fromSpec U hU.fromSpec_preimage_self.ge = (Scheme.ΓSpecIso _).inv := by
  rw [onChart, Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  simp

theorem onChart_recover (f : T ⟶ X) (hU : IsAffineOpen U) (h : ⊤ ≤ f ⁻¹ᵁ U) :
    T.toSpecΓ ≫ Spec.map (onChart f U h) ≫ hU.fromSpec = f := by
  have hr : Set.range f.base ⊆ Set.range hU.fromSpec.base := by
    rw [hU.range_fromSpec]
    rintro _ ⟨x,rfl⟩
    exact h (show x ∈ (⊤ : T.Opens) from trivial)
  let g := IsOpenImmersion.lift hU.fromSpec f hr
  have H : g ≫ hU.fromSpec = f := IsOpenImmersion.lift_fac ..
  have H' : onChart f U h = scalars g := by
    have hg := onChart_comp g hU.fromSpec hU.fromSpec_preimage_self.ge
    rw [fromSpec_sections] at hg
    exact (onChart_congr H.symm).trans hg
  rw [H', ← Category.assoc, scalars_recover, H]

theorem chart_ext {f g : T ⟶ X} (hU : IsAffineOpen U)
    (hf : ⊤ ≤ f ⁻¹ᵁ U) (hg : ⊤ ≤ g ⁻¹ᵁ U) (h : onChart f U hf = onChart g U hg) :
    f = g := by
  exact (onChart_recover f hU hf).symm.trans (by rw [h, onChart_recover g hU hg])

theorem chart_exists (hU : IsAffineOpen U) (φ : Γ(X,U) ⟶ Γ(T,⊤)) :
    ∃ (f : T ⟶ X) (h : ⊤ ≤ f ⁻¹ᵁ U), onChart f U h = φ := by
  let g := T.toSpecΓ ≫ Spec.map φ
  have hg := onChart_comp g hU.fromSpec hU.fromSpec_preimage_self.ge
  rw [fromSpec_sections] at hg
  exact ⟨g ≫ hU.fromSpec, _, hg.trans (scalars_toSpec φ)⟩


open private OrbifoldMordell.closed_app_surjective from OrbifoldMordell.HypersurfaceCharts

/-- A map on sections factors through a surjective quotient whenever
it annihilates the kernel. -/
private theorem descend {C : CommRingCat.{u}} (p : A ⟶ B) (hp : Function.Surjective p)
    (φ : A ⟶ C) (h : RingHom.ker p.hom ≤ RingHom.ker φ.hom) :
    ∃ ψ : B ⟶ C, p ≫ ψ = φ := by
  let e := RingHom.quotientKerEquivOfSurjective (f := p.hom) hp
  let l := Ideal.Quotient.lift (RingHom.ker p.hom) φ.hom h
  refine ⟨CommRingCat.ofHom (l.comp e.symm.toRingHom), ?_⟩
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  have he : e (Ideal.Quotient.mk (RingHom.ker p.hom) x) = p.hom x := rfl
  change l (e.symm (p.hom x)) = _
  rw [← he, e.symm_apply_apply]
  rfl

theorem closed_chart_exists (i : Y ⟶ X) [IsClosedImmersion i] (hU : IsAffineOpen U)
    (φ : Γ(X,U) ⟶ Γ(T,⊤)) (h : i.ker.ideal ⟨U,hU⟩ ≤ RingHom.ker φ.hom) :
    ∃ (f : T ⟶ Y) (hf : ⊤ ≤ (f ≫ i) ⁻¹ᵁ U), onChart (f ≫ i) U hf = φ := by
  rw [Scheme.Hom.ker_apply] at h
  obtain ⟨ψ,hψ⟩ := descend (i.app U) (OrbifoldMordell.closed_app_surjective i U hU) φ h
  obtain ⟨f,hf,H⟩ := chart_exists (hU.preimage i) ψ
  refine ⟨f,hf,?_⟩
  rw [onChart, Scheme.comp_appLE, ← hψ, ← H]
  rfl

theorem closed_chart_vanishes (i : Y ⟶ X) [IsClosedImmersion i] (hU : IsAffineOpen U)
    (f : T ⟶ Y) (hf : ⊤ ≤ (f ≫ i) ⁻¹ᵁ U) (s : Γ(X,U))
    (hs : s ∈ i.ker.ideal ⟨U,hU⟩) : onChart (f ≫ i) U hf s = 0 := by
  rw [Scheme.Hom.ker_apply] at hs
  change i.app U s = 0 at hs
  rw [onChart, Scheme.comp_appLE, ConcreteCategory.comp_apply, hs, map_zero]

end ChartTest
end OrbifoldMordell

namespace OrbifoldMordell.ChartTest
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped AlgebraicGeometry
universe u

attribute [local instance] MvPolynomial.gradedAlgebra
open private OrbifoldMordell.chartSection_value OrbifoldMordell.eqnOnOverlap from OrbifoldMordell.ProjectiveZeroScheme
open private OrbifoldMordell.chartVars from OrbifoldMordell.ProjectiveCharts
variable {F : Type u} [Field F] {r : ℕ} {T S : Scheme.{u}}

noncomputable abbrev affineOpen (F : Type u) [Field F] {r : ℕ} (i : Fin (r+1)) :
    (projectiveSpace F r).affineOpens :=
  ⟨variableOpen F i, Proj.isAffineOpen_basicOpen _ _ (isHomogeneous_X F i) zero_lt_one⟩

noncomputable def ratio (F : Type u) [Field F] {r : ℕ} (i j : Fin (r+1)) :
    Γ(projectiveSpace F r, variableOpen F i) :=
  chartSection i (X j) (isHomogeneous_X F j)

theorem ratio_self (i : Fin (r+1)) : ratio F i i = 1 := by
  apply (projectiveChartSections F i).injective
  rw [ratio, projectiveChartSections_equation, map_one]
  simp [dehomogenize, OrbifoldMordell.chartVars]

theorem ratio_ne {i j : Fin (r+1)} (hj : j ≠ i) :
    projectiveChartSections F i (ratio F i j) = X ⟨j,hj⟩ := by
  rw [ratio, projectiveChartSections_equation]
  simp [dehomogenize, OrbifoldMordell.chartVars, hj]

/-- At a homogeneous prime not containing xᵢ, the germ of xⱼ/xᵢ is a
unit precisely when xⱼ is outside that prime. -/
theorem ratio_basicOpen_le (i j : Fin (r+1)) :
    (projectiveSpace F r).basicOpen (ratio F i j) ≤ variableOpen F j := by
  intro x hx
  obtain ⟨hi,hu⟩ := ((projectiveSpace F r).mem_basicOpen'' (ratio F i j) x).mp hx
  let G := homogeneousSubmodule (Fin (r+1)) F
  have H := hu.map (Proj.stalkIso' G x)
  have he : IsUnit ((ratio F i j).val ⟨x,hi⟩) := by
    exact (Proj.stalkIso'_germ G (variableOpen F i) x hi (ratio F i j)) ▸ H
  rw [← HomogeneousLocalization.isUnit_iff_isUnit_val, ratio,
      OrbifoldMordell.chartSection_value, IsLocalization.AtPrime.isUnit_mk'_iff] at he
  exact he

def InChart (f : T ⟶ projectiveSpace F r) (i : Fin (r+1)) := ⊤ ≤ f ⁻¹ᵁ variableOpen F i

noncomputable def coord (f : T ⟶ projectiveSpace F r) (i : Fin (r+1)) (h : InChart f i)
    (j : Fin (r+1)) : Γ(T,⊤) := onChart f (variableOpen F i) h (ratio F i j)

theorem coord_self (f : T ⟶ projectiveSpace F r) (i : Fin (r+1)) (h : InChart f i) :
    coord f i h i = 1 := by rw [coord, ratio_self, map_one]

theorem coord_inChart (f : T ⟶ projectiveSpace F r) (i j : Fin (r+1)) (hi : InChart f i)
    (h : IsUnit (coord f i hi j)) : InChart f j := by
  have he := T.basicOpen_of_isUnit h
  rw [coord, onChart, Scheme.basicOpen_appLE, top_inf_eq] at he
  exact he.ge.trans (f.preimage_le_preimage_of_le (ratio_basicOpen_le i j))

/-- The transition formula xₖ/xᵢ = (xⱼ/xᵢ)(xₖ/xⱼ) for functions on
an arbitrary test scheme mapping into the overlap. -/
theorem coord_change (f : T ⟶ projectiveSpace F r) (i j : Fin (r+1))
    (hi : InChart f i) (hj : InChart f j) (k : Fin (r+1)) :
    coord f i hi k = coord f i hi j * coord f j hj k := by
  let U := variableOpen F i
  let V := variableOpen F j
  let W := U ⊓ V
  let ri := (projectiveSpace F r).presheaf.map (homOfLE (show W ≤ U from inf_le_left)).op
  let rj := (projectiveSpace F r).presheaf.map (homOfLE (show W ≤ V from inf_le_right)).op
  have hw : ⊤ ≤ f ⁻¹ᵁ W := fun x hx => ⟨hi hx,hj hx⟩
  let g := f.appLE W ⊤ hw
  have h : ri (ratio F i k) = ri (ratio F i j) * rj (ratio F j k) := by
    have H := OrbifoldMordell.eqnOnOverlap i j (X k) (isHomogeneous_X F k)
    simpa only [pow_one] using H
  have hi' : ri ≫ g = onChart f U hi := f.map_appLE _ _
  have hj' : rj ≫ g = onChart f V hj := f.map_appLE _ _
  unfold coord
  rw [← hi', ← hj']
  change g (ri (ratio F i k)) = g (ri (ratio F i j)) * g (rj (ratio F j k))
  rw [h, map_mul]

end OrbifoldMordell.ChartTest

namespace OrbifoldMordell.ChartTest
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped AlgebraicGeometry
universe u

variable {F : Type u} [Field F] {r : ℕ} {T V : Scheme.{u}}

private abbrev Vars {r : ℕ} (i : Fin (r+1)) := {j : Fin (r+1) // j ≠ i}

/-- Coordinates of a map into a projective chart evaluated as regular
functions on the test scheme. -/
noncomputable def readChart (f : T ⟶ projectiveSpace F r) (i : Fin (r+1)) (h : InChart f i) :
    MvPolynomial (Vars i) F →+* Γ(T,⊤) :=
  (onChart f (variableOpen F i) h).hom.comp (projectiveChartSections F i).symm.toRingHom

theorem readChart_apply (f : T ⟶ projectiveSpace F r) (i : Fin (r+1)) (h : InChart f i)
    (s : Γ(projectiveSpace F r, variableOpen F i)) :
    readChart f i h (projectiveChartSections F i s) = onChart f (variableOpen F i) h s := by
  simp [readChart]

theorem readChart_X (f : T ⟶ projectiveSpace F r) (i : Fin (r+1)) (h : InChart f i)
    (j : Vars i) : readChart f i h (X j) = coord f i h j.val := by
  rw [← ratio_ne (F := F) j.property, readChart_apply, coord]

/-- Pullback of a scalar is determined by the composite map to the base. -/
theorem readChart_C (f : T ⟶ projectiveSpace F r) (i : Fin (r+1)) (h : InChart f i)
    (c : F) : readChart f i h (C c) = scalars (f ≫ projectiveSpaceMap F r) c := by
  let U := affineOpen F i
  let e := CommRingCat.ofHom (projectiveChartSections F i).toRingHom
  let φ := CommRingCat.ofHom (readChart f i h)
  have he : e ≫ φ = onChart f U.1 h := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (readChart_apply f i h)
  have hf : T.toSpecΓ ≫ Spec.map φ ≫ Spec.map e ≫ U.2.fromSpec = f := by
    rw [← Category.assoc (Spec.map φ), ← Spec.map_comp, he, onChart_recover]
  have H := congrArg (fun g => g ≫ projectiveSpaceMap F r) hf
  dsimp only at H
  rw [Category.assoc, Category.assoc, Category.assoc, projectiveChart_over,
    ← Spec.map_comp] at H
  rw [← H, scalars_toSpec]
  rfl

theorem projective_chart_ext (f g : T ⟶ projectiveSpace F r) (i : Fin (r+1))
    (hf : InChart f i) (hg : InChart g i)
    (hb : f ≫ projectiveSpaceMap F r = g ≫ projectiveSpaceMap F r)
    (hc : ∀ j, coord f i hf j = coord g i hg j) : f = g := by
  have H : readChart f i hf = readChart g i hg := by
    apply MvPolynomial.ringHom_ext
    · intro c; rw [readChart_C, readChart_C, hb]
    · intro j; rw [readChart_X, readChart_X, hc]
  apply chart_ext (affineOpen F i).2 hf hg
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro s
  exact (readChart_apply f i hf s).symm.trans (by rw [H, readChart_apply])

/-- The diagonal equation evaluated in any commutative ring of sections. -/
def equation {R : Type u} [CommRing R] {d : ℕ} (a : R) (x : Fin d → R) : R :=
  ∑ j, a ^ j.val * x j ^ d

private theorem eval_equation {R : Type u} [CommRing R] (i : Fin (r+1)) (t : F)
    (φ : MvPolynomial (Vars i) F →+* R) (a : F →+* R) (x : Fin (r+1) → R)
    (hc : ∀ c, φ (C c) = a c) (hx : ∀ j, φ (X j) = x j.val) (hi : x i = 1) :
    φ (dehomogenize i (diagonalPolynomial _ t)) = equation (a t) x := by
  have H (j : Fin (r+1)) : φ (dehomogenize i (X j)) = x j := by
    rw [← projectiveChartSections_equation i (X j) (isHomogeneous_X F j)]
    change φ (projectiveChartSections F i (ratio F i j)) = _
    by_cases h : j = i
    · subst j; rw [ratio_self, map_one, map_one, hi]
    · rw [ratio_ne h, hx]
  have hl (c : F) : dehomogenize i (C c) = C c := eval₂Hom_C _ _ _
  simp only [diagonalPolynomial, map_sum, map_mul, map_pow, hl, H, hc, equation]

/-- A closed embedding with the chart equations of a diagonal hypersurface. -/
structure Presentation (π : V ⟶ Spec (.of F)) (r : ℕ) (t : F) where
  emb : V ⟶ projectiveSpace F r
  closed : IsClosedImmersion emb
  over : emb ≫ projectiveSpaceMap F r = π
  ideal : ∀ i : Fin (r+1), emb.ker.ideal (affineOpen F i) =
    Ideal.span {chartSection i (diagonalPolynomial _ t) (diagonalPolynomial_homogeneous ..)}

attribute [instance] Presentation.closed

variable {π : V ⟶ Spec (.of F)} {t : F}

theorem presentation_of_cutOutBy
    (h : CutOutBy π r (r+1) (diagonalPolynomial _ t) (diagonalPolynomial_homogeneous _ _)) :
    Nonempty (Presentation π r t) := by
  obtain ⟨i,hi,hπ,he⟩ := h
  exact ⟨i,hi,hπ,he⟩

theorem coord_equation (D : Presentation π r t) (f : T ⟶ V) (i : Fin (r+1))
    (hf : InChart (f ≫ D.emb) i) :
    equation (scalars (f ≫ π) t) (coord (f ≫ D.emb) i hf) = 0 := by
  let g := f ≫ D.emb
  have hc (z : F) : readChart g i hf (C z) = (scalars (f ≫ π)).hom z := by
    rw [readChart_C, show g ≫ projectiveSpaceMap F r = f ≫ π by rw [Category.assoc, D.over]]
  have H := eval_equation i t (readChart g i hf) (scalars (f ≫ π)).hom (coord g i hf)
    hc (readChart_X g i hf) (coord_self g i hf)
  refine H.symm.trans ?_
  rw [← projectiveChartSections_equation i _ (diagonalPolynomial_homogeneous ..), readChart_apply]
  apply closed_chart_vanishes D.emb (affineOpen F i).2
  rw [D.ideal]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- A tuple of regular functions satisfying the equation and normalized
at xᵢ = 1 gives an actual morphism into the specified chart. -/
theorem coord_exists (D : Presentation π r t) (p : T ⟶ Spec (.of F)) (i : Fin (r+1))
    (x : Fin (r+1) → Γ(T,⊤)) (hi : x i = 1) (hx : equation (scalars p t) x = 0) :
    ∃ (f : T ⟶ V) (hf : InChart (f ≫ D.emb) i),
      f ≫ π = p ∧ ∀ j, coord (f ≫ D.emb) i hf j = x j := by
  let a := (scalars p).hom
  let φ : MvPolynomial (Vars i) F →+* Γ(T,⊤) := eval₂Hom a (fun j => x j.val)
  have hc (z : F) : φ (C z) = a z := eval₂Hom_C _ _ _
  have hv (j : Vars i) : φ (X j) = x j.val := eval₂Hom_X' _ _ _
  let ψ := CommRingCat.ofHom (φ.comp (projectiveChartSections F i).toRingHom)
  have hz : D.emb.ker.ideal (affineOpen F i) ≤ RingHom.ker ψ.hom := by
    rw [D.ideal, Ideal.span_le, Set.singleton_subset_iff]
    change φ (projectiveChartSections F i (chartSection i (diagonalPolynomial _ t)
      (diagonalPolynomial_homogeneous ..))) = 0
    rw [projectiveChartSections_equation, eval_equation i t φ a x hc hv hi]
    exact hx
  obtain ⟨f,hf,H⟩ := closed_chart_exists D.emb (affineOpen F i).2 ψ hz
  have he : readChart (f ≫ D.emb) i hf = φ := by
    apply RingHom.ext
    intro P
    obtain ⟨s,rfl⟩ := (projectiveChartSections F i).surjective P
    rw [readChart_apply, H]
    rfl
  refine ⟨f,hf,?_,?_⟩
  · have hs : scalars (f ≫ π) = scalars p := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      have h := readChart_C (f ≫ D.emb) i hf c
      rw [he, hc, Category.assoc, D.over] at h
      exact h.symm
    exact (scalars_recover _).symm.trans (by rw [hs, scalars_recover])
  · intro j
    by_cases h : j = i
    · subst j; rw [coord_self, hi]
    exact (readChart_X (f ≫ D.emb) i hf ⟨j,h⟩).symm.trans (by rw [he, hv])

end OrbifoldMordell.ChartTest
