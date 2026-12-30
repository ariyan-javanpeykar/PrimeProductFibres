import OrbifoldMordell.Isotrivial
import OrbifoldMordell.ChartDomain

/-! Integrality on the standard open cover, geometric integrality, and the
generic-fibre properties of the diagonal hypersurface in Theorem B(i). -/

namespace OrbifoldMordell

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u

variable {F : Type u} [Field F] {V W : Scheme.{u}} {r : ℕ}
    {π : V ⟶ Spec (.of F)} {t : F}

theorem integral_of_iso (e : V ≅ W) [AlgebraicGeometry.IsIntegral V] :
    AlgebraicGeometry.IsIntegral W := by
  haveI : Nonempty W := ⟨e.hom.base (Classical.arbitrary V)⟩
  exact isIntegral_of_isOpenImmersion e.inv

/-- An open cover by integral schemes with pairwise nonempty intersections
is integral. Reducedness is checked on the stalks. -/
theorem integral_of_charts {ι : Type} [Nonempty ι] (U : ι → V.Opens)
    (hU : (⨆ i, U i) = ⊤) (h : ∀ i, AlgebraicGeometry.IsIntegral (U i).toScheme)
    (hij : ∀ i j, i ≠ j → ((U i : Set V) ∩ U j).Nonempty) :
    AlgebraicGeometry.IsIntegral V := by
  classical
  have cover (x : V) : ∃ i, x ∈ U i := by
    apply TopologicalSpace.Opens.mem_iSup.mp
    rw [hU]
    trivial
  have hi (i : ι) : IsIrreducible (U i : Set V) := by
    haveI := h i
    have H := (IrreducibleSpace.isIrreducible_univ (U i).toScheme).image
      (U i).ι.base (U i).ι.base.hom.continuous.continuousOn
    rw [Set.image_univ, Scheme.Opens.range_ι] at H
    exact H
  rw [isIntegral_iff_irreducibleSpace_and_isReduced, irreducibleSpace_def]
  constructor
  · obtain ⟨z,hz⟩ := (hi (Classical.arbitrary ι)).1
    refine ⟨⟨z,trivial⟩,?_⟩
    rintro a b ha hb ⟨x,_,hx⟩ ⟨y,_,hy⟩
    obtain ⟨i,hi'⟩ := cover x
    obtain ⟨j,hj'⟩ := cover y
    have H : ((U i : Set V) ∩ U j).Nonempty := by
      by_cases e : i = j
      · exact ⟨x,hi',e ▸ hi'⟩
      exact hij i j e
    obtain ⟨w,_,hwa,hwj⟩ := (hi i).2 a _ ha (U j).isOpen ⟨x,hi',hx⟩ H
    obtain ⟨u,_,hua,hub⟩ := (hi j).2 a b ha hb ⟨w,hwj,hwa⟩ ⟨y,hj',hy⟩
    exact ⟨u,trivial,hua,hub⟩
  · apply (config := { allowSynthFailures := true }) isReduced_of_isReduced_stalk
    intro x
    obtain ⟨i,hx⟩ := cover x
    haveI := h i
    let y : (U i).toScheme := ⟨x,hx⟩
    let e := asIso ((U i).ι.stalkMap y)
    exact isReduced_of_injective e.hom.hom e.commRingCatIsoToRingEquiv.injective

namespace ChartTest
open MvPolynomial
open private OrbifoldMordell.quotient_chart from OrbifoldMordell.HypersurfaceCharts

theorem integral_chart [CharZero F] (D : Presentation π r t) (ht : t ≠ 0) (hr : 2 ≤ r)
    (j : Fin (r+1)) : AlgebraicGeometry.IsIntegral (D.emb ⁻¹ᵁ variableOpen F j).toScheme := by
  let c := fun k : {i : Fin (r+1) // i ≠ j} => t^k.val.val / t^j.val
  have hc : ∀ i, c i ≠ 0 := fun _ => div_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ ht)
  haveI : Nontrivial {i : Fin (r+1) // i ≠ j} := by
    apply Fintype.one_lt_card_iff_nontrivial.mp
    rw [Fintype.card_subtype_compl (fun k : Fin (r+1) => k = j), Fintype.card_fin,
      Fintype.card_subtype_eq]
    omega
  let J := Ideal.span {chartPolynomial (r+1) c}
  let e := projectiveChartSections F j
  have hJ : J = (D.emb.ker.ideal (affineOpen F j)).map e.toRingHom := by
    rw [D.ideal, Ideal.map_span, Set.image_singleton]
    change J = Ideal.span {projectiveChartSections F j
      (chartSection j _ (diagonalPolynomial_homogeneous (r+1) t))}
    rw [projectiveChartSections_equation, dehomogenize_diagonal t ht,
      Ideal.span_singleton_mul_left_unit ((isUnit_iff_ne_zero.mpr (pow_ne_zero _ ht)).map C)]
  obtain ⟨E,_⟩ := OrbifoldMordell.quotient_chart D.emb _ (affineOpen F j).2 e J hJ
  haveI := chartPolynomial_domain (Nat.succ_pos r) hc
  exact integral_of_iso E

private theorem twoCoordinates {L : Type u} [Field L] [IsAlgClosed L]
    {a : L} (ha : a ≠ 0) {i j : Fin (r+1)} (h : i ≠ j) :
    ∃ x : Fin (r+1) → L, x i = 1 ∧ IsUnit (x j) ∧ equation a x = 0 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-(a^i.val) / a^j.val) (Nat.succ_pos r)
  have hne : z ≠ 0 := by
    intro e
    rw [e, zero_pow (Nat.succ_ne_zero r)] at hz
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ha)) (pow_ne_zero _ ha) hz.symm
  let x := fun k => if k = i then (1 : L) else if k = j then z else 0
  refine ⟨x,by simp [x],by simp [x,h.symm,hne],?_⟩
  unfold equation
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Finset.sum_eq_single j]
  · rw [show x i = 1 by simp [x], show x j = z by simp [x,h.symm], hz,
      mul_div_cancel₀ _ (pow_ne_zero _ ha), one_pow, mul_one, neg_add_cancel]
  · intro k hk hkj
    have hki := (Finset.mem_erase.mp hk).1
    simp [x, hki, hkj]
  · simp [h.symm]

theorem chart_intersection (D : Presentation π r t) (ht : t ≠ 0)
    (i j : Fin (r+1)) (h : i ≠ j) :
    ((D.emb ⁻¹ᵁ variableOpen F i : Set V) ∩ (D.emb ⁻¹ᵁ variableOpen F j : Set V)).Nonempty := by
  let L := AlgebraicClosure F
  let a := algebraMap F L
  let T := Spec (.of L)
  let ψ := (Scheme.ΓSpecIso (.of L)).inv
  let φ := CommRingCat.ofHom a ≫ ψ
  let p := T.toSpecΓ ≫ Spec.map φ
  obtain ⟨x,hx,hu,he⟩ := twoCoordinates ((map_ne_zero a).mpr ht) h
  have H : equation (scalars p t) (fun k => ψ (x k)) = 0 := by
    rw [scalars_toSpec]
    change equation (ψ (a t)) _ = 0
    simpa only [equation, map_sum, map_mul, map_pow, map_zero] using congrArg (fun z => ψ z) he
  obtain ⟨f,hi,_,hf⟩ := coord_exists D p i _ (by rw [hx, map_one]) H
  have hj := coord_inChart (f ≫ D.emb) i j hi (by rw [hf]; exact hu.map ψ.hom)
  let z : T := IsLocalRing.closedPoint L
  exact ⟨f.base z,hi (show z ∈ (⊤ : T.Opens) from trivial),
    hj (show z ∈ (⊤ : T.Opens) from trivial)⟩

end ChartTest

/-- Integrality over the field of definition, for the equation itself. -/
theorem diagonalHypersurface_integral [CharZero F] (hr : 2 ≤ r) (ht : t ≠ 0)
    (hπ : CutOutBy π r (r+1) (diagonalPolynomial _ t) (diagonalPolynomial_homogeneous ..)) :
    AlgebraicGeometry.IsIntegral V := by
  obtain ⟨D⟩ := ChartTest.presentation_of_cutOutBy hπ
  exact integral_of_charts (fun i => D.emb ⁻¹ᵁ variableOpen F i)
    (D.emb.preimage_iSup_eq_top (projectiveChart_cover F _))
    (ChartTest.integral_chart D ht hr) (ChartTest.chart_intersection D ht)

end OrbifoldMordell

namespace OrbifoldMordell

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u

variable {F : Type u} [Field F] {V : Scheme.{u}}
    {π : V ⟶ Spec (.of F)} {r : ℕ} {t : F}

/-- Integrality after base change to the algebraic closure, by transporting
the result on the Fermat hypersurface across the projective isomorphism. -/
theorem diagonalHypersurface_geometricallyIntegral [CharZero F] (hr : 2 ≤ r) (ht : t ≠ 0)
    (hπ : CutOutBy π r (r+1) (diagonalPolynomial _ t) (diagonalPolynomial_homogeneous ..)) :
    GeometricallyIntegral π := by
  let L := AlgebraicClosure F
  let a := algebraMap F L
  let b := Spec.map (CommRingCat.ofHom (RingHom.id L))
  haveI : IsIso b := by
    change IsIso (Spec.map (𝟙 (CommRingCat.of L)))
    rw [Spec.map_id]
    infer_instance
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (a t) (Nat.succ_pos r)
  have hn : s ≠ 0 := by
    intro e
    rw [e, zero_pow (Nat.succ_ne_zero r)] at hs
    exact (map_ne_zero a).mpr ht hs.symm
  have H := projectiveHypersurface_cutOutBy (diagonalPolynomial (r+1) (1 : L))
    (diagonalPolynomial_homogeneous ..)
  haveI := diagonalHypersurface_integral hr one_ne_zero H
  obtain ⟨e,_⟩ := diagonal_fermatIso hπ H a (RingHom.id L) hn hs
  exact integral_of_iso ((asIso (pullback.fst (fermatFamily L r) b)).symm ≪≫ e.symm)

theorem diagonalPolynomial_ne_zero (r : ℕ) (t : F) :
    diagonalPolynomial (r+1) t ≠ 0 := by
  let x : Fin (r+1) → F := fun i => if i = 0 then 1 else 0
  intro h
  have H := eval_diagonalPolynomial (r+1) t x
  rw [h, map_zero, diagonal, Finset.sum_eq_single (0 : Fin (r+1))] at H
  · simp [x] at H
  · intro j _ hj
    simp [x,hj]
  · simp

/-- All the generic-fibre properties in B(i) for the diagonal hypersurface
itself. Producing the smooth projective fibration with this fibre is separate. -/
theorem diagonalHypersurface_generic (K : Type u) [Field K] [Algebra K F] [CharZero F]
    (hr : 2 ≤ r) (ht : t ≠ 0)
    (hπ : CutOutBy π r (r+1) (diagonalPolynomial _ t) (diagonalPolynomial_homogeneous ..)) :
    GeometricallyIntegral π ∧ IsSmooth π ∧ DegreeHypersurface π r (r+1) ∧
      IsotrivialGeneric (K := K) π := by
  haveI := diagonalHypersurface_smoothDimension π r t ht hπ
  exact ⟨diagonalHypersurface_geometricallyIntegral hr ht hπ,
    IsSmoothOfRelativeDimension.isSmooth (r-1) π,
    ⟨_,_,diagonalPolynomial_ne_zero r t,hπ⟩, diagonalHypersurface_isotrivial K ht hπ⟩

/-- The diagonal family is a smooth projective geometrically integral variety. -/
theorem diagonalFamily_variety (k : Type u) [Field k] [CharZero k] {r : ℕ} (hr : 2 ≤ r) :
    SmoothProjectiveVariety (diagonalFamily k r) := by
  letI : CharZero (RatFunc k) := charZero_of_injective_algebraMap (algebraMap k (RatFunc k)).injective
  haveI := diagonalFamily_smoothDimension k r
  exact ⟨IsSmoothOfRelativeDimension.isSmooth (r-1) _, diagonalFamily_projective k r,
    diagonalHypersurface_geometricallyIntegral (π := diagonalFamily k r) hr
      RatFunc.X_ne_zero (projectiveHypersurface_cutOutBy ..)⟩

end OrbifoldMordell
