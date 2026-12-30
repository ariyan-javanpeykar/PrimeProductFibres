import OrbifoldMordell.MainStatements
import OrbifoldMordell.ChartSmoothness

/-! Standard affine charts on the projective space used in (2.1). -/
namespace OrbifoldMordell
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra
variable {F : Type*} [Field F] {d : ℕ}

private abbrev G (F : Type*) [Field F] (d : ℕ) := homogeneousSubmodule (Fin d) F

/-- The degree-zero subring of the homogeneous localization at xⱼ. -/
noncomputable abbrev VariableChartRing (F : Type*) [Field F] {d : ℕ} (j : Fin d) :=
  HomogeneousLocalization.Away (G F d) (X j)

private abbrev ratioVars {d : ℕ} (j : Fin d) := {i : Fin d // i ≠ j}

private noncomputable def chartVars (j : Fin d) (i : Fin d) : MvPolynomial (ratioVars j) F :=
  if h : i = j then 1 else X ⟨i,h⟩

/-- Dehomogenization in the j-th chart sets xⱼ to one. -/
noncomputable def dehomogenize (j : Fin d) :
    MvPolynomial (Fin d) F →+* MvPolynomial {i : Fin d // i ≠ j} F :=
  eval₂Hom C (chartVars j)

private noncomputable def chartLift (j : Fin d) :
    Localization.Away (X (R := F) j) →+* MvPolynomial (ratioVars j) F :=
  IsLocalization.Away.lift (X j) (g := dehomogenize j)
    (by simp [dehomogenize, chartVars])

private noncomputable def chartEval (j : Fin d) :
    VariableChartRing F j →+* MvPolynomial (ratioVars j) F :=
  (chartLift j).comp (algebraMap _ _)

private theorem chartEval_fraction (j : Fin d) (n : ℕ) (P : MvPolynomial (Fin d) F)
    (hP : P ∈ G F d (n • (1 : ℕ))) :
    chartEval j (HomogeneousLocalization.Away.mk (G F d) (isHomogeneous_X F j) n P hP) =
      dehomogenize j P := by
  change IsLocalization.lift _ (Localization.mk P _) = _
  rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  simp [dehomogenize, chartVars]

private noncomputable def chartConst (j : Fin d) : F →+* VariableChartRing F j :=
  (HomogeneousLocalization.fromZeroRingHom (G F d) (.powers (X j))).comp (algebraMap F (G F d 0))

private noncomputable def coordRatio (j : Fin d) (i : Fin d) : VariableChartRing F j :=
  HomogeneousLocalization.Away.mk (G F d) (isHomogeneous_X F j) 1 (X i)
    (by simpa using isHomogeneous_X F i)

private noncomputable def ratios (j : Fin d) :
    MvPolynomial (ratioVars j) F →+* VariableChartRing F j :=
  eval₂Hom (chartConst j) (fun i => coordRatio j i.val)

private theorem val_const (j : Fin d) (c : F) :
    (chartConst j c).val = algebraMap (MvPolynomial (Fin d) F) (Localization.Away (X (R := F) j)) (C c) := by
  change Localization.mk (C c) 1 = _
  exact Localization.mk_one_eq_algebraMap _

private theorem chartEval_const (j : Fin d) (c : F) :
    chartEval j (chartConst j c) = C c := by
  change chartLift j (chartConst j c).val = _
  rw [val_const]
  exact IsLocalization.Away.lift_eq _ _ _ |>.trans (eval₂Hom_C _ _ _)

private theorem val_ratio_mul (j i : Fin d) :
    (coordRatio (F := F) j i).val * algebraMap (MvPolynomial (Fin d) F) (Localization.Away (X (R := F) j)) (X j) =
      algebraMap (MvPolynomial (Fin d) F) (Localization.Away (X j)) (X i) := by
  simpa only [coordRatio, HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', pow_one]
    using IsLocalization.mk'_spec (Localization.Away (X (R := F) j)) (X i)
      (⟨X j, Submonoid.mem_powers _⟩ : Submonoid.powers (X (R := F) j))

private theorem chartEval_ratios (j : Fin d) :
    (chartEval (F := F) j).comp (ratios j) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simpa [ratios] using chartEval_const j c
  · intro i
    change chartEval j (ratios j (X i)) = X i
    rw [ratios, eval₂Hom_X', coordRatio, chartEval_fraction]
    simp [dehomogenize, chartVars, i.property]

private theorem eval_scale_homogeneous {R S : Type*} [CommRing R] [CommRing S]
    {ι : Type*} (ρ : R →+* S) (z : ι → S) (v : S) {n : ℕ} {P : MvPolynomial ι R}
    (hP : P.IsHomogeneous n) :
    eval₂Hom ρ (fun i => v * z i) P = v^n * eval₂Hom ρ z P := by
  classical
  conv_lhs => arg 2; rw [P.as_sum]
  conv_rhs => arg 2; arg 2; rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hn : m.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact hP (mem_support_iff.mp hm)
  simp only [eval₂Hom_monomial]
  simp only [mul_pow, Finsupp.prod_mul, Finsupp.prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hn, Finsupp.degree]
  ring

private theorem ratios_chartEval (j : Fin d) :
    (ratios (F := F) j).comp (chartEval j) = RingHom.id _ := by
  let L := Localization.Away (X (R := F) j)
  let l := algebraMap (MvPolynomial (Fin d) F) L
  let v := l (X j)
  let z (i : Fin d) := (coordRatio (F := F) j i).val
  let inc := algebraMap (VariableChartRing F j) L
  have H (i : Fin d) : z i * v = l (X i) := val_ratio_mul j i
  have hj : z j = 1 := by
    have hu : IsUnit v := IsLocalization.map_units L (⟨X j, Submonoid.mem_powers _⟩ :
      Submonoid.powers (X (R := F) j))
    exact hu.mul_left_inj.mp ((H j).trans (one_mul v).symm)
  have he : (inc.comp (ratios j)).comp (dehomogenize j) = eval₂Hom (l.comp C) z := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simpa only [RingHom.comp_apply, dehomogenize, eval₂Hom_C, ratios] using val_const j c
    · intro i
      simp only [RingHom.comp_apply, dehomogenize, eval₂Hom_X']
      by_cases h : i = j
      · subst i; simp [chartVars, hj]
      · simp [chartVars, h, ratios, z, inc]
        rfl
  have hl : eval₂Hom (l.comp C) (fun i => v * z i) = l := by
    apply MvPolynomial.ringHom_ext
    · intro c; exact eval₂Hom_C _ _ _
    · intro i
      rw [eval₂Hom_X', mul_comm, H]
  ext1 a
  obtain ⟨n,P,hP,rfl⟩ := HomogeneousLocalization.Away.mk_surjective (G F d) (isHomogeneous_X F j) a
  rw [RingHom.comp_apply, RingHom.id_apply, chartEval_fraction]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.eq_mk'_iff_mul_eq]
  have hPn : P.IsHomogeneous n := by simpa using hP
  have hh := eval_scale_homogeneous (l.comp C) z v hPn
  rw [hl, ← he] at hh
  change inc (ratios j (dehomogenize j P)) * l ((X j)^n) = l P
  rw [map_pow, mul_comm]
  exact hh.symm

/-- The j-th standard affine chart has polynomial coordinates xᵢ/xⱼ
for i ≠ j. The forward map is dehomogenization. -/
noncomputable def standardChartRingEquiv (F : Type*) [Field F] {d : ℕ} (j : Fin d) :
    VariableChartRing F j ≃+* MvPolynomial {i : Fin d // i ≠ j} F :=
  RingEquiv.ofRingHom (chartEval j) (ratios j) (chartEval_ratios j) (ratios_chartEval j)

theorem standardChartRingEquiv_fraction (j : Fin d) (n : ℕ) (P : MvPolynomial (Fin d) F)
    (hP : P.IsHomogeneous n) :
    standardChartRingEquiv F j (HomogeneousLocalization.Away.mk (G F d) (isHomogeneous_X F j)
      n P (by simpa using hP)) = dehomogenize j P :=
  chartEval_fraction ..

/-- The zero-degree fraction P/xⱼⁿ viewed as a regular function on D₊(xⱼ). -/
noncomputable def chartSection (j : Fin d) {n : ℕ} (P : MvPolynomial (Fin d) F)
    (hP : P.IsHomogeneous n) :=
  Proj.awayToSection (G F d) (X j) (HomogeneousLocalization.Away.mk
    (G F d) (isHomogeneous_X F j) n P (by simpa using hP))

/-- The same chart isomorphism for Mathlib's actual ring of sections on Proj. -/
noncomputable def projectiveChartSections (F : Type*) [Field F] {d : ℕ} (j : Fin d) :
    Γ(Proj (G F d), Proj.basicOpen (G F d) (X j)) ≃+* MvPolynomial {i : Fin d // i ≠ j} F :=
  (Proj.basicOpenIsoAway (G F d) (X j) (isHomogeneous_X F j) zero_lt_one).symm.commRingCatIsoToRingEquiv.trans
    (standardChartRingEquiv F j)

theorem projectiveChartSections_equation (j : Fin d) {n : ℕ} (P : MvPolynomial (Fin d) F)
    (hP : P.IsHomogeneous n) :
    projectiveChartSections F j (chartSection j P hP) = dehomogenize j P := by
  let e := Proj.basicOpenIsoAway (G F d) (X j) (isHomogeneous_X F j) zero_lt_one
  let a := HomogeneousLocalization.Away.mk (G F d) (isHomogeneous_X F j) n P (by simpa using hP)
  change standardChartRingEquiv F j (e.symm.commRingCatIsoToRingEquiv (e.hom a)) = _
  rw [show e.symm.commRingCatIsoToRingEquiv (e.hom a) = a from
    e.commRingCatIsoToRingEquiv.symm_apply_apply a]
  exact standardChartRingEquiv_fraction j n P hP

/-- The projective diagonal equation on D₊(xⱼ) becomes its normalized
affine chart polynomial times the invertible constant tʲ. -/
theorem dehomogenize_diagonal (t : F) (ht : t ≠ 0) (j : Fin d) :
    dehomogenize j (diagonalPolynomial d t) =
      C (t ^ j.val) * chartPolynomial d (fun i : {i : Fin d // i ≠ j} => t^i.val.val / t^j.val) := by
  classical
  unfold diagonalPolynomial chartPolynomial
  rw [map_sum, mul_add, mul_one, Finset.mul_sum]
  simp only [map_mul, map_pow, dehomogenize, eval₂Hom_C, eval₂Hom_X']
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i : Fin d => i = j)]
  apply congrArg₂ (· + ·)
  · simp [chartVars]
    rw [(default : {i : Fin d // i = j}).property]
    simp
  · apply Finset.sum_congr rfl
    intro i _
    have hc : C (t^j.val : F) * C (t^i.val.val / t^j.val) =
        (C (t^i.val.val) : MvPolynomial (ratioVars j) F) := by
      rw [← C_mul]
      congr 1
      field_simp
    simp only [map_pow] at hc
    simp only [chartVars, dif_neg i.property, ← mul_assoc, hc]


/-- The opens D₊(xⱼ) cover Proj. Killing all variables kills every
element of the irrelevant ideal. -/
theorem projectiveChart_cover (F : Type*) [Field F] (d : ℕ) :
    (⨆ j : Fin d, Proj.basicOpen (G F d) (X j)) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top
  let I := Ideal.span (Set.range (X : Fin d → MvPolynomial (Fin d) F))
  let q := Ideal.Quotient.mk I
  have H : q = (q.comp C).comp constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i
      have hi : q (X i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨_,rfl⟩)
      simp [hi]
  intro P hP
  have hp₀ := (HomogeneousIdeal.mem_irrelevant_iff (G F d) P).mp hP
  have hc : homogeneousComponent 0 P = 0 := by
    rw [← decomposition.decompose'_apply P 0]
    exact hp₀
  rw [homogeneousComponent_zero] at hc
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q P = 0
  conv_lhs => rw [H]
  change q (C (coeff 0 P)) = 0
  rw [hc, map_zero]

/-- Pulling a constant back from Spec F to the ambient affine chart
agrees with the usual coefficient map into its polynomial ring. -/
theorem projectiveChart_over (F : Type*) [Field F] (r : ℕ) (j : Fin (r+1)) :
    let U := Proj.basicOpen (G F (r+1)) (X j)
    let hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ (isHomogeneous_X F j) zero_lt_one
    Spec.map (CommRingCat.ofHom (projectiveChartSections F j).toRingHom) ≫
      hU.fromSpec ≫ projectiveSpaceMap F r = Spec.map (CommRingCat.ofHom C) := by
  let G' := G F (r+1)
  let U := Proj.basicOpen G' (X j)
  let hx := isHomogeneous_X F j
  let hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ hx zero_lt_one
  let a := Proj.awayToSection G' (X j)
  let g := Proj.awayι G' (X j) hx zero_lt_one
  have hfac : hU.fromSpec = Spec.map a ≫ g := by
    rw [← cancel_epi hU.isoSpec.hom]
    change U.toSpecΓ ≫ hU.fromSpec = U.toSpecΓ ≫ Spec.map a ≫ g
    rw [hU.toSpecΓ_fromSpec, ← Category.assoc]
    change U.ι = (Proj.basicOpenIsoSpec G' (X j) hx zero_lt_one).hom ≫
      (Proj.basicOpenIsoSpec G' (X j) hx zero_lt_one).inv ≫ U.ι
    simp
  change Spec.map _ ≫ hU.fromSpec ≫ _ = _
  rw [hfac, Category.assoc, projectiveSpaceMap, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  let e := Proj.basicOpenIsoAway G' (X j) hx zero_lt_one
  let b := chartConst j c
  change standardChartRingEquiv F j (e.symm.commRingCatIsoToRingEquiv (e.hom b)) = C c
  rw [show e.symm.commRingCatIsoToRingEquiv (e.hom b) = b from e.commRingCatIsoToRingEquiv.symm_apply_apply _]
  exact chartEval_const j c

end OrbifoldMordell
