import OrbifoldMordell.HypersurfaceCharts
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

namespace OrbifoldMordell
open AlgebraicGeometry CategoryTheory MvPolynomial Algebra
open scoped AlgebraicGeometry
universe u

variable {F : Type u} [Field F] {ι : Type} [Fintype ι]

private abbrev equationRing (f : MvPolynomial ι F) := MvPolynomial ι F ⧸ Ideal.span {f}

private noncomputable def hypersurfacePresentation (f : MvPolynomial ι F) (i : ι) :
    PreSubmersivePresentation F (equationRing f) := by
  let J := Ideal.span {f}
  let q := Ideal.Quotient.mkₐ F J
  have heval : aeval (q ∘ X) = q := by ext; simp
  exact {
    vars := ι
    val := q ∘ X
    σ' := fun x => (Ideal.Quotient.mk_surjective x).choose
    aeval_val_σ' := fun x => by rw [heval]; exact (Ideal.Quotient.mk_surjective x).choose_spec
    algebra := inferInstanceAs (Algebra (MvPolynomial ι F) (equationRing f))
    algebraMap_eq := by rw [heval]; rfl
    rels := Unit
    relation := fun _ => f
    span_range_relation_eq_ker := by
      change Ideal.span (Set.range (fun _ : Unit => f)) = RingHom.ker (Ideal.Quotient.mk J)
      simp [J, Ideal.mk_ker]
    map := fun _ => i
    map_inj := fun _ _ _ => Subsingleton.elim _ _
    relations_finite := inferInstance }

omit [Fintype ι] in
private theorem hypersurfaceJacobian (f : MvPolynomial ι F) (i : ι) :
    (hypersurfacePresentation f i).jacobian = Ideal.Quotient.mk _ (pderiv i f) := by
  let P := hypersurfacePresentation f i
  letI : Fintype P.rels := inferInstanceAs (Fintype Unit)
  letI : DecidableEq P.rels := inferInstanceAs (DecidableEq Unit)
  letI : Subsingleton P.rels := inferInstanceAs (Subsingleton Unit)
  change P.jacobian = _
  rw [P.jacobian_eq_jacobiMatrix_det, Matrix.det_eq_elem_of_subsingleton _ (show P.rels from ()),
    P.jacobiMatrix_apply]
  rfl

/-- On the basic open where a partial derivative is invertible, a
hypersurface in affine n-space has a standard smooth presentation of
relative dimension n−1. -/
theorem derivativeOpen_standardSmooth (f : MvPolynomial ι F) (i : ι) :
    let A := equationRing f
    let s : A := Ideal.Quotient.mk _ (pderiv i f)
    IsStandardSmoothOfRelativeDimension (Fintype.card ι - 1) F (Localization.Away s) := by
  let P := hypersurfacePresentation f i
  let A := equationRing f
  let s : A := Ideal.Quotient.mk _ (pderiv i f)
  let B := Localization.Away s
  let Q := PreSubmersivePresentation.localizationAway B s
  haveI : P.toPresentation.IsFinite := ⟨inferInstanceAs (Finite ι), inferInstanceAs (Finite Unit)⟩
  haveI : Q.toPresentation.IsFinite := Presentation.localizationAway_isFinite ..
  have H : (Q.comp P).toPresentation.IsFinite := Presentation.comp_isFinite _ _
  let E : SubmersivePresentation F B := {
    toPreSubmersivePresentation := Q.comp P
    isFinite := H
    jacobian_isUnit := by
      rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
        PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def, hypersurfaceJacobian]
      exact (IsLocalization.Away.algebraMap_isUnit s).mul (IsLocalization.Away.algebraMap_isUnit s) }
  apply E.isStandardSmoothOfRelativeDimension
  change (Q.comp P).dimension = _
  rw [PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension]
  change Nat.card Unit - Nat.card Unit + (Nat.card ι - Nat.card Unit) = _
  simp [Nat.card_eq_fintype_card]


/-- Euler's identity and 1 + H = 0 show that the principal opens of the
partial derivatives cover the whole normalized diagonal chart. -/
theorem chartDerivatives_span [CharZero F] {d : ℕ} (hd : 0 < d) (c : ι → F) :
    let f := chartPolynomial d c
    let q := Ideal.Quotient.mk (Ideal.span {f})
    Ideal.span (Set.range (fun i => q (pderiv i f))) = ⊤ := by
  classical
  let H : MvPolynomial ι F := ∑ i, C (c i) * X i ^ d
  let f := chartPolynomial d c
  let q := Ideal.Quotient.mk (Ideal.span {f})
  let I := Ideal.span (Set.range (fun i => q (pderiv i f)))
  have hom : H.IsHomogeneous d :=
    IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X_pow _ _ _
  have hf : q (1+H) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by rfl))
  rw [q.map_add, q.map_one] at hf
  have hh : q H = -1 := by linear_combination hf
  have hp (i : ι) : pderiv i f = pderiv i H := by simp [f,chartPolynomial,H]
  have hsum : q (∑ i, X i * pderiv i H) ∈ I := by
    change q.toAddMonoidHom (∑ i, X i * pderiv i H) ∈ I
    rw [map_sum]
    apply I.sum_mem
    intro i _
    change q (X i * pderiv i H) ∈ I
    rw [q.map_mul, ← hp]
    exact I.mul_mem_left _ (Ideal.subset_span ⟨i,rfl⟩)
  rw [hom.sum_X_mul_pderiv, nsmul_eq_mul, q.map_mul, map_natCast q, hh, mul_neg, mul_one] at hsum
  change I = ⊤
  apply Ideal.eq_top_of_isUnit_mem _ (I.neg_mem_iff.mp hsum)
  exact_mod_cast ((isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hd.ne' : (d : F) ≠ 0)).map
    (algebraMap F (equationRing f)))

/-- The normalized affine chart is smooth in Mathlib's scheme sense, with
relative dimension the number of variables minus one. -/
theorem affineChart_relativeDimension [CharZero F] {d : ℕ} (hd : 0 < d) (c : ι → F) :
    IsSmoothOfRelativeDimension (Fintype.card ι - 1) (affineChartMap d c) := by
  let f := chartPolynomial d c
  let A := equationRing f
  let q := Ideal.Quotient.mk (Ideal.span {f})
  apply (HasRingHomProperty.Spec_iff (P := @IsSmoothOfRelativeDimension (Fintype.card ι - 1))).mpr
  refine ⟨Set.range (fun i => q (pderiv i f)),chartDerivatives_span hd c,?_⟩
  rintro _ ⟨i,rfl⟩
  let B := Localization.Away (q (pderiv i f))
  change RingHom.IsStandardSmoothOfRelativeDimension _ ((algebraMap A B).comp (algebraMap F A))
  rw [← IsScalarTower.algebraMap_eq F A B]
  unfold RingHom.IsStandardSmoothOfRelativeDimension
  have hAlg : (algebraMap F B).toAlgebra = (inferInstance : Algebra F B) := Algebra.algebra_ext _ _ fun _ => rfl
  rw [hAlg]
  exact derivativeOpen_standardSmooth f i


/-- The projective hypersurface (2.1) is smooth of relative dimension d−2
over its ground field, where d = r+1. -/
theorem diagonalHypersurface_smoothDimension [CharZero F] {V : Scheme.{u}}
    (π : V ⟶ Spec (.of F)) (r : ℕ) (t : F) (ht : t ≠ 0)
    (h : CutOutBy π r (r+1) (diagonalPolynomial _ t) (diagonalPolynomial_homogeneous _ _)) :
    IsSmoothOfRelativeDimension (r-1) π := by
  obtain ⟨i,_,_,charts⟩ := diagonalHypersurfaceCharts π r t ht h
  apply IsLocalAtSource.of_iSup_eq_top (P := @IsSmoothOfRelativeDimension (r-1))
    (fun j => i ⁻¹ᵁ variableOpen F j) (i.preimage_iSup_eq_top (projectiveChart_cover F _))
  intro j
  obtain ⟨E,hE⟩ := charts j
  rw [← MorphismProperty.cancel_left_of_respectsIso (@IsSmoothOfRelativeDimension (r-1)) E.hom, hE]
  have hcard : Fintype.card {k : Fin (r+1) // k ≠ j} = r := by
    rw [Fintype.card_subtype_compl (fun k : Fin (r+1) => k = j), Fintype.card_fin,
      Fintype.card_subtype_eq]
    omega
  simpa only [hcard] using affineChart_relativeDimension (Nat.succ_pos r)
    (fun k : {i : Fin (r+1) // i ≠ j} => t^k.val.val / t^j.val)

end OrbifoldMordell
