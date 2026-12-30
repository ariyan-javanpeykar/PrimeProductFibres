import OrbifoldMordell.ProjectiveValuation

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
variable (F : Type u) [Field F] (r : ℕ)

theorem projectiveSpace_compact : CompactSpace (projectiveSpace F r) := by
  rw [← isCompact_univ_iff]
  have h : (Set.univ : Set (projectiveSpace F r)) =
      ⋃ i : Fin (r+1), (variableOpen F i : Set (projectiveSpace F r)) := by
    rw [← TopologicalSpace.Opens.coe_iSup,
      show (⨆ i : Fin (r+1), variableOpen F i) = ⊤ from projectiveChart_cover F _]
    rfl
  rw [h]
  exact isCompact_iUnion fun i => (ChartTest.affineOpen F i).2.isCompact

theorem projectiveSpace_finiteType : LocallyOfFiniteType (projectiveSpaceMap F r) := by
  apply IsLocalAtSource.of_iSup_eq_top (P := @LocallyOfFiniteType)
    (fun j : Fin (r+1) => variableOpen F j) (projectiveChart_cover F _)
  intro j
  let U := variableOpen F j
  let hu : IsAffineOpen U := (ChartTest.affineOpen F j).2
  let E := Scheme.Spec.mapIso (projectiveChartSections F j).toCommRingCatIso.op ≪≫ hu.isoSpec.symm
  have H : E.hom ≫ U.ι ≫ projectiveSpaceMap F r =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := {i : Fin (r+1) // i ≠ j}) (R := F))) := by
    rw [Iso.trans_hom,Category.assoc]
    exact projectiveChart_over F r j
  rw [← MorphismProperty.cancel_left_of_respectsIso @LocallyOfFiniteType E.hom,H]
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact algebraMap_finiteType_iff_algebra_finiteType.mpr
    (Algebra.FiniteType.mvPolynomial F {i : Fin (r+1) // i ≠ j})

/-- Properness of projective space over the given field. Valuations
of arbitrary rank are allowed in the valuative criterion. -/
theorem projectiveSpace_proper : IsProper (projectiveSpaceMap F r) := by
  haveI : QuasiCompact (projectiveSpaceMap F r) :=
    (quasiCompact_over_affine_iff _).mpr (projectiveSpace_compact F r)
  haveI := projectiveSpace_finiteType F r
  haveI : IsSeparated (projectiveSpaceMap F r) := by unfold projectiveSpaceMap; infer_instance
  haveI : UniversallyClosed (projectiveSpaceMap F r) := by
    apply UniversallyClosed.of_valuativeCriterion
    intro S
    obtain ⟨g,hg,hg'⟩ := ChartTest.projective_lift S.i₁ S.i₂ S.commSq.w
    exact ⟨⟨⟨g,hg,hg'⟩⟩⟩
  exact {}

variable {F}

theorem projective_over_proper {X : Scheme.{u}} {π : X ⟶ Spec (.of F)}
    (h : ProjectiveOver π) : IsProper π := by
  obtain ⟨r,i,hi,rfl⟩ := h
  haveI := projectiveSpace_proper F r
  infer_instance

theorem model_proper {C X : Scheme.{u}} (π : C ⟶ Spec (.of F)) [IsSeparated π]
    (f : X ⟶ C) (h : ProjectiveOver (f ≫ π)) : IsProper f := by
  haveI := projective_over_proper h
  exact IsProper.of_comp_of_isSeparated f π

end OrbifoldMordell
