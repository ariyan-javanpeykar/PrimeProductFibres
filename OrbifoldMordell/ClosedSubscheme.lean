import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.IdealSheaf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

namespace OrbifoldMordell
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The closed subscheme obtained by gluing Spec(Γ(U)/I(U)) on affine opens. -/
noncomputable abbrev zeroScheme := I.glueData.glued

/-- The quotient maps on the affine opens glue to the ambient morphism. -/
noncomputable def zeroSchemeι : zeroScheme I ⟶ X := by
  fapply Multicoequalizer.desc
  · exact fun U => I.glueDataObjι U ≫ U.1.ι
  rintro ⟨U,V⟩
  change pullback.fst _ _ ≫ I.glueDataObjι U ≫ U.1.ι =
    (I.glueDataT U V ≫ pullback.fst _ _) ≫ I.glueDataObjι V ≫ V.1.ι
  rw [Category.assoc, I.glueDataT_fst_assoc, Scheme.homOfLE_ι,
    ← Category.assoc, pullback.condition, Category.assoc, Scheme.homOfLE_ι]

@[reassoc] private theorem chart_zeroSchemeι (U : X.affineOpens) :
    I.glueData.ι U ≫ zeroSchemeι I = I.glueDataObjι U ≫ U.1.ι :=
  Multicoequalizer.π_desc _ _ _ _ _

private theorem chartRange (U : X.affineOpens) :
    Set.range (I.glueData.ι U).base = ((zeroSchemeι I ⁻¹ᵁ U.1) : Set (zeroScheme I)) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    change (zeroSchemeι I).base ((I.glueData.ι U).base y) ∈ U.1
    rw [← Scheme.comp_base_apply, chart_zeroSchemeι]
    exact ((I.glueDataObjι U).base y).property
  · intro hx
    obtain ⟨V,y,rfl⟩ := I.glueData.ι_jointly_surjective x
    change (zeroSchemeι I).base ((I.glueData.ι V).base y) ∈ U.1 at hx
    rw [← Scheme.comp_base_apply, chart_zeroSchemeι] at hx
    have hy : y ∈ Set.range (I.glueData.f V U).base := by
      change y ∈ Set.range (pullback.fst (I.glueDataObjι V)
        (X.homOfLE (U := V.1 ⊓ U.1) inf_le_left)).base
      rw [Scheme.Pullback.range_fst]
      refine ⟨⟨((I.glueDataObjι V).base y).val, ((I.glueDataObjι V).base y).property, hx⟩,?_⟩
      apply Subtype.ext
      exact X.homOfLE_apply _ _
    obtain ⟨z,hz⟩ := hy
    refine ⟨(I.glueData.f U V).base ((I.glueData.t V U).base z),?_⟩
    rw [← hz, ← Scheme.comp_base_apply, ← Scheme.comp_base_apply, ← Scheme.comp_base_apply,
      I.glueData.glue_condition]

/-- Over each affine open, the glued scheme is its prescribed quotient
scheme, compatibly with the projection to the ambient open. -/
theorem zeroScheme_chart (U : X.affineOpens) :
    ∃ E : I.glueDataObj U ≅ (zeroSchemeι I ⁻¹ᵁ U.1).toScheme,
      E.hom ≫ (zeroSchemeι I ∣_ U.1) = I.glueDataObjι U := by
  let V := zeroSchemeι I ⁻¹ᵁ U.1
  have hr : Set.range (I.glueData.ι U).base = Set.range V.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact chartRange I U
  let E := IsOpenImmersion.isoOfRangeEq _ _ hr
  refine ⟨E,?_⟩
  rw [← cancel_mono U.1.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
    IsOpenImmersion.isoOfRangeEq_hom_fac, chart_zeroSchemeι]

theorem zeroScheme_isClosedImmersion : IsClosedImmersion (zeroSchemeι I) := by
  apply (IsLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion)
    (fun U : X.affineOpens => U.1) (iSup_affineOpens_eq_top X)).mpr
  intro U
  obtain ⟨E,hE⟩ := zeroScheme_chart I U
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion E.hom, hE]
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U)))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  dsimp only [Scheme.IdealSheafData.glueDataObjι]
  infer_instance


/-- The kernel sheaf of the glued closed immersion is the ideal sheaf
used in its construction, including its nonreduced structure. -/
theorem zeroScheme_ker : (zeroSchemeι I).ker = I := by
  let f := zeroSchemeι I
  haveI : IsClosedImmersion f := zeroScheme_isClosedImmersion I
  apply Scheme.IdealSheafData.ext
  funext U
  change f.ker.ideal U = I.ideal U
  rw [Scheme.Hom.ker_apply]
  obtain ⟨E,hE⟩ := zeroScheme_chart I U
  let V := f ⁻¹ᵁ U.1
  have hcomp : U.1.topIso.hom ≫ f.app U.1 ≫ V.topIso.inv ≫ Scheme.Γ.map E.hom.op =
      (I.glueDataObjι U).appTop := by
    have H := congrArg (fun g => Scheme.Γ.map g.op) hE
    change Scheme.Γ.map ((f ∣_ U.1).op ≫ E.hom.op) = _ at H
    rw [Functor.map_comp, Γ_map_morphismRestrict] at H
    simpa only [Category.assoc] using H
  ext x
  let y := U.1.topIso.inv x
  have hy : U.1.topIso.hom y = x := U.1.topIso.commRingCatIsoToRingEquiv.apply_symm_apply x
  have hc : (V.topIso.inv ≫ Scheme.Γ.map E.hom.op) (f.app U.1 x) =
      (I.glueDataObjι U).appTop y := by
    rw [← hcomp]
    change _ = (V.topIso.inv ≫ Scheme.Γ.map E.hom.op) (f.app U.1 (U.1.topIso.hom y))
    rw [hy]
  have hk := I.ker_glueDataObjι_appTop U
  have hmem : (I.glueDataObjι U).appTop y = 0 ↔ U.1.topIso.hom y ∈ I.ideal U :=
    SetLike.ext_iff.mp hk y
  change f.app U.1 x = 0 ↔ _
  rw [← hy, ← hmem, hy, ← hc]
  exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1).symm

end OrbifoldMordell
