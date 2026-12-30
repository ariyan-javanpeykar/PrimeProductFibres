import OrbifoldMordell.ProjectiveCharts
import OrbifoldMordell.ChartPoints

namespace OrbifoldMordell
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped AlgebraicGeometry
universe u

private theorem closed_app_surjective {V W : Scheme.{u}} (i : V ⟶ W) [IsClosedImmersion i]
    (U : W.Opens) (hU : IsAffineOpen U) : Function.Surjective (i.app U) := by
  letI : IsAffine U.toScheme := hU
  haveI : IsClosedImmersion (i ∣_ U) := IsLocalAtTarget.restrict ‹IsClosedImmersion i› U
  have H := (IsClosedImmersion.isAffine_surjective_of_isAffine (i ∣_ U)).2
  let e := W.presheaf.mapIso (eqToIso U.isOpenEmbedding_obj_top.symm).op
  let e' := V.presheaf.mapIso (eqToIso (i ⁻¹ᵁ U).isOpenEmbedding_obj_top).op
  have HH : Function.Surjective (e.hom ≫ i.app U ≫ e'.hom) := by
    have hcomp : Scheme.Γ.map (i ∣_ U).op = e.hom ≫ i.app U ≫ e'.hom := Γ_map_morphismRestrict i U
    rw [← hcomp]
    exact H
  intro z
  obtain ⟨v,hv⟩ := HH (e'.hom z)
  exact ⟨e.hom v, (ConcreteCategory.bijective_of_isIso e'.hom).1 hv⟩

/-- On an affine open of the target the source of a closed immersion has
the quotient of its sections by the kernel as coordinate ring. The resulting
isomorphism commutes with the map to the ambient scheme. -/
private theorem quotient_chart {V W : Scheme.{u}} (i : V ⟶ W) [IsClosedImmersion i]
    (U : W.Opens) (hU : IsAffineOpen U) {A : Type u} [CommRing A] (e : Γ(W,U) ≃+* A)
    (J : Ideal A) (hJ : J = (i.ker.ideal ⟨U,hU⟩).map e.toRingHom) :
    ∃ iso : Spec (.of (A ⧸ J)) ≅ (i ⁻¹ᵁ U).toScheme,
      iso.hom ≫ (i ⁻¹ᵁ U).ι ≫ i =
        Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk J).comp e.toRingHom)) ≫ hU.fromSpec := by
  let f := (i.app U).hom
  let e₁ := RingHom.quotientKerEquivOfSurjective (f := f) (closed_app_surjective i U hU)
  let e₂ := Ideal.quotientEquiv (RingHom.ker f) J e (by simpa [f] using hJ)
  let E := e₁.symm.trans e₂
  have H (b : Γ(W,U)) : E (f b) = Ideal.Quotient.mk J (e b) := by
    have Hb : e₁ (Ideal.Quotient.mk (RingHom.ker f) b) = f b := rfl
    change e₂ (e₁.symm (f b)) = _
    rw [← Hb, e₁.symm_apply_apply]
    rfl
  let hV := hU.preimage i
  refine ⟨Scheme.Spec.mapIso E.toCommRingCatIso.op ≪≫ hV.isoSpec.symm, ?_⟩
  change (Spec.map (CommRingCat.ofHom E.toRingHom) ≫ hV.isoSpec.inv) ≫ _ ≫ _ = _
  rw [Category.assoc, ← Category.assoc hV.isoSpec.inv, IsAffineOpen.isoSpec_inv_ι,
    ← IsAffineOpen.Spec_map_appLE_fromSpec i hU hV le_rfl, ← Spec.map_comp_assoc]
  congr 2
  ext b
  simpa [Scheme.Hom.appLE] using H b


attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable abbrev variableOpen (F : Type u) [Field F] {r : ℕ} (j : Fin (r+1)) :
    (projectiveSpace F r).Opens := Proj.basicOpen (homogeneousSubmodule (Fin (r+1)) F) (X j)

/-- For a closed subscheme cut out by (2.1), the inverse images of the
standard projective opens are the normalized affine hypersurfaces over F. -/
theorem diagonalHypersurfaceCharts {F : Type u} [Field F] {V : Scheme.{u}}
    (π : V ⟶ Spec (.of F)) (r : ℕ) (t : F) (ht : t ≠ 0)
    (h : CutOutBy π r (r+1) (diagonalPolynomial _ t) (diagonalPolynomial_homogeneous _ _)) :
    ∃ (i : V ⟶ projectiveSpace F r), IsClosedImmersion i ∧
      i ≫ projectiveSpaceMap F r = π ∧ ∀ j : Fin (r+1),
        ∃ E : _ ≅ (i ⁻¹ᵁ variableOpen F j).toScheme,
          E.hom ≫ (i ⁻¹ᵁ variableOpen F j).ι ≫ π = diagonalChartMap (r+1) t j := by
  obtain ⟨i,hi,hπ,hker⟩ := h
  letI : IsClosedImmersion i := hi
  refine ⟨i,hi,hπ,?_⟩
  intro j
  let U := variableOpen F j
  let hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ (isHomogeneous_X F j) zero_lt_one
  let e := projectiveChartSections F j
  let f := chartPolynomial (r+1) (fun k : {i : Fin (r+1) // i ≠ j} => t^k.val.val / t^j.val)
  let J := Ideal.span {f}
  have hJ : J = (i.ker.ideal ⟨U,hU⟩).map e.toRingHom := by
    rw [hker j, Ideal.map_span, Set.image_singleton]
    change J = Ideal.span {projectiveChartSections F j (chartSection j _ (diagonalPolynomial_homogeneous (r+1) t))}
    rw [projectiveChartSections_equation, dehomogenize_diagonal t ht,
      Ideal.span_singleton_mul_left_unit ((isUnit_iff_ne_zero.mpr (pow_ne_zero _ ht)).map C)]
  obtain ⟨E,hE⟩ := quotient_chart i U hU e J hJ
  refine ⟨E,?_⟩
  rw [← hπ, ← Category.assoc _ i, ← Category.assoc, hE, Category.assoc]
  change Spec.map (CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, projectiveChart_over, ← Spec.map_comp]
  rfl


/-- A field-valued point of the projective hypersurface exists exactly when
the homogeneous coordinates have a nontrivial solution over that field. -/
theorem diagonalHypersurfacePoint_iff {F L : Type u} [Field F] [Field L] (a : F →+* L)
    {V : Scheme.{u}} (π : V ⟶ Spec (.of F)) (r : ℕ) (t : F) (ht : t ≠ 0)
    (h : CutOutBy π r (r+1) (diagonalPolynomial _ t) (diagonalPolynomial_homogeneous _ _)) :
    (∃ P : Spec (.of L) ⟶ V, P ≫ π = Spec.map (CommRingCat.ofHom a)) ↔
      (diagonalLocus (r+1) (a t)).Nonempty := by
  rw [← hasChartPoint_iff a _ _ ht]
  obtain ⟨i,_,_,charts⟩ := diagonalHypersurfaceCharts π r t ht h
  constructor
  · rintro ⟨P,hP⟩
    let x := i.base (P.base (IsLocalRing.closedPoint L))
    have hx : x ∈ ⨆ j : Fin (r+1), variableOpen F j := by
      rw [show (⨆ j : Fin (r+1), variableOpen F j) = ⊤ from projectiveChart_cover F _]
      trivial
    obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    let U := i ⁻¹ᵁ variableOpen F j
    have hsub : Set.range P.base ⊆ Set.range U.ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨v,rfl⟩
      rw [Subsingleton.elim (α := PrimeSpectrum L) v (IsLocalRing.closedPoint L)]
      exact hj
    let g := IsOpenImmersion.lift U.ι P hsub
    obtain ⟨E,hE⟩ := charts j
    refine ⟨j, g ≫ E.inv, ?_⟩
    rw [← hE, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
      IsOpenImmersion.lift_fac, hP]
  · rintro ⟨j,Q,hQ⟩
    obtain ⟨E,hE⟩ := charts j
    exact ⟨Q ≫ E.hom ≫ (i ⁻¹ᵁ variableOpen F j).ι, by simpa only [Category.assoc,hE] using hQ⟩

end OrbifoldMordell
