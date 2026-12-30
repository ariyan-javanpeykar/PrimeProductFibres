import OrbifoldMordell.FlatModel

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

variable {F K : Type u} [Field F] [Field K] {V W : Scheme.{u}}
    {ρ : V ⟶ Spec (.of F)} {ψ : W ⟶ Spec (.of F)}

private theorem ker_iso_aux {Z : Scheme.{u}} (i : W ≅ V) (j : V ⟶ Z) :
    (i.hom ≫ j).ker = j.ker := by
  have h := Scheme.Hom.le_ker_comp i.inv (i.hom ≫ j)
  rw [Iso.inv_hom_id_assoc] at h
  exact h.antisymm (Scheme.Hom.le_ker_comp i.hom j)

attribute [local instance] MvPolynomial.gradedAlgebra

theorem cutOutBy_iso (i : W ≅ V) (he : i.hom ≫ ρ = ψ) {r d : ℕ}
    {P : MvPolynomial (Fin (r+1)) F} {hP : P.IsHomogeneous d} (h : CutOutBy ρ r d P hP) :
    CutOutBy ψ r d P hP := by
  obtain ⟨j,hj,hρ,hP'⟩ := h
  have hi : IsClosedImmersion (i.hom ≫ j) :=
    (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion i.hom j).mpr hj
  refine ⟨i.hom ≫ j,hi,(Category.assoc _ _ _).trans ((congrArg (i.hom ≫ ·) hρ).trans he),?_⟩
  intro j0
  let U := variableOpen F j0
  have hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.isHomogeneous_X F j0) zero_lt_one
  change (i.hom ≫ j).ker.ideal ⟨U,hU⟩ = _
  rw [ker_iso_aux]
  exact hP' j0

/-- Transport the generic conditions as a conjunction over the function
field, using the given isomorphism as an isomorphism over the base. -/
theorem generic_properties_iso [Algebra K F] (i : W ≅ V) (he : i.hom ≫ ρ = ψ)
    {r d : ℕ} (h : GeometricallyIntegral ρ ∧ IsSmooth ρ ∧ DegreeHypersurface ρ r d ∧
        IsotrivialGeneric (K := K) ρ) :
    GeometricallyIntegral ψ ∧ IsSmooth ψ ∧ DegreeHypersurface ψ r d ∧
      IsotrivialGeneric (K := K) ψ := by
  obtain ⟨hi,hs,⟨P,hP,hne,hcut⟩,ht⟩ := h
  refine ⟨?_,?_,⟨P,hP,hne,cutOutBy_iso i he hcut⟩,?_⟩
  · obtain ⟨e,_⟩ := pullback_over_iso ψ ρ
      (Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure F)))) i he
    unfold GeometricallyIntegral at hi
    exact @integral_of_iso _ _ e.symm hi
  · rw [← he,MorphismProperty.cancel_left_of_respectsIso @IsSmooth i.hom]
    exact hs
  · obtain ⟨K',kf,kal,kfd,E,ef,ke,k'e,fe,tk,tf,fd,Z,σ,j,hj⟩ := ht
    let b := Spec.map (CommRingCat.ofHom (algebraMap F E))
    obtain ⟨e,he'⟩ := pullback_over_iso ψ ρ b i he
    exact ⟨K',kf,kal,kfd,E,ef,ke,k'e,fe,tk,tf,fd,Z,σ,e ≪≫ j,
      by rw [Iso.trans_hom,Category.assoc,hj];exact he'⟩

/-- Geometric integrality implies irreducibility over the original
field, by surjectivity of scalar extension. -/
theorem irreducible_of_geometric (h : GeometricallyIntegral ρ) : IrreducibleSpace V := by
  let L := AlgebraicClosure F
  let b := Spec.map (CommRingCat.ofHom (algebraMap F L))
  let Y := pullback ρ b
  let p := pullback.fst ρ b
  haveI : IsIntegral Y := h
  have hs : Function.Surjective p.base := by
    intro x
    change x ∈ Set.range p.base
    rw [Scheme.Pullback.range_fst]
    exact ⟨(⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum L),Subsingleton.elim (α := PrimeSpectrum F) _ _⟩
  have H := (IrreducibleSpace.isIrreducible_univ Y).image _ p.continuous.continuousOn
  rw [Set.image_univ,Set.range_eq_univ.mpr hs] at H
  exact (irreducibleSpace_def _).mpr H

end OrbifoldMordell
