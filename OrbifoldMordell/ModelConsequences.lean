import OrbifoldMordell.ModelGeneric

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

variable {K : Type u} [Field K] [NumberField K] {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of K)) (D : Boundary C) {g p q : ℕ}

/-- The parameter and all ensuing generic and multiplicity properties.
The implication for global models only requires properness, the smooth
projective variety condition and the generic-fibre identification.
It does not give existence, connectedness, weak specialness or finiteness. -/
theorem branch_model_consequences (hC : CurveHypotheses π D g)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    letI := functionScalars π
    ∀ B : ℕ, ∃ m ≥ B, 0 < m ∧ m.Coprime (p*q) ∧
      ∃ s : C.functionField, ExactZeros D m s ∧ s ∉ (algebraMap K C.functionField).range ∧
        ∀ (X : Scheme.{u}) (f : X ⟶ C), IsProper f → SmoothProjectiveVariety (f ≫ π) →
          HasGenericFibre f (branchFamily p q s) →
          Flat f ∧ Surjective f ∧
          (let ρ := pullback.snd f (C.fromSpecStalk (genericPoint C))
           GeometricallyIntegral ρ ∧ IsSmooth ρ ∧ DegreeHypersurface ρ (p*q-1) (p*q) ∧
             IsotrivialGeneric (K := K) ρ) ∧
          prescribedFibres f D p ∧ (∀ x ∈ D.support, q ∈ componentDegrees (f.fiber x.val)) := by
  letI := functionScalars π
  intro B
  obtain ⟨m,hB,hm,hc,s,hs,hn,hprop⟩ := exists_branchFamily π D hC hp hq B
  refine ⟨m,hB,hm,hc,s,hs,hn,?_⟩
  have h1 : s ≠ 1 := fun e => hn ⟨1,(map_one _).trans e.symm⟩
  obtain ⟨hpr,hsm,_,hd,_⟩ := hC
  intro X f hf hX h
  obtain ⟨hsmX,_,hgeom⟩ := hX
  haveI := irreducible_of_geometric hgeom
  haveI := reduced_of_regular (regular_of_smooth (f ≫ π))
  haveI := isIntegral_of_irreducibleSpace_of_isReduced X
  haveI := irreducible_of_geometric hprop.1
  have hg := meets_generic f h
  haveI := flat_of_dominant_curve π f hd hg
  refine ⟨inferInstance,surjective_of_generic f hg,?_,
    prescribed_of_smooth_model π f hd hsmX hp hq hpq hm hc hs h1 h⟩
  obtain ⟨i,hi⟩ := h
  exact generic_properties_iso (K := K) i hi hprop

end OrbifoldMordell
