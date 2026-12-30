import OrbifoldMordell.ProjectiveProper

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

variable {K : Type u} [Field K] [NumberField K] {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of K)) (D : Boundary C) {g p q : ℕ}

/-- Choose s once. Every smooth projective geometrically integral model
with generic fibre (2.3) has all four generic-fibre properties of B and
all the prescribed multiplicities. This does not provide a model. -/
theorem projective_model_consequences (hC : CurveHypotheses π D g)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    letI := functionScalars π
    ∀ B : ℕ, ∃ m ≥ B, 0 < m ∧ m.Coprime (p*q) ∧
      ∃ s : C.functionField, ExactZeros D m s ∧ s ∉ (algebraMap K C.functionField).range ∧
        ∀ (X : Scheme.{u}) (f : X ⟶ C), SmoothProjectiveVariety (f ≫ π) →
          HasGenericFibre f (branchFamily p q s) →
          IsProper f ∧ Flat f ∧ Surjective f ∧
          (let ρ := pullback.snd f (C.fromSpecStalk (genericPoint C))
           GeometricallyIntegral ρ ∧ IsSmooth ρ ∧ DegreeHypersurface ρ (p*q-1) (p*q) ∧
             IsotrivialGeneric (K := K) ρ) ∧
          prescribedFibres f D p ∧ (∀ x ∈ D.support, q ∈ componentDegrees (f.fiber x.val)) := by
  letI := functionScalars π
  intro B
  obtain ⟨m,hB,hm,hc,s,hs,hn,H⟩ := branch_model_consequences π D hC hp hq hpq B
  refine ⟨m,hB,hm,hc,s,hs,hn,?_⟩
  haveI := hC.1
  intro X f hX hi
  have hpr := model_proper π f hX.2.1
  exact ⟨hpr,H X f hpr hX hi⟩

end OrbifoldMordell
