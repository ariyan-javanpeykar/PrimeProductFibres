import OrbifoldMordell.GeometricLengths

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Classical

variable {K : Type u} [Field K] [CharZero K] {C X : Scheme.{u}}
    (π : C ⟶ Spec (.of K)) (f : X ⟶ C) [IsProper f]

include π in
/-- In characteristic zero, splitting components by algebraic closure
does not change the set of their generic lengths. -/
theorem geometric_fibre_degrees (c : C) :
    componentDegrees (geometricFibre f c) = componentDegrees (f.fiber c) := by
  haveI := residue_charZero π c
  haveI : IsProper (f.fiberToSpecResidueField c) :=
    MorphismProperty.pullback_snd (P := @IsProper) f _ inferInstance
  exact componentDegrees_scalar (K := C.residueField c) (AlgebraicClosure (C.residueField c)) (f.fiberToSpecResidueField c)

/-- The entire multiplicity conclusion of B for any proper flat
model of (2.3) whose pullbacks to the selected disks are regular.
This statement does not assert existence of such a model. -/
theorem prescribed_of_regular_disks [IsIntegral C] [IsSmooth π] [IsProper π] [Flat f]
    (hd : topologicalKrullDim C = 1) {D : Boundary C} {m p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hm : 0 < m) (hc : m.Coprime (p*q))
    {s : C.functionField} (hs : ExactZeros D m s) (h1 : s ≠ 1)
    (h : HasGenericFibre f (branchFamily p q s)) (hr : RegularAlongDisks π f) :
    prescribedFibres f D p ∧ (∀ x ∈ D.support, q ∈ componentDegrees (f.fiber x.val)) := by
  obtain ⟨hl,hg⟩ := model_geometric_multiplicities π f hd hp hq hpq hm hc hs h1 h hr
  refine ⟨⟨?_,hg⟩,?_⟩
  · intro x
    rw [← geometric_fibre_degrees π f]
    exact (hl x).1
  · intro x hx
    rw [← geometric_fibre_degrees π f]
    exact (hl x).2 hx

end OrbifoldMordell
