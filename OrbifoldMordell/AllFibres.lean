import OrbifoldMordell.BranchPlaces

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Classical

theorem integral_component_one (V : Scheme.{u}) [IsIntegral V] : 1 ∈ componentDegrees V := by
  have he : Module.length V.functionField V.functionField = (1 : ℕ) := by
    rw [Nat.cast_one]
    exact Module.length_eq_one _ _
  exact ⟨⟨genericPoint V,genericPoint_of_finite_stalk _ (he ▸ ENat.coe_ne_top 1)⟩,he⟩

variable {K : Type u} [Field K] {C X : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of K)) (f : X ⟶ C)

theorem closed_or_generic (hd : topologicalKrullDim C = 1) (x : C) :
    IsClosed ({x} : Set C) ∨ x = genericPoint C := by
  by_cases h : closure ({x} : Set C) = Set.univ
  · exact Or.inr ((genericPoint_spec C).eq h).symm
  have hs := curve_irreducible_closed hd _ isIrreducible_singleton.closure isClosed_closure h
  left
  rw [← closure_eq_iff_isClosed]
  exact Set.Subset.antisymm (fun y hy => hs hy (subset_closure (Set.mem_singleton x))) subset_closure

include π in
/-- The actual geometric generic fibre of a model of (2.3) is integral. -/
theorem geometric_generic_integral [CharZero K] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {s : C.functionField} (hs : s ≠ 0) (h1 : s ≠ 1)
    (h : HasGenericFibre f (branchFamily p q s)) : IsIntegral (geometricFibre f (genericPoint C)) := by
  let x := genericPoint C
  let κ := C.residueField x
  haveI : CharZero κ := residue_charZero π x
  let a := algebraMap κ (AlgebraicClosure κ)
  let b : C.functionField →+* AlgebraicClosure κ := a.comp (C.residue x).hom
  let u := Spec.map (CommRingCat.ofHom a)
  let v := Spec.map (CommRingCat.ofHom b)
  have he : u ≫ C.fromSpecResidueField x = v ≫ C.fromSpecStalk x := by
    rw [Scheme.fromSpecResidueField,← Category.assoc,← Spec.map_comp]; rfl
  obtain ⟨i,_⟩ := iterated_fibre_iso f _ _ _ _ he
  obtain ⟨j,hj⟩ := h
  obtain ⟨e,_⟩ := pullback_over_iso _ _ v j hj
  haveI := branchFamily_extension_integral hp hq hs h1 b
  exact integral_of_iso (i ≪≫ e).symm

/-- At each closed place it suffices to have a single expansion
for which the base change of the total space is regular. -/
def RegularAlongDisks : Prop :=
  ∀ x : ClosedPlace C, let κ := C.residueField x.val
    ∃ A : CurveExpansion π x (algebraMap κ (AlgebraicClosure κ)), RegularScheme (pullback f A.disk)

/-- Conditional comparison for a global model. The geometric gcd
assertion includes the generic point. The minimum here is still over
an algebraic closure of the residue field. -/
theorem model_geometric_multiplicities [CharZero K] [IsSmooth π] [IsProper π]
    [IsProper f] [Flat f] (hd : topologicalKrullDim C = 1)
    {D : Boundary C} {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hm : 0 < m) (hc : m.Coprime (p*q))
    {s : C.functionField} (hs : ExactZeros D m s) (h1 : s ≠ 1)
    (h : HasGenericFibre f (branchFamily p q s)) (hr : RegularAlongDisks π f) :
    (∀ x : ClosedPlace C, IsLeast (componentDegrees (geometricFibre f x.val))
        (if x ∈ D.support then p else 1) ∧
        (x ∈ D.support → q ∈ componentDegrees (geometricFibre f x.val))) ∧
    ∀ (c : C) (a : ℕ), (∀ n ∈ componentDegrees (geometricFibre f c), a ∣ n) → a ∣ 1 := by
  have H (x : ClosedPlace C) :
      IsLeast (componentDegrees (geometricFibre f x.val)) (if x ∈ D.support then p else 1) ∧
        (x ∈ D.support → q ∈ componentDegrees (geometricFibre f x.val)) ∧
        ∀ a : ℕ, (∀ n ∈ componentDegrees (geometricFibre f x.val), a ∣ n) → a ∣ 1 := by
    haveI := residue_charZero π x.val
    obtain ⟨A,hA⟩ := hr x
    exact A.geometric_multiplicities f hd hp hq hpq hm hc hs h1 h hA
  refine ⟨fun x => ⟨(H x).1,(H x).2.1⟩,?_⟩
  intro c a ha
  rcases closed_or_generic hd c with hcl | rfl
  · exact (H ⟨c,hcl⟩).2.2 a ha
  · haveI := geometric_generic_integral π f hp hq hs.1 h1 h
    exact ha 1 (integral_component_one _)

end OrbifoldMordell
