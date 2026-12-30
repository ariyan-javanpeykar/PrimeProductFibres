import OrbifoldMordell.PrincipalParts

namespace OrbifoldMordell

universe u

open TopologicalSpace AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

/-- A proper irreducible closed subset of an irreducible curve is
a singleton. -/
theorem curve_irreducible_closed {X : Type*} [TopologicalSpace X] [T0Space X]
    [IrreducibleSpace X] (hd : topologicalKrullDim X = 1)
    (Z : Set X) (hi : IsIrreducible Z) (hc : IsClosed Z) (hp : Z ≠ Set.univ) :
    Z.Subsingleton := by
  let A : IrreducibleCloseds X := ⟨Z,hi,hc⟩
  let B : IrreducibleCloseds X := ⟨Set.univ,IrreducibleSpace.isIrreducible_univ X,isClosed_univ⟩
  have hm : IsMin A := (Order.krullDim_le_one_iff.mp hd.le A).resolve_right fun h =>
    hp (Set.eq_univ_of_univ_subset (h (show A ≤ B from Set.subset_univ Z)))
  have he (x : X) (hx : x ∈ Z) : closure {x} = Z := by
    let W : IrreducibleCloseds X := ⟨closure {x},isIrreducible_singleton.closure,isClosed_closure⟩
    have H : W ≤ A := closure_minimal (Set.singleton_subset_iff.mpr hx) hc
    exact Set.Subset.antisymm H (hm H)
  intro x hx y hy
  exact ((specializes_iff_closure_subset.mpr ((he y hy).trans (he x hx).symm).le).antisymm
    (specializes_iff_closure_subset.mpr ((he x hx).trans (he y hy).symm).le)).eq

/-- A proper closed subset of a Noetherian irreducible curve is finite. -/
theorem curve_closed_finite {X : Type*} [TopologicalSpace X] [T0Space X]
    [IrreducibleSpace X] [NoetherianSpace X] (hd : topologicalKrullDim X = 1)
    (Z : Set X) (hc : IsClosed Z) (hp : Z ≠ Set.univ) : Z.Finite := by
  classical
  let A : Closeds X := ⟨Z,hc⟩
  obtain ⟨s,hs,he⟩ := NoetherianSpace.exists_finset_irreducible A
  have H (U : Closeds X) (hu : U ∈ s) : (U : Set X).Finite := by
    have hsub : U ≤ A := he.symm ▸ (Finset.le_sup (f := id) hu)
    exact (curve_irreducible_closed hd _ (hs ⟨U,hu⟩) U.isClosed
      (fun h => hp (Set.eq_univ_of_univ_subset (h ▸ (show (U : Set X) ⊆ Z from hsub))))).finite
  change (A : Set X).Finite
  rw [he]
  clear hs he
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.sup_insert]
    exact (H a (Finset.mem_insert_self _ _)).union (ih fun b hb => H b (Finset.mem_insert_of_mem hb))

/-- The closed points on the given curve over its field of definition. -/
abbrev ClosedPlace (C : Scheme.{u}) := {x : C // IsClosed ({x} : Set C)}

section
variable {K : Type u} [Field K] {C : Scheme.{u}} [IsIntegral C] (π : C ⟶ Spec (.of K))

/-- The poles of a rational function are contained in the complement
of any nonempty open on which its generic germ is represented. -/
theorem finite_poles [IsProper π] (hd : topologicalKrullDim C = 1) (f : C.functionField) :
    {x : ClosedPlace C | f ∉ regularAt π x.val}.Finite := by
  haveI := noetherian_over_field π
  obtain ⟨U,hU,s,hs⟩ := C.presheaf.germ_exist (genericPoint C) f
  have H : ((U : Set C)ᶜ).Finite := by
    apply curve_closed_finite hd _ U.isOpen.isClosed_compl
    exact fun h => (show genericPoint C ∉ (U : Set C)ᶜ from fun h' => h' hU)
      (h.symm ▸ Set.mem_univ _)
  apply (H.preimage (f := fun x : ClosedPlace C => x.val) Subtype.val_injective.injOn).subset
  intro x hx hu
  apply hx
  rw [mem_regularAt]
  refine ⟨C.presheaf.germ U x.val hu s,?_⟩
  have H' := C.presheaf.germ_stalkSpecializes (U := U) (y := x.val) hu
    ((genericPoint_spec C).specializes (Set.mem_univ _))
  exact (congrArg (fun φ => (φ : Γ(C,U) ⟶ C.functionField).hom s) H').trans hs

end
end OrbifoldMordell
