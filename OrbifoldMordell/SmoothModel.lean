import OrbifoldMordell.DiskRegular

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped AlgebraicGeometry

open private OrbifoldMordell.stalk_noetherian from OrbifoldMordell.FibreLengths

open private OrbifoldMordell.noetherian_disk from OrbifoldMordell.DiskRegular

variable {K : Type u} [Field K] [CharZero K] {C X : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of K)) (f : X ⟶ C) [IsProper π] [IsProper f]

/-- Pullbacks of a regular model with smooth generic fibre to the
geometric disks are regular. At special points the map is flat with
field closed fibre. At other points use smoothness over Laurent series. -/
theorem regular_along_disks [IsSmooth π] (hd : topologicalKrullDim C = 1)
    (hr : RegularScheme X) {V : Scheme.{u}} {ρ : V ⟶ Spec (.of C.functionField)}
    (h : HasGenericFibre f ρ) (hs : IsSmooth ρ) : RegularAlongDisks π f := by
  intro x κ
  haveI : CharZero κ := residue_charZero π x.val
  let k := AlgebraicClosure κ
  obtain ⟨A⟩ := curve_expansion π hd x (algebraMap κ k)
  refine ⟨A,?_⟩
  let ψ := pullback.snd f A.disk
  let p := pullback.fst f A.disk
  haveI : IsProper ψ := MorphismProperty.pullback_snd (P := @IsProper) f _ inferInstance
  haveI := OrbifoldMordell.noetherian_disk ψ
  intro y
  by_cases hy : ψ.base y = closedPoint (PowerSeries k)
  · haveI := A.disk_flat hd
    haveI : Flat p := inferInstanceAs (Flat (pullback.fst f A.disk))
    haveI := OrbifoldMordell.stalk_noetherian _ y
    haveI := (hr (p.base y)).1
    haveI : CharZero (ResidueField (X.presheaf.stalk (p.base y))) :=
      residue_charZero (f ≫ π) _
    have hm := map_maximal_of_rigid _ (A.disk_fibre_rigid f y hy)
    exact ⟨inferInstance,regular_flat_ascent _ (Flat.stalkMap p y) hm (hr (p.base y)).2⟩
  · obtain ⟨e,he⟩ := A.generic_fibre_iso f h
    apply regular_on_punctured_disk ψ _ y hy
    rw [← he,MorphismProperty.cancel_left_of_respectsIso @IsSmooth e.hom]
    haveI := isSmooth_isStableUnderBaseChange.{u}
    exact MorphismProperty.pullback_snd (P := @IsSmooth) ρ _ hs

/-- B(ii) for every proper flat regular model with generic fibre
(2.3). No choice of disk, local identification, regularity after base
change or invariance of lengths is required as an input. -/
theorem prescribed_of_regular_model [IsSmooth π] [Flat f] (hd : topologicalKrullDim C = 1)
    (hr : RegularScheme X) {D : Boundary C} {m p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hm : 0 < m) (hc : m.Coprime (p*q))
    {s : C.functionField} (hs : ExactZeros D m s) (h1 : s ≠ 1)
    (h : HasGenericFibre f (branchFamily p q s)) :
    prescribedFibres f D p ∧ (∀ x ∈ D.support, q ∈ componentDegrees (f.fiber x.val)) := by
  letI := functionScalars π
  haveI : CharZero C.functionField :=
    charZero_of_injective_algebraMap (algebraMap K C.functionField).injective
  have hsm := (branchFamily_generic K hp hq hs.1 h1).2.1
  exact prescribed_of_regular_disks π f hd hp hq hpq hm hc hs h1 h
    (regular_along_disks π f hd hr h hsm)

/-- The multiplicities of any smooth proper flat total-space model
of (2.3), over the original number field. -/
theorem prescribed_of_smooth_model [IsSmooth π] [Flat f] (hd : topologicalKrullDim C = 1)
    (hsm : IsSmooth (f ≫ π)) {D : Boundary C} {m p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hm : 0 < m) (hc : m.Coprime (p*q))
    {s : C.functionField} (hs : ExactZeros D m s) (h1 : s ≠ 1)
    (h : HasGenericFibre f (branchFamily p q s)) :
    prescribedFibres f D p ∧ (∀ x ∈ D.support, q ∈ componentDegrees (f.fiber x.val)) :=
  prescribed_of_regular_model π f hd (regular_of_smooth (f ≫ π)) hp hq hpq hm hc hs h1 h

end OrbifoldMordell
