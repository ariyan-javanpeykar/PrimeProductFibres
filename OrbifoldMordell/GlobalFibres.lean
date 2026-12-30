import OrbifoldMordell.FlatGeneric

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Classical

variable {K : Type u} [Field K] {C X : Scheme.{u}} [IsIntegral C]
    {π : C ⟶ Spec (.of K)} {x : ClosedPlace C} {k : Type u} [Field k]
    {ι : C.residueField x.val →+* k}

/-- Identification of the generic fibre, including its structure morphism. -/
def HasGenericFibre (f : X ⟶ C) {V : Scheme.{u}} (ρ : V ⟶ Spec (.of C.functionField)) : Prop :=
  let η := C.fromSpecStalk (genericPoint C)
  ∃ i : pullback f η ≅ V, i.hom ≫ ρ = pullback.snd f η

namespace CurveExpansion
variable (A : CurveExpansion π x ι) (f : X ⟶ C)

theorem closed_fibre_degrees :
    let b := Spec.map (CommRingCat.ofHom ι)
    let o := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k))
    componentDegrees (pullback (pullback.snd f A.disk) o) =
      componentDegrees (pullback (f.fiberToSpecResidueField x.val) b) := by
  obtain ⟨i,_⟩ := iterated_fibre_iso f A.disk _ _ _ A.disk_closed
  exact componentDegrees_iso i

/-- The generic fibre of the base change to the disk is the base
change of the generic fibre along the Taylor embedding. -/
theorem generic_fibre_iso {V : Scheme.{u}} {ρ : V ⟶ Spec (.of C.functionField)}
    (h : HasGenericFibre f ρ) :
    let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
    let b := Spec.map (CommRingCat.ofHom A.fieldMap)
    ∃ i : pullback (pullback.snd f A.disk) η ≅ pullback ρ b,
      i.hom ≫ pullback.snd ρ b = pullback.snd (pullback.snd f A.disk) η := by
  intro η b
  obtain ⟨i,hi⟩ := iterated_fibre_iso f A.disk _ _ _ A.disk_generic
  obtain ⟨e,he⟩ := h
  obtain ⟨j,hj⟩ := pullback_over_iso _ ρ b e he
  exact ⟨i ≪≫ j,by rw [Iso.trans_hom,Category.assoc,hj]; exact hi⟩

/-- At every closed place the geometric component lengths can be
computed on the disk, provided its total space is regular. -/
theorem geometric_multiplicities [CharZero K] [IsSmooth π] [IsProper π]
    [CharZero k] [IsAlgClosed k] [IsProper f] [Flat f]
    (hd : topologicalKrullDim C = 1) {D : Boundary C} {m p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hm : 0 < m) (hc : m.Coprime (p*q))
    {s : C.functionField} (hs : ExactZeros D m s) (h1 : s ≠ 1)
    (h : HasGenericFibre f (branchFamily p q s))
    (hr : RegularScheme (pullback f A.disk)) :
    let Y := pullback (f.fiberToSpecResidueField x.val) (Spec.map (CommRingCat.ofHom ι))
    IsLeast (componentDegrees Y) (if x ∈ D.support then p else 1) ∧
      (x ∈ D.support → q ∈ componentDegrees Y) ∧
      ∀ a : ℕ, (∀ n ∈ componentDegrees Y, a ∣ n) → a ∣ 1 := by
  intro Y
  let ψ := pullback.snd f A.disk
  haveI : IsProper ψ := MorphismProperty.pullback_snd (P := @IsProper) f _ inferInstance
  haveI : Flat ψ := MorphismProperty.pullback_snd (P := @Flat) f _ inferInstance
  obtain ⟨e,he⟩ := A.generic_fibre_iso f h
  letI : CharZero (LaurentSeries k) :=
    charZero_of_injective_algebraMap (algebraMap k (LaurentSeries k)).injective
  haveI := branchFamily_extension_integral hp hq hs.1 h1 A.fieldMap
  haveI := integral_of_iso e.symm
  haveI := integral_of_flat_regular ψ (HahnSeries.ofPowerSeries ℤ k)
    HahnSeries.ofPowerSeries_injective hr inferInstance
  dsimp only [Y]
  rw [← A.closed_fibre_degrees f]
  split_ifs with hx
  · obtain ⟨hmin,hq',hg⟩ := marked_model_components ψ hr hp hq hpq hs.1 h1 A.fieldMap
      hm hc (A.marked_order hs hx) e he
    exact ⟨hmin,fun _ => hq',hg⟩
  · have hmin := away_model_minimum ψ hr hp hq hpq hs.1 h1 A.fieldMap
      (A.away_order hd hs hx) e he
    exact ⟨hmin,fun H => (hx H).elim,fun _ ha => ha 1 hmin.1⟩

end CurveExpansion
end OrbifoldMordell
