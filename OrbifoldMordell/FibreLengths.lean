import OrbifoldMordell.LocalModel
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.HopkinsLevitzki

namespace OrbifoldMordell
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u

/-- Finite-type schemes over fields are Noetherian. -/
theorem noetherian_over_field {k : Type u} [Field k] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (.of k)) [LocallyOfFiniteType π] [QuasiCompact π] :
    AlgebraicGeometry.IsNoetherian Y := by
  haveI := QuasiCompact.compactSpace_of_compactSpace π
  haveI : IsLocallyNoetherian Y := ⟨by
    intro V
    let U : (Spec (.of k)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
    have h : V.val ≤ π ⁻¹ᵁ U.val := by simp [U]
    letI : Algebra Γ(Spec (.of k), U.val) Γ(Y, V.val) := (π.appLE U.val V.val h).hom.toAlgebra
    haveI : Algebra.FiniteType Γ(Spec (.of k), U.val) Γ(Y, V.val) :=
      LocallyOfFiniteType.finiteType_of_affine_subset (f := π) U V h
    haveI := IsLocallyNoetherian.component_noetherian U
    exact Algebra.FiniteType.isNoetherianRing Γ(Spec (.of k), U.val) _⟩
  exact {}

private theorem stalk_noetherian (Y : Scheme.{u}) [IsLocallyNoetherian Y] (x : Y) :
    IsNoetherianRing (Y.presheaf.stalk x) := by
  let U := (Y.affineOpenCover.map x).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange _
  have hx : x ∈ U := Y.affineOpenCover.covers x
  letI := (Y.presheaf.germ U x hx).hom.toAlgebra
  haveI := hU.isLocalization_stalk ⟨x,hx⟩
  exact IsLocalization.isNoetherianRing (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
    (Y.presheaf.stalk x) (IsLocallyNoetherian.component_noetherian ⟨U,hU⟩)

/-- The stalk at a component generic point has a singleton prime spectrum.
A generalization would give an irreducible closed set strictly larger than
the component. -/
theorem genericStalk_dimension_zero (Y : Scheme.{u}) (x : genericPoints Y) :
    Ring.KrullDimLE 0 (Y.presheaf.stalk x.val) := by
  let R := Y.presheaf.stalk x.val
  let f := Y.fromSpecStalk x.val
  have eqx (p : PrimeSpectrum R) : f.base p = x.val := by
    have H : f.base p ∈ Set.range f.base := ⟨p,rfl⟩
    rw [show Set.range f.base = _ from Y.range_fromSpecStalk] at H
    change f.base p ⤳ x.val at H
    have H' := x.property.2 (isIrreducible_singleton (x := f.base p)).closure H.closure_subset
    exact (H.antisymm (specializes_iff_closure_subset.mpr H')).eq
  apply Ring.krullDimLE_zero_iff.mpr
  intro I hI
  have e : (⟨I,hI⟩ : PrimeSpectrum R) = IsLocalRing.closedPoint R :=
    f.isEmbedding.injective ((eqx _).trans (eqx _).symm)
  exact (IsLocalRing.isMaximal_iff R).mpr (congrArg PrimeSpectrum.asIdeal e)

/-- Actual scheme-theoretic multiplicities at generic points of locally
Noetherian fibres are finite positive lengths. -/
theorem componentLength_finite_positive (Y : Scheme.{u}) [IsLocallyNoetherian Y]
    (x : genericPoints Y) : ∃ n : ℕ, 0 < n ∧ componentLength Y x = n := by
  let R := Y.presheaf.stalk x.val
  haveI : IsNoetherianRing R := stalk_noetherian Y x.val
  haveI : IsArtinianRing R := isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr
    ⟨inferInstance, genericStalk_dimension_zero Y x⟩
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Module.length_ne_top (R := R) (M := R))
  refine ⟨n, ?_, hn.symm⟩
  have H := Module.length_pos (R := R) (M := R)
  rw [← hn] at H
  exact_mod_cast H

/-- Every nonempty finite-type fibre over a field has a finite nonempty
set of positive component multiplicities, with an attained minimum. -/
theorem fibreMultiplicity_minimum {k : Type u} [Field k] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (.of k)) [LocallyOfFiniteType π] [QuasiCompact π] [Nonempty Y] :
    (componentDegrees Y).Finite ∧ ∃ n : ℕ, 0 < n ∧ IsLeast (componentDegrees Y) n := by
  classical
  haveI := noetherian_over_field π
  haveI : Finite (genericPoints Y) := genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let deg (x : genericPoints Y) := (componentLength_finite_positive Y x).choose
  have hdeg (x : genericPoints Y) := (componentLength_finite_positive Y x).choose_spec
  have eq : componentDegrees Y = Set.range deg := by
    ext n
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x, Nat.cast_injective (R := ℕ∞) ((hdeg x).2.symm.trans hx)⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x,(hdeg x).2⟩
  let y := Classical.choice (inferInstance : Nonempty Y)
  let x := genericPoints.ofComponent (⟨_, irreducibleComponent_mem_irreducibleComponents y⟩)
  let A := (Set.finite_range deg).toFinset
  have hx : deg x ∈ A := (Set.finite_range deg).mem_toFinset.mpr ⟨x,rfl⟩
  have hA := A.isLeast_min' ⟨_,hx⟩
  rw [eq]
  have hmin : IsLeast (Set.range deg) (A.min' ⟨_,hx⟩) := by simpa [A] using hA
  obtain ⟨i,hi⟩ := hmin.1
  exact ⟨Set.finite_range _, _, hi ▸ (hdeg i).1, hmin⟩

/-- The special fibre in Lemma 2.1 always has a positive minimum and
finitely many distinct multiplicities. Properness supplies a point over the
closed point of the base even when no rational point has been given. -/
theorem specialFibre_minimum {k : Type u} [Field k] {M : Scheme.{u}} [Nonempty M]
    (π : M ⟶ Spec (.of (PowerSeries k))) [IsProper π] :
    let b := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k))
    (componentDegrees (Limits.pullback π b)).Finite ∧
      ∃ n : ℕ, 0 < n ∧ IsLeast (componentDegrees (Limits.pullback π b)) n := by
  let b := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k))
  haveI : IsLocalHom (PowerSeries.constantCoeff k) :=
    ⟨fun _ h => PowerSeries.isUnit_iff_constantCoeff.mpr h⟩
  let x := Classical.choice (inferInstance : Nonempty M)
  have hc := (IsLocalRing.specializes_closedPoint (π.base x)).mem_closed π.isClosedMap.isClosed_range
    (Set.mem_range_self x)
  have hb : (IsLocalRing.closedPoint k) ∈ Set.range (Limits.pullback.snd π b).base := by
    rw [Scheme.Pullback.range_snd]
    change b.base (IsLocalRing.closedPoint k) ∈ Set.range π.base
    rw [show b.base (IsLocalRing.closedPoint k) = IsLocalRing.closedPoint (PowerSeries k)
      from Spec_closedPoint]
    exact hc
  obtain ⟨z,_⟩ := hb
  haveI : Nonempty ↑(Limits.pullback π b : Scheme.{u}) := ⟨z⟩
  haveI : IsProper (Limits.pullback.snd π b) := MorphismProperty.pullback_snd _ _ inferInstance
  exact fibreMultiplicity_minimum (Limits.pullback.snd π b)

end OrbifoldMordell
