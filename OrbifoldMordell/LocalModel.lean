import OrbifoldMordell.Pullback
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.Algebra.Module.SpanRank
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace OrbifoldMordell

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

/-- Each stalk is a Noetherian regular local ring. -/
def RegularScheme (X : Scheme) : Prop :=
  ∀ x : X, let R := X.presheaf.stalk x
           IsNoetherianRing R ∧ ringKrullDim R = (IsLocalRing.maximalIdeal R).spanFinrank

/-- Residue degree for the field structure induced by the given structure morphism. -/
noncomputable def residueDegree {K : Type u} [Field K] {V : Scheme.{u}}
    (π : V ⟶ Spec (.of K)) (x : V) : ℕ :=
  letI := (Spec.preimage (V.fromSpecResidueField x ≫ π)).hom.toAlgebra
  Module.finrank K (V.residueField x)

/-- Degrees of closed points over the ground field. -/
def closedDegrees {K : Type u} [Field K] {V : Scheme.{u}} (π : V ⟶ Spec (.of K)) : Set ℕ :=
  {e | ∃ x : V, IsClosed ({x} : Set V) ∧ residueDegree π x = e}

/-- Cyclic base change t = uᵉ of the field-valued point functor. -/
def localDegrees {k : Type u} [Field k] {V : Scheme.{u}}
    (π : V ⟶ Spec (.of (LaurentSeries k))) : Set ℕ :=
  {e | ∃ he : 0 < e, ∃ P : Spec (.of (LaurentSeries k)) ⟶ V,
        P ≫ π = Spec.map (CommRingCat.ofHom (ramify k he))}

/-- Length of the local ring of the scheme-theoretic fibre at a generic point
of a component. The value in ℕ∞ retains the distinction between zero and infinity. -/
noncomputable def componentLength (Y : Scheme) (x : genericPoints Y) : ℕ∞ :=
  let R := Y.presheaf.stalk x.val
  Module.length R R

def componentDegrees (Y : Scheme) : Set ℕ :=
  {n | ∃ x : genericPoints Y, componentLength Y x = n}

/-- Over the algebraic closure, the variety remains integral. -/
def GeometricallyIntegral {K : Type u} [Field K] {V : Scheme.{u}}
    (π : V ⟶ Spec (.of K)) : Prop :=
  IsIntegral (pullback π (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))))

/-- Geometric statement of Lemma 2.1, with V presented as the generic fibre of
its model. Equality of gcds is expressed by equality of their sets of divisors.
The proof is localIndex in OrbifoldMordell.LocalIndex. -/
def LocalIndexStatement (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] : Prop :=
  ∀ (M : Scheme.{u}) (π : M ⟶ Spec (.of (PowerSeries k))),
    let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
    let V := pullback π η
    let Vπ : V ⟶ _ := pullback.snd π η
    let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
    IsIntegral M → RegularScheme M → IsProper π → Flat π →
    GeometricallyIntegral Vπ → IsSmooth Vπ →
      (∃ n, IsLeast (componentDegrees Y) n ∧ IsLeast (localDegrees Vπ) n) ∧
      (∀ a, (∀ n ∈ componentDegrees Y, a ∣ n) ↔ ∀ n ∈ closedDegrees Vπ, a ∣ n)

end OrbifoldMordell
