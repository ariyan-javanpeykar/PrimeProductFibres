import OrbifoldMordell.LocalModel
import OrbifoldMordell.Density
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.NumberTheory.NumberField.Basic

namespace OrbifoldMordell

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable abbrev projectiveSpace (K : Type u) [Field K] (r : ℕ) :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (r+1)) K)

noncomputable def projectiveSpaceMap (K : Type u) [Field K] (r : ℕ) :
    projectiveSpace K r ⟶ Spec (.of K) :=
  let G := MvPolynomial.homogeneousSubmodule (Fin (r+1)) K
  Proj.toSpecZero G ≫ Spec.map (CommRingCat.ofHom (algebraMap K (G 0)))

def ProjectiveOver {K : Type u} [Field K] {X : Scheme.{u}} (π : X ⟶ Spec (.of K)) : Prop :=
  ∃ (r : ℕ) (i : X ⟶ projectiveSpace K r), IsClosedImmersion i ∧ i ≫ projectiveSpaceMap K r = π

variable {K : Type u} [Field K] {X : Scheme.{u}}

def SmoothProjectiveVariety (π : X ⟶ Spec (.of K)) : Prop :=
  IsSmooth π ∧ ProjectiveOver π ∧ GeometricallyIntegral π

/-- Scalar structure at the generic point induced by the structure map. -/
noncomputable def functionScalars (π : X ⟶ Spec (.of K)) [IrreducibleSpace X] :
    Algebra K X.functionField :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) (by trivial)).hom.toAlgebra

section Canonical
variable [IsIntegral X]

/-- At x the image of the canonical lattice inside a chosen rational
trivialization of top forms. The local generators are wedges of differentials
of germs of regular functions. -/
noncomputable def localCanonical [Algebra K X.functionField] {n : ℕ}
    (vol : AlternatingMap X.functionField (Ω[X.functionField⁄K]) X.functionField (Fin n)) (x : X) :
    Submodule (X.presheaf.stalk x) X.functionField :=
  let R := X.presheaf.stalk x
  Submodule.span R (Set.range (fun b : Fin n → R =>
    vol (fun i => KaehlerDifferential.D K X.functionField (algebraMap R X.functionField (b i)))))

/-- Global m-canonical coefficients inside the function field. This
description applies to smooth integral varieties, where the canonical
sheaf is a line bundle. Membership is regularity at every stalk. -/
def pluricanonical [Algebra K X.functionField] {n : ℕ}
    (vol : AlternatingMap X.functionField (Ω[X.functionField⁄K]) X.functionField (Fin n)) (m : ℕ) :
    Set X.functionField :=
  {z | ∀ x : X, z ∈ (localCanonical vol x)^m}

/-- A smooth projective n-fold of positive dimension is of general type
if a pluricanonical system has n algebraically independent section ratios. -/
def PositiveGeneralType (π : X ⟶ Spec (.of K)) : Prop :=
  letI := functionScalars π
  ∃ (n m : ℕ), 0 < n ∧ 0 < m ∧ topologicalKrullDim X = n ∧
    ∃ (vol : AlternatingMap X.functionField (Ω[X.functionField⁄K]) X.functionField (Fin n)),
    vol ≠ 0 ∧ ∃ z ∈ pluricanonical vol m, z ≠ 0 ∧
      ∃ s : Fin n → X.functionField, (∀ i, s i ∈ pluricanonical vol m) ∧
        AlgebraicIndependent K (fun i => s i / z)

/-- For a smooth proper curve g = dim H⁰(C, Ω¹). -/
def HasGenus (π : X ⟶ Spec (.of K)) (g : ℕ) : Prop :=
  letI := functionScalars π
  ∃ (vol : AlternatingMap X.functionField (Ω[X.functionField⁄K]) X.functionField (Fin 1)),
    vol ≠ 0 ∧ Module.finrank K (Submodule.span K (pluricanonical vol 1)) = g
end Canonical

/-- A dominant rational map over K is represented on a dense open by a
dominant K-morphism. -/
def DominatesRationally {Y : Scheme.{u}} (π : X ⟶ Spec (.of K)) (ρ : Y ⟶ Spec (.of K)) : Prop :=
  ∃ (U : X.Opens), Dense (U : Set X) ∧ ∃ f : U.toScheme ⟶ Y,
    IsDominant f ∧ f ≫ ρ = U.ι ≫ π

/-- Weak specialness over the algebraic closure, with the finite étale
cover and the rational map quantified independently. -/
def WeaklySpecial (π : X ⟶ Spec (.of K)) : Prop :=
  let b := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  let Xbar := pullback π b
  ∀ (Y : Scheme.{u}) (g : Y ⟶ Xbar), IsFinite g → IsEtale g → Surjective g →
    ∀ (Z : Scheme.{u}) [IsIntegral Z] (ρ : Z ⟶ Spec (.of (AlgebraicClosure K))),
      SmoothProjectiveVariety ρ → PositiveGeneralType ρ →
        ¬ DominatesRationally (g ≫ pullback.snd π b) ρ

/-- Density is tested on X_L, using rational sections of X_L → Spec L. -/
def PotentiallyDense (π : X ⟶ Spec (.of K)) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L),
    let b := Spec.map (CommRingCat.ofHom (algebraMap K L))
    Dense (Set.range (sectionPoint (π := pullback.snd π b)))

/-- Conjecture 1.1 as a proposition that can be negated. -/
def WeaklySpecialConjecture : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (X : Scheme.{u}) (π : X ⟶ Spec (.of K)),
    SmoothProjectiveVariety π → WeaklySpecial π → PotentiallyDense π

end OrbifoldMordell
