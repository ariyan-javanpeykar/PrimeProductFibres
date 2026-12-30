import OrbifoldMordell.MainStatements
import Mathlib.AlgebraicGeometry.Modules.Presheaf
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Expand

namespace OrbifoldMordell
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Polynomial nonZeroDivisors
universe u

/-- Substitution t ↦ sᵈ on rational function fields. -/
noncomputable def powerBaseChange (k : Type u) [Field k] {d : ℕ} (hd : 0 < d) :
    RatFunc k →ₐ[k] RatFunc k :=
  RatFunc.mapAlgHom (Polynomial.expand k d) (by
    intro x hx
    apply mem_nonZeroDivisors_of_ne_zero
    exact (Polynomial.expand_ne_zero hd).mpr (nonZeroDivisors.ne_zero hx))

theorem powerBaseChange_X (k : Type u) [Field k] {d : ℕ} (hd : 0 < d) :
    powerBaseChange k hd RatFunc.X = (RatFunc.X : RatFunc k)^d := by
  unfold powerBaseChange
  rw [RatFunc.coe_mapAlgHom_eq_coe_map]
  simpa only [RatFunc.X, Polynomial.expand_X, map_one, div_one, map_pow] using
    (RatFunc.map_apply_div (Polynomial.expand k d)
      (fun ⦃_⦄ hx => mem_nonZeroDivisors_of_ne_zero
        ((Polynomial.expand_ne_zero hd).mpr (nonZeroDivisors.ne_zero hx)))
      Polynomial.X (1 : k[X]))

noncomputable abbrev additiveStructureSheaf (V : Scheme.{u}) : TopCat.Sheaf AddCommGrp.{u} V :=
  (sheafCompose _ (forget₂ RingCat AddCommGrp)).obj V.ringCatSheaf

noncomputable def structureCohomology (V : Scheme.{u}) (i : ℕ) : Type (u+1) :=
  let J := Opens.grothendieckTopology (V : Type u)
  @CategoryTheory.Sheaf.H.{u+1} _ _ J (additiveStructureSheaf V) _
    (HasExt.standard (CategoryTheory.Sheaf J AddCommGrp.{u})) i

def trivialCanonical {F : Type u} [Field F] {V : Scheme.{u}} [IsIntegral V]
    (π : V ⟶ Spec (.of F)) (n : ℕ) : Prop :=
  letI := functionScalars π
  ∃ (vol : AlternatingMap V.functionField (Ω[V.functionField⁄F]) V.functionField (Fin n)),
    vol ≠ 0 ∧ ∀ x : V, localCanonical vol x =
      Submodule.span (V.presheaf.stalk x) ({1} : Set V.functionField)

def geometricallySimplyConnected {F : Type u} [Field F] {V : Scheme.{u}}
    (π : V ⟶ Spec (.of F)) : Prop :=
  let b := Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure F)))
  ∀ (Y : Scheme.{u}) (g : Y ⟶ pullback π b), ConnectedSpace Y →
    IsFinite g → IsEtale g → Surjective g → IsIso g

/-- The properties of a Calabi–Yau used in the proof of 2.2(i), with
intermediate cohomology computed on the Zariski site. -/
def CalabiYau {F : Type u} [Field F] {V : Scheme.{u}} [IsIntegral V]
    (π : V ⟶ Spec (.of F)) (n : ℕ) : Prop :=
  SmoothProjectiveVariety π ∧ topologicalKrullDim V = n ∧ trivialCanonical π n ∧
  (∀ i : ℕ, 0 < i → i < n → Subsingleton (structureCohomology V i)) ∧
  geometricallySimplyConnected π

/-- Proposition 2.2(i) as an existence statement for the two projective
zero schemes, including an isomorphism over the specific field k(s). Here
r = d−1, so that the r+1 homogeneous coordinates are exactly those of (2.1). -/
def DiagonalCYStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (r : ℕ), 3 ≤ r →
    let d := r+1
    let πs := Spec.map (CommRingCat.ofHom (powerBaseChange k (Nat.succ_pos r)).toRingHom)
    let πk := Spec.map (CommRingCat.ofHom (algebraMap k (RatFunc k)))
    ∃ (V : Scheme.{u}) (_ : IsIntegral V) (π : V ⟶ Spec (.of (RatFunc k))),
      CutOutBy π r d (diagonalPolynomial d RatFunc.X) (diagonalPolynomial_homogeneous ..) ∧
      CalabiYau π (d-2) ∧
      ∃ (Z : Scheme.{u}) (ρ : Z ⟶ Spec (.of k)),
        CutOutBy ρ r d (diagonalPolynomial d 1) (diagonalPolynomial_homogeneous ..) ∧
        ∃ i : pullback π πs ≅ pullback ρ πk, i.hom ≫ pullback.snd ρ πk = pullback.snd π πs

end OrbifoldMordell
