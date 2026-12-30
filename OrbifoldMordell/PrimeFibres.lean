import OrbifoldMordell.MainStatements
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial

namespace OrbifoldMordell
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A point of the projective line in the chart xⱼ ≠ 0, evaluated over a
field extension of the constants. The denominator is mapped to a unit. -/
noncomputable def lineChartPoint {k L : Type u} [Field k] [Field L] [Algebra k L]
    (x : Fin 2 → L) (j : Fin 2) (hj : x j ≠ 0) : Spec (.of L) ⟶ projectiveSpace k 1 :=
  let G := MvPolynomial.homogeneousSubmodule (Fin 2) k
  let Xj := MvPolynomial.X (R := k) j
  let ev := MvPolynomial.eval₂Hom (algebraMap k L) x
  let loc : Localization.Away Xj →+* L := IsLocalization.Away.lift Xj (g := ev)
    (by simpa [ev, Xj] using (isUnit_iff_ne_zero.mpr hj))
  let chart := loc.comp (algebraMap (HomogeneousLocalization.Away G Xj) (Localization.Away Xj))
  Spec.map (CommRingCat.ofHom chart) ≫ Proj.awayι G Xj (MvPolynomial.isHomogeneous_X _ j) zero_lt_one

/-- Remark 2.3 at [0:1] and [1:0]. The generic point of the line is
[t:1]. Local lengths are computed on the actual fibres of each model. -/
def PrimeFibresStatement : Prop :=
  ∀ (p q : ℕ), p.Prime → q.Prime → p < q →
    let d := p*q
    let η := lineChartPoint (k := ℂ) ![(RatFunc.X : RatFunc ℂ), 1] 1 (by simp)
    let zero := (lineChartPoint (k := ℂ) ![(0 : ℂ),1] 1 (by simp)).base (IsLocalRing.closedPoint ℂ)
    let infinity := (lineChartPoint (k := ℂ) ![(1 : ℂ),0] 0 (by simp)).base (IsLocalRing.closedPoint ℂ)
    ∀ (M : Scheme.{0}) (f : M ⟶ projectiveSpace ℂ 1), RegularScheme M → IsIntegral M →
      ProjectiveOver (f ≫ projectiveSpaceMap ℂ 1) →
      (∃ h : d-1+1 = d,
        let P := MvPolynomial.rename (finCongr h.symm) (diagonalPolynomial d (RatFunc.X : RatFunc ℂ))
        ∃ hP : P.IsHomogeneous d, CutOutBy (pullback.snd f η) (d-1) d P hP) →
      ∀ c ∈ ({zero, infinity} : Set (projectiveSpace ℂ 1)),
        let A := componentDegrees (f.fiber c)
        IsLeast A p ∧ q ∈ A ∧ ∀ a, (∀ n ∈ A, a ∣ n) → a ∣ 1

end OrbifoldMordell
