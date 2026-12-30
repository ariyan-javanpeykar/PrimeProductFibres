import OrbifoldMordell.ProjectiveZeroScheme
import OrbifoldMordell.ProjectiveSpectrum
import OrbifoldMordell.JacobianCharts

namespace OrbifoldMordell
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u

/-- Equation (2.1) as a scheme over k(t), in d = r+1 homogeneous coordinates. -/
noncomputable abbrev diagonalFamily (k : Type u) [Field k] (r : ℕ) :=
  projectiveHypersurfaceMap (diagonalPolynomial (r+1) (RatFunc.X : RatFunc k))
    (diagonalPolynomial_homogeneous ..)

/-- The diagonal family is projective via its defining closed immersion. -/
theorem diagonalFamily_projective (k : Type u) [Field k] (r : ℕ) :
    ProjectiveOver (diagonalFamily k r) := by
  obtain ⟨i,hi,hπ,_⟩ := projectiveHypersurface_cutOutBy
    (diagonalPolynomial (r+1) (RatFunc.X : RatFunc k)) (diagonalPolynomial_homogeneous ..)
  exact ⟨r,i,hi,hπ⟩

/-- The smoothness and relative-dimension assertions for the constructed V_d. -/
theorem diagonalFamily_smoothDimension (k : Type u) [Field k] [CharZero k] (r : ℕ) :
    IsSmoothOfRelativeDimension (r-1) (diagonalFamily k r) := by
  letI : CharZero (RatFunc k) := charZero_of_injective_algebraMap (algebraMap k (RatFunc k)).injective
  exact diagonalHypersurface_smoothDimension _ r RatFunc.X RatFunc.X_ne_zero (projectiveHypersurface_cutOutBy ..)

/-- Proposition 2.2(ii) for the constructed projective scheme V_d at both
places of the same k(t), for every positive extension degree. -/
theorem diagonalFamily_localSpectrum (k : Type u) [Field k] [IsAlgClosed k]
    (r : ℕ) {e : ℕ} (he : 0 < e) :
    ((∃ P, P ≫ diagonalFamily k r = Spec.map (CommRingCat.ofHom (ramifiedRationalMap k he))) ↔
      1 < e.gcd (r+1)) ∧
    ((∃ P, P ≫ diagonalFamily k r = Spec.map (CommRingCat.ofHom (ramifiedInfinityMap k he))) ↔
      1 < e.gcd (r+1)) :=
  projectiveLocalSpectrum _ r (projectiveHypersurface_cutOutBy ..) he


/-- Index one for the completed schemes themselves when d = pq, together
with witnesses of closed-point degrees p and q at both places. -/
theorem diagonalFamily_primeClosedPoints (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (r : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hd : r+1 = p*q)
    (a : RatFunc k →+* LaurentSeries k)
    (ha : a ∈ ({ramifiedRationalMap k (by decide : 0 < 1), ramifiedInfinityMap k (by decide : 0 < 1)} : Set _)) :
    let ρ := Limits.pullback.snd (diagonalFamily k r) (Spec.map (CommRingCat.ofHom a))
    p ∈ closedDegrees ρ ∧ q ∈ closedDegrees ρ ∧
      (∀ n : ℕ, (∀ m ∈ closedDegrees ρ, n ∣ m) → n ∣ 1) :=
  projectivePrimeClosedPoints_bothPlaces _ r (projectiveHypersurface_cutOutBy ..) hp hq hpq hd a ha

end OrbifoldMordell
