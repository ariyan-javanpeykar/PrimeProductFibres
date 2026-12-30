import OrbifoldMordell.DiagonalIsomorphism
import OrbifoldMordell.DiagonalScheme
import OrbifoldMordell.CalabiYau

/-! The Fermat isomorphism of Proposition 2.2(i) and the finite-extension
isotriviality of diagonal hypersurfaces with arbitrary nonzero parameter. -/

namespace OrbifoldMordell

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u

variable {F K E : Type u} [Field F] [Field K] [Field E] {V Z : Scheme.{u}}
    {π : V ⟶ Spec (.of F)} {ρ : Z ⟶ Spec (.of K)} {r : ℕ} {t : F}

/-- The projective Fermat hypersurface with r+1 homogeneous coordinates. -/
noncomputable abbrev fermatFamily (K : Type u) [Field K] (r : ℕ) :=
  projectiveHypersurfaceMap (diagonalPolynomial (r+1) (1 : K))
    (diagonalPolynomial_homogeneous ..)

/-- If t acquires a nonzero (r+1)-st root, the specified diagonal and
Fermat hypersurfaces are isomorphic after base change, over Spec E. -/
theorem diagonal_fermatIso
    (hπ : CutOutBy π r (r+1) (diagonalPolynomial _ t) (diagonalPolynomial_homogeneous ..))
    (hρ : CutOutBy ρ r (r+1) (diagonalPolynomial _ 1) (diagonalPolynomial_homogeneous ..))
    (a : F →+* E) (b : K →+* E) {s : E} (hs : s ≠ 0) (he : s^(r+1) = a t) :
    let l := Spec.map (CommRingCat.ofHom a)
    let m := Spec.map (CommRingCat.ofHom b)
    ∃ i : pullback π l ≅ pullback ρ m, i.hom ≫ pullback.snd ρ m = pullback.snd π l := by
  obtain ⟨D⟩ := ChartTest.presentation_of_cutOutBy hπ
  obtain ⟨D'⟩ := ChartTest.presentation_of_cutOutBy hρ
  exact (ChartTest.baseChangeAtlas D a).scaleIso (ChartTest.baseChangeAtlas D' b)
    (by rw [map_one, one_mul, he]) hs

/-- The projective isomorphism in Proposition 2.2(i), for precisely the
extension t ↦ s^(r+1) and the Fermat hypersurface defined over k. -/
theorem diagonalFamily_fermatIso (k : Type u) [Field k] (r : ℕ) :
    let l := Spec.map (CommRingCat.ofHom (powerBaseChange k (Nat.succ_pos r)).toRingHom)
    let m := Spec.map (CommRingCat.ofHom (algebraMap k (RatFunc k)))
    ∃ i : pullback (diagonalFamily k r) l ≅ pullback (fermatFamily k r) m,
      i.hom ≫ pullback.snd (fermatFamily k r) m = pullback.snd (diagonalFamily k r) l :=
  diagonal_fermatIso (π := diagonalFamily k r) (ρ := fermatFamily k r)
    (r := r) (t := RatFunc.X) (projectiveHypersurface_cutOutBy ..)
    (projectiveHypersurface_cutOutBy ..) (powerBaseChange k (Nat.succ_pos r)).toRingHom
    (algebraMap k (RatFunc k)) RatFunc.X_ne_zero (powerBaseChange_X k _).symm

end OrbifoldMordell

namespace OrbifoldMordell

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u

variable {F K : Type u} [Field F] [Field K] [Algebra K F] {V : Scheme.{u}}
    {π : V ⟶ Spec (.of F)} {r : ℕ} {t : F}

/-- The diagonal equation over F becomes constant after adjoining one root.
The constant model already lives over the original constant field K. -/
theorem diagonalHypersurface_isotrivial (K : Type u) [Field K] [Algebra K F]
    (ht : t ≠ 0)
    (hπ : CutOutBy π r (r+1) (diagonalPolynomial _ t) (diagonalPolynomial_homogeneous ..)) :
    IsotrivialGeneric (K := K) π := by
  obtain ⟨E,hfin,s,hs,he,_⟩ := fermat_over_finite_extension (Nat.succ_pos r) ht
  letI : Algebra K E := ((algebraMap F E).comp (algebraMap K F)).toAlgebra
  letI : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower K K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨K, inferInstance, inferInstance, inferInstance, E, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hfin, _, fermatFamily K r, ?_⟩
  exact diagonal_fermatIso (ρ := fermatFamily K r) hπ (projectiveHypersurface_cutOutBy ..)
    (algebraMap F E) (algebraMap K E) hs he

end OrbifoldMordell
