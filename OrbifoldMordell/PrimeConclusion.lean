import OrbifoldMordell.PrimeGlobal
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open private OrbifoldMordell.diagonal_order_one from OrbifoldMordell.ModelIndices

variable {k : Type u} [Field k]

private theorem at_zero_comp (k : Type u) [Field k] :
    (ramifiedRationalMap k (by decide : 0 < 1)).comp (algebraMap (Polynomial k) (RatFunc k)) =
      (HahnSeries.ofPowerSeries ℤ k).comp Polynomial.coeToPowerSeries.ringHom := by
  rw [ramifiedRationalMap,ramify_one,RingHom.id_comp]
  apply RingHom.ext
  intro P
  exact (RatFunc.coe_coe P).symm

private theorem at_inf_comp (k : Type u) [Field k] :
    (ramifiedInfinityMap k (by decide : 0 < 1)).comp
      ((reciprocalParameter k).toRingHom.comp (algebraMap (Polynomial k) (RatFunc k))) =
      (HahnSeries.ofPowerSeries ℤ k).comp Polynomial.coeToPowerSeries.ringHom := by
  rw [← at_zero_comp, ramifiedInfinityMap]
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,RatFunc.algebraMap_C,← RatFunc.algebraMap_eq_C,
      AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom, AlgHom.commutes]
  · simp [RatFunc.algebraMap_X]

private theorem normalize_diagonal {F : Type u} [Field F] {V : Scheme.{u}}
    (π : V ⟶ Spec (.of F)) (t : F) (r d : ℕ) (h : r+1 = d)
    (H : let P := MvPolynomial.rename (finCongr h.symm) (diagonalPolynomial d t)
         ∃ hP : P.IsHomogeneous d, CutOutBy π r d P hP) :
    CutOutBy π r (r+1) (diagonalPolynomial (r+1) t) (diagonalPolynomial_homogeneous ..) := by
  subst d
  dsimp only at H
  have he : (finCongr (rfl : r+1 = r+1)) = Equiv.refl _ := rfl
  simp only [he, Equiv.coe_refl, MvPolynomial.rename_id_apply] at H
  exact H.choose_spec

variable [CharZero k] [IsAlgClosed k]

/-- The two projective fibres in Remark 2.3 over any algebraically
closed field of characteristic zero, for every regular projective model. -/
theorem primeFibres_of_field (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Scheme.{u}) (f : M ⟶ projectiveSpace k 1)
    (hr : RegularScheme M) [IsIntegral M] (hproj : ProjectiveOver (f ≫ projectiveSpaceMap k 1))
    (h : let d := p*q
         let η := lineChartPoint (k := k) ![(RatFunc.X : RatFunc k), 1] 1 (by simp)
         ∃ hd : d-1+1 = d,
           let P := MvPolynomial.rename (finCongr hd.symm) (diagonalPolynomial d (RatFunc.X : RatFunc k))
           ∃ hP : P.IsHomogeneous d, CutOutBy (pullback.snd f η) (d-1) d P hP) :
    let zero := (lineChartPoint (k := k) ![(0 : k),1] 1 (by simp)).base (IsLocalRing.closedPoint k)
    let infinity := (lineChartPoint (k := k) ![(1 : k),0] 0 (by simp)).base (IsLocalRing.closedPoint k)
    ∀ c ∈ ({zero, infinity} : Set (projectiveSpace k 1)),
      let A := componentDegrees (f.fiber c)
      IsLeast A p ∧ q ∈ A ∧ ∀ a, (∀ n ∈ A, a ∣ n) → a ∣ 1 := by
  let η := lineChartPoint (k := k) ![(RatFunc.X : RatFunc k), 1] 1 (by simp)
  obtain ⟨hd,h⟩ := h
  letI : CharZero (RatFunc k) := charZero_of_injective_algebraMap (algebraMap k (RatFunc k)).injective
  have H := normalize_diagonal (pullback.snd f η) RatFunc.X _ _ hd h
  let a := algebraMap (Polynomial k) (RatFunc k)
  have ha : Function.Injective a := IsFractionRing.injective _ _
  have hC (c : k) : a (Polynomial.C c) = algebraMap k (RatFunc k) c := by
    rw [RatFunc.algebraMap_eq_C]; exact RatFunc.algebraMap_C _
  have hov (x : Fin 2 → k) (j : Fin 2) (hj : x j ≠ 0) :
      lineChartPoint (k := k) x j hj ≫ projectiveSpaceMap k 1 = 𝟙 _ := by
    rw [lineChartPoint_over]
    exact Spec.map_id _
  intro zero infinity c hc
  rcases Set.mem_insert_iff.mp hc with rfl | hz
  · obtain ⟨u,hu,ho,hη⟩ := line_open k (RatFunc k) 1 0 (by decide) ![0,1] (by simp) (by simp)
      ![RatFunc.X,1] (by simp) a hC RatFunc.algebraMap_X
    exact global_prime_fibre_chart f hr hproj η hp hq hpq hd RatFunc.X RatFunc.X_ne_zero H
      a ha (ramifiedRationalMap k (by decide : 0 < 1))
      (OrbifoldMordell.diagonal_order_one _ (by simp)) (at_zero_comp k) _ (hov _ _ _) u ho hη
  · obtain rfl := Set.mem_singleton_iff.mp hz
    let a' := (reciprocalParameter k).toRingHom.comp a
    have ha' : Function.Injective a' := (reciprocalParameter k).injective.comp ha
    have hC' (c : k) : a' (Polynomial.C c) = algebraMap k (RatFunc k) c := by
      change reciprocalParameter k (a (Polynomial.C c)) = _
      rw [hC,AlgHom.commutes]
    have hX' : a' Polynomial.X = RatFunc.X⁻¹ := by simp [a',a,RatFunc.algebraMap_X]
    obtain ⟨u,hu,ho,hη⟩ := line_open k (RatFunc k) 0 1 (by decide) ![1,0] (by simp) (by simp)
      ![1,RatFunc.X⁻¹] (by simp) a' hC' hX'
    have hη' : Spec.map (CommRingCat.ofHom a') ≫ u = η :=
      hη.trans (lineChartPoint_inverse _ RatFunc.X_ne_zero).symm
    exact global_prime_fibre_chart f hr hproj η hp hq hpq hd RatFunc.X RatFunc.X_ne_zero H
      a' ha' (ramifiedInfinityMap k (by decide : 0 < 1))
      (OrbifoldMordell.diagonal_order_one _ (by simp)) (at_inf_comp k) _ (hov _ _ _) u ho hη'

/-- Remark 2.3 with the exact statement fixed in the initial paper map. -/
theorem primeFibres : PrimeFibresStatement := by
  intro p q hp hq hpq d η zero infinity M f hr hi hproj h
  exact primeFibres_of_field p q hp hq hpq M f hr hproj h

end OrbifoldMordell
