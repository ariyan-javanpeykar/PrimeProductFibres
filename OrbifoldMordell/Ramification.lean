import OrbifoldMordell.Pullback
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace OrbifoldMordell
open HahnSeries
variable {k : Type*} [Field k] {e : ℕ}

/-- The Laurent series formed from the coefficients in one residue class of
exponents. This is well-defined for Laurent series with a pole as well. -/
private noncomputable def residueSeries (he : 0 < e) (x : LaurentSeries k) (i : Fin e) :
    LaurentSeries k where
  coeff a := x.coeff ((e : ℤ)*a + i.val)
  isPWO_support' := by
    apply Set.IsWF.isPWO
    apply BddBelow.isWF
    refine ⟨min 0 (x.order - i.val), ?_⟩
    intro a ha
    have H := order_le_of_coeff_ne_zero (show x.coeff ((e : ℤ)*a + i.val) ≠ 0 from ha)
    by_contra! h
    have hneg : a < 0 := lt_of_lt_of_le h (min_le_left _ _)
    have ha' := lt_of_lt_of_le h (min_le_right _ _)
    have hmul := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ e-1 by omega) hneg.le
    linarith

private theorem residue_coeff (he : 0 < e) (x : LaurentSeries k) (i j : Fin e) (a : ℤ) :
    (ramify k he x * single (i.val : ℤ) 1).coeff (e*a+j.val) =
      if i = j then x.coeff a else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, coeff_mul_single_add, mul_one]
    exact embDomain_coeff (a := a)
  · rw [if_neg hij]
    have H : (e : ℤ)*a+j.val = (e*a+j.val-i.val)+i.val := by ring
    rw [H, coeff_mul_single_add, mul_one]
    apply embDomain_notin_range
    rintro ⟨b, hb⟩
    change (e : ℤ)*b = e*a+j.val-i.val at hb
    have heq : i.val + (e : ℤ)*b = j.val + (e : ℤ)*a := by linarith
    have hm := congrArg (fun z : ℤ => z % e) heq
    simp only [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity)
      (show (i.val : ℤ) < e by exact_mod_cast i.isLt), Int.emod_eq_of_lt (by positivity)
      (show (j.val : ℤ) < e by exact_mod_cast j.isLt)] at hm
    exact hij (Fin.ext (by exact_mod_cast hm))

private theorem sum_coeff (he : 0 < e) (c : Fin e → LaurentSeries k) (j : Fin e) (a : ℤ) :
    (∑ i, ramify k he (c i) * single (i.val : ℤ) 1).coeff (e*a+j.val) = (c j).coeff a := by
  simp only [coeff_sum, residue_coeff]
  simp

/-- Decomposition by powers of the uniformizer u⁰,…,uᵉ⁻¹. -/
theorem ramifiedExpansion (he : 0 < e) (x : LaurentSeries k) :
    ∃! c : Fin e → LaurentSeries k, ∑ i, ramify k he (c i) * single (i.val : ℤ) 1 = x := by
  classical
  refine ⟨residueSeries he x, ?_, ?_⟩
  · ext a
    let j : Fin e := ⟨(a % e).toNat, by
      have := Int.emod_lt_of_pos a (show (0 : ℤ) < e by exact_mod_cast he)
      omega⟩
    have hj : (j.val : ℤ) = a % e := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have ha : a = (e : ℤ)*(a/e)+j.val := by rw [hj, Int.ediv_add_emod]
    conv_lhs => arg 2; rw [ha]
    rw [sum_coeff]
    exact congrArg x.coeff ha.symm
  · intro c hc
    funext j
    ext a
    exact (sum_coeff he c j a).symm.trans (congrArg (fun v : LaurentSeries k =>
      v.coeff (e*a+j.val)) hc)

/-- The field extension represented by t ↦ uᵉ has degree exactly e. The
subfield here is literally the image of the substitution ring map. -/
theorem ramificationDegree (k : Type*) [Field k] {e : ℕ} (he : 0 < e) :
    Module.finrank (ramify k he).fieldRange (LaurentSeries k) = e := by
  classical
  let R := (ramify k he).fieldRange
  let v (i : Fin e) : LaurentSeries k := single (i.val : ℤ) 1
  have hind : LinearIndependent R v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    choose z hz using fun i => (c i).property
    have H : ∑ i, ramify k he (z i) * v i = 0 := by
      simpa only [hz] using hc
    apply Subtype.ext
    rw [← hz j]
    change ramify k he (z j) = 0
    rw [map_eq_zero]
    ext a
    exact (sum_coeff he z j a).symm.trans (congrArg (fun w : LaurentSeries k =>
      w.coeff (e*a+j.val)) H)
  have hspan : ⊤ ≤ Submodule.span R (Set.range v) := by
    intro x _
    obtain ⟨c, hc, _⟩ := ramifiedExpansion he x
    exact (Submodule.mem_span_range_iff_exists_fun R).mpr
      ⟨fun i => ⟨ramify k he (c i), c i, rfl⟩, hc⟩
  simpa using Module.finrank_eq_card_basis (Basis.mk hind hspan)

end OrbifoldMordell
