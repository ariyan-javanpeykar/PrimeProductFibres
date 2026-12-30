import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic

namespace OrbifoldMordell

open PowerSeries
open scoped PowerSeries Polynomial

variable {k : Type*} [Field k]

private theorem congruent_iff_coeff {f g : PowerSeries k} {n : ℕ} :
    f ≡ g [SMOD ((Ideal.span {(X : PowerSeries k)}) ^ n •
      (⊤ : Submodule (PowerSeries k) (PowerSeries k)))] ↔
      ∀ m < n, coeff k m f = coeff k m g := by
  simp only [SModEq.sub_mem, Algebra.id.smul_eq_mul, Ideal.mul_top,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton, X_pow_dvd_iff, map_sub, sub_eq_zero]

/-- Completeness of k[[u]] for the ideal (u), expressed coefficientwise. -/
theorem powerSeriesAdicComplete :
    IsAdicComplete (Ideal.span {(X : PowerSeries k)}) (PowerSeries k) where
  haus' f h := by
    ext m
    exact congruent_iff_coeff.mp (h (m+1)) m (by omega)
  prec' f h := by
    refine ⟨PowerSeries.mk (fun m => coeff k m (f (m+1))), ?_⟩
    intro n
    apply congruent_iff_coeff.mpr
    intro m hm
    rw [coeff_mk]
    exact (congruent_iff_coeff.mp (h (show m+1 ≤ n by omega)) m (by omega)).symm

/-- The unit factor in a pulled-back local parameter has a d-th root. -/
theorem powerSeriesUnitRoot [CharZero k] [IsAlgClosed k] {d : ℕ} (hd : 0 < d)
    (f : PowerSeries k) (hf : IsUnit f) : ∃ w : PowerSeries k, w ^ d = f := by
  let I : Ideal (PowerSeries k) := Ideal.span {X}
  letI : IsAdicComplete I (PowerSeries k) := powerSeriesAdicComplete
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (constantCoeff k f) hd
  have ha0 : a ≠ 0 := by
    intro hz
    exact (isUnit_iff_constantCoeff.mp hf).ne_zero (by simpa [hz, hd.ne'] using ha.symm)
  let P : Polynomial (PowerSeries k) := Polynomial.X ^ d - Polynomial.C f
  have hval : P.eval (C k a) ∈ I := by
    rw [Ideal.mem_span_singleton, X_dvd_iff]
    simp [P, ha]
  have hder : IsUnit (P.derivative.eval (C k a)) := by
    rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    simp [P, Polynomial.derivative_X_pow, ha0, hd.ne']
  obtain ⟨w, hw, _⟩ := HenselianRing.is_henselian (I := I) P
    (Polynomial.monic_X_pow_sub_C _ hd.ne') (C k a) hval (hder.map _)
  exact ⟨w, sub_eq_zero.mp (by simpa [Polynomial.IsRoot, P] using hw)⟩

end OrbifoldMordell
