import OrbifoldMordell.Spectrum
import OrbifoldMordell.Multiplicity
import OrbifoldMordell.UnitRoots

namespace OrbifoldMordell

open HahnSeries
variable {k : Type*} [Field k]

/-- Pullback k((u)) → k((v)), u ↦ vᵉ, by multiplying Laurent exponents by e. -/
noncomputable def ramify (k : Type*) [Field k] {e : ℕ} (he : 0 < e) :
    LaurentSeries k →+* LaurentSeries k :=
  embDomainRingHom (AddMonoidHom.mulLeft (e : ℤ))
    (mul_right_injective₀ (Int.natCast_ne_zero.mpr he.ne'))
    (fun _ _ => mul_le_mul_iff_of_pos_left (show (0 : ℤ) < e by exact_mod_cast he))

@[simp] theorem ramify_one (k : Type*) [Field k] :
    ramify k (by decide : 0 < 1) = RingHom.id (LaurentSeries k) := by
  ext1 z
  ext a
  conv_lhs => arg 2; rw [← one_mul a]
  exact embDomain_coeff (a := a)

theorem ramify_single {e : ℕ} (he : 0 < e) (a : ℤ) (c : k) :
    ramify k he (single a c) = single (e * a) c :=
  embDomain_single

private theorem signed_monomial_spectrum [IsAlgClosed k] {d : ℕ} (hd : 0 < d) (a : ℤ) :
    (diagonalLocus d (single a (1 : k))).Nonempty ↔ 1 < a.natAbs.gcd d := by
  cases a with
  | ofNat a => exact localSpectrum hd
  | negSucc a =>
    have h : single (Int.negSucc a) (1 : k) = (ramifiedParameter k (a+1))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      simp [ramifiedParameter, Int.negSucc_eq]
      rw [show (-1 : ℤ) + -↑a + (↑a + 1) = 0 by omega, single_zero_one]
    rw [h]
    exact localSpectrumInfinity hd

/-- The complete local-point calculation used in B, for an arbitrary nonzero
Laurent-series parameter, including a unit or a pole and any ramification e ≥ 1. -/
theorem pullbackSpectrum [CharZero k] [IsAlgClosed k] {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (h : LaurentSeries k) (hh : h ≠ 0) :
    (diagonalLocus d (ramify k he h)).Nonempty ↔ 1 < (e * h.order.natAbs).gcd d := by
  have hu : IsUnit h.powerSeriesPart := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa using coeff_order_ne_zero hh
  obtain ⟨w, hw⟩ := powerSeriesUnitRoot hd h.powerSeriesPart hu
  let b := ramify k he (ofPowerSeries ℤ k w)
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hu.ne_zero (by simpa [hd.ne'] using hw.symm)
  have hb : b ≠ 0 := (map_ne_zero _).mpr (by
    exact fun hz => hw0 (ofPowerSeries_injective (Γ := ℤ) (R := k) (hz.trans (map_zero _).symm)))
  have hfac : ramify k he h = single (e * h.order) 1 * b ^ d := by
    conv_lhs => arg 2; rw [← h.single_order_mul_powerSeriesPart]
    rw [map_mul, ramify_single]
    congr 1
    change ramify k he (ofPowerSeries ℤ k h.powerSeriesPart) = _
    rw [← hw, map_pow, map_pow]
  rw [hfac, locus_mul_pow _ _ _ hb, signed_monomial_spectrum hd, Int.natAbs_mul]
  rfl

/-- At a prescribed support point of order n(q−p) the local points have
exactly the degrees that are multiples of p or q. -/
theorem markedPointSpectrum [CharZero k] [IsAlgClosed k] {p q n e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hn : n.Coprime (p*q))
    (he : 0 < e) (h : LaurentSeries k) (hh : h ≠ 0)
    (ho : h.order = (n * (q-p) : ℕ)) :
    (diagonalLocus (p*q) (ramify k he h)).Nonempty ↔ p ∣ e ∨ q ∣ e := by
  rw [pullbackSpectrum (Nat.mul_pos hp.pos hq.pos) he _ hh, ho, Int.natAbs_natCast]
  exact marked_order_spectrum hp hq hpq hn

end OrbifoldMordell
