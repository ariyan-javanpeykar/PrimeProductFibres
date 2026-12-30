import OrbifoldMordell.Pullback

/-! The local effect of z ↦ z^(q-p) (z-1)^p on every nonconstant germ. -/
namespace OrbifoldMordell

open HahnSeries

variable {k : Type*} [Field k]

def branchParameter {F : Type*} [Field F] (p q : ℕ) (s : F) : F :=
  s^(q-p) * (s-1)^p

private theorem order_sub_one {s : LaurentSeries k} (hs : s ≠ 0) (h1 : s ≠ 1)
    (h : s.order ≠ 0) : (s-1).order = min s.order 0 := by
  have H := (order_eq_orderTop_of_ne (sub_ne_zero.mpr h1)).symm
  have Hs := (order_eq_orderTop_of_ne hs).symm
  rcases lt_or_gt_of_ne h with h | h
  · rw [min_eq_left h.le]
    exact WithTop.coe_injective (H.symm.trans ((orderTop_sub (by simpa [Hs] using (show (s.order : WithTop ℤ) < 0 by exact_mod_cast h))).trans Hs))
  · rw [min_eq_right h.le]
    rw [sub_eq_add_neg] at H
    have H' := orderTop_add_eq_right (x := s) (y := -(1 : LaurentSeries k))
      (by simpa [Hs, orderTop_neg] using (show (0 : WithTop ℤ) < s.order by exact_mod_cast h))
    exact WithTop.coe_injective (by simpa [← sub_eq_add_neg, orderTop_neg] using H.symm.trans H')

theorem branchOrder (p q : ℕ) {s : LaurentSeries k} (hs : s ≠ 0) (h1 : s ≠ 1) :
    (branchParameter p q s).order =
      ((q-p : ℕ) : ℤ) * s.order + p * (s-1).order := by
  simp [branchParameter, order_mul, hs, sub_ne_zero.mpr h1, nsmul_eq_mul]

/-- At each zero of s the order is (q−p)·ord(s), without any restriction on
its leading coefficient. -/
theorem branchOrderAtZero (p q : ℕ) {s : LaurentSeries k} (hs : s ≠ 0) (h1 : s ≠ 1)
    (hp : 0 < s.order) :
    (branchParameter p q s).order = ((q-p : ℕ) : ℤ) * s.order := by
  rw [branchOrder _ _ hs h1, order_sub_one hs h1 hp.ne', min_eq_right hp.le, mul_zero, add_zero]

/-- The resolved-family argument at the level of local fields. At a zero of s
of order n prime to pq the complete spectrum is pℕ ∪ qℕ. -/
theorem branchSpectrumAtZero [CharZero k] [IsAlgClosed k] {p q n e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hn : 0 < n) (hc : n.Coprime (p*q))
    (he : 0 < e) {s : LaurentSeries k} (hs : s ≠ 0) (h1 : s ≠ 1) (ho : s.order = n) :
    (diagonalLocus (p*q) (ramify k he (branchParameter p q s))).Nonempty ↔ p ∣ e ∨ q ∣ e := by
  apply markedPointSpectrum hp hq hpq hc he
  · exact mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ (sub_ne_zero.mpr h1))
  · rw [branchOrderAtZero _ _ hs h1 (by rw [ho]; exact_mod_cast hn), ho, Nat.cast_mul, mul_comm]

/-- At any unit or pole of s there is already a point over k((u)); poles of
arbitrary order and germs with residue 1 are included. -/
theorem branchPointAway [CharZero k] [IsAlgClosed k] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {s : LaurentSeries k}
    (hs : s ≠ 0) (h1 : s ≠ 1) (ho : s.order ≤ 0) :
    (diagonalLocus (p*q) (branchParameter p q s)).Nonempty := by
  have hh : branchParameter p q s ≠ 0 := mul_ne_zero (pow_ne_zero _ hs)
    (pow_ne_zero _ (sub_ne_zero.mpr h1))
  have base := pullbackSpectrum (Nat.mul_pos hp.pos hq.pos) (by decide : 0 < 1) _ hh
  rw [ramify_one, RingHom.id_apply, one_mul, gcd_prime_product hp hq, branchOrder _ _ hs h1] at base
  apply base.mpr
  rcases ho.lt_or_eq with h | h
  · right
    rw [order_sub_one hs h1 h.ne, min_eq_left h.le, Nat.cast_sub hpq.le]
    have H : ((q : ℤ) - p) * s.order + p * s.order = q * s.order := by ring
    simp [H, Int.natAbs_mul]
  · left
    simp [h, Int.natAbs_mul]

end OrbifoldMordell
