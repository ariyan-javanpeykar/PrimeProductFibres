import OrbifoldMordell.Diagonal
import Mathlib.RingTheory.LaurentSeries
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Nat.ModEq

namespace OrbifoldMordell

open HahnSeries
open scoped BigOperators

variable {k : Type*} [Field k]

/-- The parameter t inside k((u)) when t = uᵉ. -/
noncomputable def ramifiedParameter (k : Type*) [Field k] (e : ℕ) : LaurentSeries k :=
  HahnSeries.single (e : ℤ) 1

private theorem residue_injective {d e : ℕ} (h : e.Coprime d) {i j : Fin d}
    {a b : ℤ} (he : (e : ℤ) * i.val + d * a = e * j.val + d * b) : i = j := by
  apply Fin.ext
  apply Nat.ModEq.eq_of_lt_of_lt _ i.isLt j.isLt
  apply Nat.ModEq.cancel_left_of_coprime h.symm
  rw [Nat.modEq_iff_dvd]
  push_cast
  exact ⟨a - b, by linarith⟩

private theorem distinct_orders_prevent_zero {ι : Type*} [Fintype ι]
    (v : ι → LaurentSeries k) (hne : ∃ i, v i ≠ 0)
    (hinj : ∀ i j, v i ≠ 0 → v j ≠ 0 → (v i).order = (v j).order → i = j) :
    ∑ i, v i ≠ 0 := by
  classical
  let s := Finset.univ.filter (fun i => v i ≠ 0)
  have mem (i : ι) : i ∈ s ↔ v i ≠ 0 := by simp [s]
  obtain ⟨j, hj⟩ := hne
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image (fun i => (v i).order) ⟨j, (mem j).mpr hj⟩
  have hvi := (mem i).mp hi
  intro heq
  have hz := congrArg (fun z : LaurentSeries k => z.coeff (v i).order) heq
  simp only [coeff_sum, coeff_zero] at hz
  rw [Finset.sum_eq_single i] at hz
  · exact coeff_order_ne_zero hvi hz
  · intro l _ hli
    by_cases hl : v l = 0
    · simp [hl]
    · apply coeff_eq_zero_of_lt_order
      exact lt_of_le_of_ne (hmin l ((mem l).mpr hl)) (fun H => hli (hinj i l hvi hl H).symm)
  · simp

private theorem no_point_of_coprime {d e : ℕ} (hd : 0 < d) (hc : e.Coprime d) :
    ¬ (diagonalLocus d (ramifiedParameter k e)).Nonempty := by
  classical
  rintro h
  obtain ⟨x, hx, hzero⟩ := (locus_nonempty_iff _ _).mp h
  let t := ramifiedParameter k e
  have ht : t ≠ 0 := single_ne_zero one_ne_zero
  let v (i : Fin d) := t ^ i.val * x i ^ d
  have nz (i : Fin d) : v i ≠ 0 ↔ x i ≠ 0 := by simp [v, ht, hd.ne']
  have ord (i : Fin d) (hi : v i ≠ 0) :
      (v i).order = (e : ℤ) * i.val + d * (x i).order := by
    dsimp only [v]
    rw [order_mul (pow_ne_zero _ ht) (pow_ne_zero _ ((nz _).mp hi)),
      order_pow, order_pow]
    simp [t, ramifiedParameter, order_single, nsmul_eq_mul, mul_comm]
  apply distinct_orders_prevent_zero v _ _ hzero
  · by_contra! h
    exact hx (funext fun i => by_contra fun hi => (nz i).mpr hi (h i))
  · intro i j hi hj H
    exact residue_injective hc ((ord i hi).symm.trans (H.trans (ord j hj)))

private theorem two_coordinate_solution [IsAlgClosed k] {g a b : ℕ} (hg : 1 < g) (hb : 0 < b) :
    ∃ x : Fin (g*b) → LaurentSeries k, (∀ i : Fin (g*b), i.val = 0 → x i = 1) ∧
      diagonal (g*b) (ramifiedParameter k (g*a)) x = 0 := by
  classical
  have hd : 0 < g * b := Nat.mul_pos (by omega) hb
  have hb' : b < g * b := by nlinarith
  let i : Fin (g * b) := ⟨0, hd⟩
  let j : Fin (g * b) := ⟨b, hb'⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; dsimp [i,j] at this; omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) hd
  let x (l : Fin (g * b)) : LaurentSeries k :=
    if l = i then 1 else if l = j then single (-(a : ℤ)) α else 0
  refine ⟨x, ?_, ?_⟩
  · intro l hl
    have H : l = i := Fin.ext hl
    simp [x, H]
  · unfold diagonal
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Finset.sum_eq_single j]
    · have hExp : (b : ℤ) * (g * a) + -((g * b) * (a : ℤ)) = 0 := by ring
      simp [x, i, j, ramifiedParameter, hb.ne', hα, nsmul_eq_mul, hExp, ← C_apply]
    · intro l hl hlj
      have hli := (Finset.mem_erase.mp hl).1
      simp [x, hli, hlj, hd.ne']
    · simp [hij.symm]

/-- The explicit solution when the gcd is greater than one lies in the
single standard chart x₀ = 1, for every admissible degree. -/
theorem normalizedLocalPoint [IsAlgClosed k] {d e : ℕ} (hd : 0 < d) (hg : 1 < e.gcd d) :
    ∃ x : Fin d → LaurentSeries k, (∀ i : Fin d, i.val = 0 → x i = 1) ∧
      diagonal d (ramifiedParameter k e) x = 0 := by
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left e d
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right e d
  have hbpos : 0 < b := by by_contra! h; simp [show b = 0 by omega] at hb; omega
  convert two_coordinate_solution (k := k) (a := a) hg hbpos using 1
  rw [← ha, ← hb]

/-- Proposition 2.2(ii) at zero, on the projective zero locus over k((u)). -/
theorem localSpectrum [IsAlgClosed k] {d e : ℕ} (hd : 0 < d) :
    (diagonalLocus d (ramifiedParameter k e)).Nonempty ↔ 1 < e.gcd d := by
  constructor
  · intro h
    have hpos := Nat.gcd_pos_of_pos_right e hd
    by_contra! hle
    exact no_point_of_coprime hd (show e.Coprime d from by omega) h
  · intro hg
    obtain ⟨x, hx, h⟩ := normalizedLocalPoint (k := k) hd hg
    refine (locus_nonempty_iff _ _).mpr ⟨x, ?_, h⟩
    intro hz
    exact one_ne_zero ((hx ⟨0, hd⟩ rfl).symm.trans (congrFun hz ⟨0, hd⟩))

/-- Proposition 2.2(ii) at infinity, with t = u⁻ᵉ. -/
theorem localSpectrumInfinity [IsAlgClosed k] {d e : ℕ} (hd : 0 < d) :
    (diagonalLocus d (ramifiedParameter k e)⁻¹).Nonempty ↔ 1 < e.gcd d :=
  (locus_inv _ _ (single_ne_zero one_ne_zero)).trans (localSpectrum hd)

end OrbifoldMordell
