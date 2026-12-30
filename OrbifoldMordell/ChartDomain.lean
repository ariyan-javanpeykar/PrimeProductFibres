import OrbifoldMordell.ChartSmoothness
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Irreducibility by Eisenstein at the prime defined by a simple zero of
the constant term. The geometric point used to construct the prime can be
defined over the algebraic closure of the coefficient field. -/

namespace OrbifoldMordell

open MvPolynomial
universe u

variable {F : Type u} [Field F] {ι : Type} [Fintype ι] {d : ℕ}

private theorem chart_simple_zero [CharZero F] [Nonempty ι] (hd : 0 < d)
    {c : ι → F} (hc : ∀ i, c i ≠ 0) :
    ∃ P : Ideal (MvPolynomial ι F), P.IsPrime ∧ chartPolynomial d c ∈ P ∧
      chartPolynomial d c ∉ P^2 := by
  classical
  let L := AlgebraicClosure F
  let a := algebraMap F L
  let j : ι := Classical.arbitrary _
  have hn : a (c j) ≠ 0 := (map_ne_zero a).mpr (hc j)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 / a (c j)) hd
  have hz' : z ≠ 0 := by
    intro e
    rw [e, zero_pow hd.ne'] at hz
    exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) hn hz.symm
  let x : ι → L := fun i => if i = j then z else 0
  let φ : MvPolynomial ι F →ₐ[F] L := aeval x
  let P := RingHom.ker φ
  have he (i : ι) : φ (X i) = x i := aeval_X _ _
  have ha (b : F) : φ (C b) = a b := φ.commutes b
  refine ⟨P, RingHom.ker_isPrime φ, ?_, ?_⟩
  · rw [RingHom.mem_ker, chartPolynomial, map_add, map_one, map_sum,
      Finset.sum_eq_single j]
    · rw [map_mul, ha, map_pow, he, show x j = z by simp [x], hz,
        mul_div_cancel₀ _ hn, add_neg_cancel]
    · intro i _ hij
      simp only [map_mul, map_pow, he, x, if_neg hij, zero_pow hd.ne', mul_zero]
    · simp
  · have simple : φ (pderiv j (chartPolynomial d c)) ≠ 0 := by
      rw [chartPolynomial, map_add, map_sum, Finset.sum_eq_single j]
      · simp [pderiv_C_mul, pderiv_pow, ha, he, x, hn, hd.ne', hz']
      · intro i _ hij
        simp [pderiv_C_mul, pderiv_pow, hij]
      · simp
    intro h
    rw [sq] at h
    apply simple
    refine Submodule.mul_induction_on (C := fun f => φ (pderiv j f) = 0) h ?_ ?_
    · intro m hm n hn
      rw [RingHom.mem_ker] at hm hn
      simp [pderiv_mul, hm, hn]
    · intro x y hx hy
      simp [hx,hy]

open Polynomial in
private theorem eisensteinChart {R : Type u} [CommRing R] [IsDomain R]
    (hd : 0 < d) {b a : R} (ha : IsUnit a)
    {P : Ideal R} (hP : P.IsPrime) (hb : b ∈ P) (hs : b ∉ P^2) :
    Irreducible (Polynomial.C b + Polynomial.C a * Polynomial.X ^ d) := by
  have hd' : (0 : WithBot ℕ) < d := by exact_mod_cast hd
  have H := degree_C_mul_X_pow d ha.ne_zero
  have hlt : (Polynomial.C b).degree < (Polynomial.C a * Polynomial.X ^ d).degree :=
    degree_C_le.trans_lt (H.symm ▸ hd')
  have hdeg := (degree_add_eq_right_of_degree_lt hlt).trans H
  have hl := (leadingCoeff_add_of_degree_lt hlt).trans (leadingCoeff_C_mul_X_pow a d)
  refine irreducible_of_eisenstein_criterion hP ?_ ?_ (hdeg.symm ▸ hd') ?_ ?_
  · rw [hl]
    exact fun h => hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h ha)
  · intro n hn
    rw [hdeg] at hn
    have hn' : n ≠ d := by exact_mod_cast hn.ne
    rw [Polynomial.coeff_add, coeff_C_mul_X_pow, if_neg hn', add_zero, Polynomial.coeff_C]
    split
    · exact hb
    · exact P.zero_mem
  · simpa [coeff_C_mul_X_pow, hd.ne', Ne.symm hd.ne'] using hs
  · intro z hz
    have hdiv := (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hz d
    rw [Polynomial.coeff_add, Polynomial.coeff_C, if_neg hd.ne',
      zero_add, coeff_C_mul_X_pow, if_pos rfl] at hdiv
    exact isUnit_of_dvd_unit hdiv ha

private theorem chartPolynomial_option [Nonempty ι] [CharZero F] (hd : 0 < d)
    {c : Option ι → F} (hc : ∀ i, c i ≠ 0) : Irreducible (chartPolynomial d c) := by
  let e := optionEquivLeft F ι
  let b := chartPolynomial d (fun i => c (some i))
  have eq : e (chartPolynomial d c) =
      Polynomial.C b + Polynomial.C (C (c none)) * Polynomial.X^d := by
    simp only [e, b, chartPolynomial, Fintype.sum_option, map_add, map_one, map_mul, map_pow,
      map_sum, optionEquivLeft_X_some, optionEquivLeft_X_none, optionEquivLeft_C]
    ring
  obtain ⟨P,hP,hb,hs⟩ := chart_simple_zero hd (fun i => hc (some i))
  rw [← MulEquiv.irreducible_iff e, eq]
  exact eisensteinChart hd ((isUnit_iff_ne_zero.mpr (hc none)).map C) hP hb hs

/-- In characteristic zero a diagonal affine chart in at least two variables
is irreducible. Choose one variable for Eisenstein and use a simple zero
of the constant coefficient as the prime ideal. -/
theorem chartPolynomial_irreducible [CharZero F] [Nontrivial ι] (hd : 0 < d)
    {c : ι → F} (hc : ∀ i, c i ≠ 0) : Irreducible (chartPolynomial d c) := by
  classical
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  let σ := {j : ι // j ≠ i}
  haveI : Nonempty σ := ⟨⟨j,hij.symm⟩⟩
  let e : Option σ ≃ ι := Equiv.optionSubtypeNe i
  have H : renameEquiv F e (chartPolynomial d (c ∘ e)) = chartPolynomial d c := by
    unfold chartPolynomial
    rw [map_add, map_one, map_sum]
    congr 1
    exact Fintype.sum_equiv e _ _ fun k => by simp [renameEquiv]
  rw [← H, MulEquiv.irreducible_iff]
  exact chartPolynomial_option hd (fun k => hc (e k))

theorem chartPolynomial_domain [CharZero F] [Nontrivial ι] (hd : 0 < d)
    {c : ι → F} (hc : ∀ i, c i ≠ 0) :
    IsDomain (MvPolynomial ι F ⧸ Ideal.span {chartPolynomial d c}) := by
  have H := (chartPolynomial_irreducible hd hc).prime
  haveI := (Ideal.span_singleton_prime H.ne_zero).mpr H
  exact Ideal.Quotient.isDomain _

end OrbifoldMordell
