import OrbifoldMordell.SmoothDVR
import Mathlib.RingTheory.PowerSeries.Derivative

namespace OrbifoldMordell

open PowerSeries
universe u

section
variable {K R k : Type u} [Field K] [CommRing R] [Algebra K R] [Field k] [CharZero k]

/-- Taylor expansion at a field-valued point, using a derivation on
the local ring. The recursive coefficients are φ(Dⁿa)/n!. -/
theorem taylor_expansion (φ : R →+* k) (D : Derivation K R R) :
    ∃ E : R →+* PowerSeries k,
      (∀ a, constantCoeff k (E a) = φ a) ∧
      (∀ a, derivative k (E a) = E (D a)) ∧
      (∀ a : K, E (algebraMap K R a) = C k (φ (algebraMap K R a))) := by
  let c : ℕ → R → k := Nat.rec (motive := fun _ => R → k) φ
    (fun n f x => f (D x) / ((n : k) + 1))
  let T (a : R) := PowerSeries.mk (fun n => c n a)
  have hn (n : ℕ) : (n : k) + 1 ≠ 0 := by
    rw [← Nat.cast_succ];exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have h0 (a : R) : constantCoeff k (T a) = φ a := by
    rw [← coeff_zero_eq_constantCoeff]
    simp only [T,coeff_mk]
    rfl
  have hd (a : R) : derivative k (T a) = T (D a) := by
    ext n
    rw [coeff_derivative]
    simp only [T,coeff_mk]
    exact div_mul_cancel₀ _ (hn n)
  have he (f g : PowerSeries k) (n : ℕ)
      (h : coeff k n (derivative k f) = coeff k n (derivative k g)) :
      coeff k (n+1) f = coeff k (n+1) g := by
    rw [coeff_derivative,coeff_derivative] at h
    exact mul_right_cancel₀ (hn n) h
  have hz : T 0 = 0 := by
    ext n
    induction n with
    | zero => rw [coeff_zero_eq_constantCoeff,h0,map_zero,map_zero]
    | succ n ih => apply he;rw [hd,D.map_zero,map_zero,ih]
  have hzero (a : R) (ha : D a = 0) : T a = C k (φ a) := by
    apply derivative.ext
    · rw [hd,ha,hz,derivative_C]
    · rw [h0,constantCoeff_C]
  have ha (a b : R) : T (a+b) = T a + T b := by
    ext n
    induction n generalizing a b with
    | zero => rw [coeff_zero_eq_constantCoeff,h0,map_add,map_add,h0,h0]
    | succ n ih =>
      apply he
      rw [hd,D.map_add,Derivation.map_add,hd,hd,ih]
  have hm (a b : R) : T (a*b) = T a * T b := by
    ext n
    induction n generalizing a b with
    | zero => rw [coeff_zero_eq_constantCoeff,h0,map_mul,map_mul,h0,h0]
    | succ n ih =>
      apply he
      rw [hd,D.leibniz,smul_eq_mul,smul_eq_mul,ha,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
        hd,hd,map_add,map_add,ih,ih]
  let E : R →+* PowerSeries k :=
    { toFun := T
      map_one' := by rw [hzero 1 (by simp),map_one,map_one]
      map_zero' := hz
      map_add' := ha
      map_mul' := hm }
  exact ⟨E,h0,hd,fun a => hzero _ (D.map_algebraMap a)⟩

/-- If w generates the maximal ideal of the smooth stalk, a normalized
derivation makes the Taylor homomorphism send w exactly to X. -/
theorem parameter_taylor [CharZero K] [IsLocalRing R] [IsDomain R]
    [Algebra.FormallySmooth K R] (φ : R →+* k)
    (w : R) (hw : w ≠ 0) (hm : IsLocalRing.maximalIdeal R = Ideal.span {w}) (hz : φ w = 0) :
    ∃ E : R →+* PowerSeries k, E w = X ∧
      (∀ a, constantCoeff k (E a) = φ a) ∧
      (∀ a : K, E (algebraMap K R a) = C k (φ (algebraMap K R a))) := by
  have hw' : w ∈ IsLocalRing.maximalIdeal R := hm.symm ▸ Ideal.mem_span_singleton_self w
  have h2 : w ∉ (IsLocalRing.maximalIdeal R)^2 := by
    rw [hm,Ideal.span_singleton_pow,Ideal.mem_span_singleton,sq]
    rintro ⟨a,ha⟩
    have hu : w*a = 1 := mul_left_cancel₀ hw (by rw [← mul_assoc,← ha,mul_one])
    exact hw' (isUnit_of_mul_eq_one _ _ hu)
  obtain ⟨D,hD⟩ := derivative_unit K w hw' h2
  obtain ⟨v,hv⟩ := hD.exists_left_inv
  let D' : Derivation K R R := v • D
  have hd : D' w = 1 := by unfold D'; rw [Derivation.smul_apply,smul_eq_mul,hv]
  obtain ⟨E,hc,he,hk⟩ := taylor_expansion φ D'
  refine ⟨E,derivative.ext ?_ ?_,hc,hk⟩
  · rw [derivative_X,he,hd,map_one]
  · rw [hc,hz,constantCoeff_X]

end
end OrbifoldMordell
