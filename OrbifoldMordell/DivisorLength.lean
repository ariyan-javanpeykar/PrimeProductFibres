import Mathlib.RingTheory.Length
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
import Mathlib.RingTheory.Localization.AtPrime
import Mathlib.RingTheory.Localization.Finiteness

namespace OrbifoldMordell

open IsDiscreteValuationRing

section
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private theorem span_pow_le_iff {w : R} (hw : Irreducible w) (i j : ℕ) :
    Ideal.span {w ^ i} ≤ Ideal.span {w ^ j} ↔ j ≤ i := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton,
    ← addVal_le_iff_dvd, hw.addVal_pow, hw.addVal_pow]
  simp

/-- Above (wⁿ) the ideals form a chain of exactly n strict inclusions.
This counts the length before reducing the ambient ring. -/
theorem dvr_principal_coheight {w : R} (hw : Irreducible w) (n : ℕ) :
    Order.coheight (Ideal.span {w ^ n}) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlt : Ideal.span {w ^ (n+1)} < Ideal.span {w ^ n} :=
      lt_iff_le_not_le.mpr ⟨(span_pow_le_iff hw _ _).mpr n.le_succ,
        fun h => (Nat.not_succ_le_self n) ((span_pow_le_iff hw _ _).mp h)⟩
    apply le_antisymm
    · apply Order.coheight_le_coe_iff.mpr
      intro J hJ
      obtain ⟨m,rfl⟩ := ideal_eq_span_pow_irreducible (ne_bot_of_gt hJ) hw
      have hm : m ≤ n := Nat.le_of_lt_succ (lt_of_not_ge
        (fun h => (not_le_of_gt hJ) ((span_pow_le_iff hw _ _).mpr h)))
      have H := Order.coheight_anti ((span_pow_le_iff hw _ _).mpr hm)
      rw [ih] at H
      exact H.trans_lt (ENat.coe_lt_coe.mpr (Nat.lt_succ_self n))
    · rw [Nat.cast_succ, ← ih]
      exact Order.coheight_add_one_le hlt

/-- The length over the quotient ring itself is the valuation of its
defining equation. This is the scalar convention used for component lengths. -/
theorem dvr_fibre_length {S : Type*} [CommRing S] (f : R →+* S)
    (hs : Function.Surjective f) {w : R} (hw : Irreducible w) (n : ℕ)
    (hker : RingHom.ker f = Ideal.span {w ^ n}) : Module.length S S = n := by
  apply WithBot.coe_injective
  rw [Module.coe_length]
  change Order.krullDim (Ideal S) = _
  rw [Order.krullDim_eq_of_orderIso (Ideal.relIsoOfSurjective f hs)]
  change Order.krullDim (Set.Ici (Ideal.comap f ⊥)) = _
  rw [← RingHom.ker_eq_comap_bot, hker, ← Order.coheight_eq_krullDim_Ici,
    dvr_principal_coheight hw]

end

section
variable {R : Type*} [CommRing R] [IsDomain R]

/-- Group the prime factors of a nonzero element into their exact powers.
For each prime we only require membership of its exact exponent in D. -/
theorem fibre_product_of_exact_exponents [UniqueFactorizationMonoid R]
    (D : Set ℕ) {t : R} (ht : t ≠ 0)
    (hexp : ∀ p : R, Prime p → ∀ n : ℕ, 0 < n → ∀ y : R, t = p^n * y → ¬p ∣ y → n ∈ D) :
    t ∈ Submonoid.closure {z : R | IsUnit z ∨ ∃ m ∈ D, ∃ f, z = f ^ m} := by
  induction t using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact (ht rfl).elim
  | h1 h => exact Submonoid.subset_closure (.inl h)
  | @hpr p i hp =>
    cases i with
    | zero => rw [pow_zero]; exact Submonoid.one_mem _
    | succ i =>
      have hm := hexp p hp _ (Nat.succ_pos i) 1 (mul_one _).symm
        (fun h => hp.not_unit (isUnit_of_dvd_one h))
      exact Submonoid.subset_closure (.inr ⟨_,hm,p,rfl⟩)
  | @hcp x y hxy ihx ihy =>
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp ht
    apply Submonoid.mul_mem
    · apply ihx hx
      intro p hp n hn z hz hnz
      have hpx : p ∣ x := hz.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self p hn.ne') z
      have hpy : ¬p ∣ y := fun h => hp.not_unit (hxy hpx h)
      exact hexp p hp n hn (z*y) (by rw [hz,mul_assoc]) fun h =>
        (hp.dvd_or_dvd h).elim hnz hpy
    · apply ihy hy
      intro p hp n hn z hz hnz
      have hpy : p ∣ y := hz.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self p hn.ne') z
      have hpx : ¬p ∣ x := fun h => hp.not_unit (hxy h hpy)
      exact hexp p hp n hn (z*x) (by rw [mul_comm x, hz,mul_assoc]) fun h =>
        (hp.dvd_or_dvd h).elim hnz hpx

end

open IsLocalRing in
/-- At the generic point of a prime divisor (p), a local equation pⁿ y
with p not dividing y has quotient length n. The target S may be any
presentation of the same quotient, including a fibre stalk. -/
theorem prime_local_quotient_length {R S : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [CommRing S] (I : Ideal R) [I.IsPrime] {p : R}
    (hp : Prime p) (hI : I = Ideal.span {p}) {t y : R} {n : ℕ}
    (ht : t = p ^ n * y) (hy : ¬ p ∣ y)
    (q : Localization.AtPrime I →+* S) (hs : Function.Surjective q)
    (hker : RingHom.ker q = Ideal.span {algebraMap R (Localization.AtPrime I) t}) :
    Module.length S S = n := by
  let A := Localization.AtPrime I
  let a := algebraMap R A
  have hw : maximalIdeal A = Ideal.span {a p} := by
    have H : I.map a = maximalIdeal A := Localization.AtPrime.map_eq_maximalIdeal
    refine H.symm.trans ((congrArg (Ideal.map a) hI).trans ?_)
    rw [Ideal.map_span, Set.image_singleton]
  have hw0 : a p ≠ 0 :=
    (map_ne_zero_iff a (IsLocalization.injective A I.primeCompl_le_nonZeroDivisors)).mpr hp.ne_zero
  have hn : ¬ IsField A := by
    intro h
    have hmem : a p ∈ maximalIdeal A := by rw [hw]; exact Ideal.mem_span_singleton_self _
    rw [isField_iff_maximalIdeal_eq.mp h] at hmem
    exact hw0 hmem
  haveI : IsNoetherianRing A := IsLocalization.isNoetherianRing I.primeCompl A inferInstance
  haveI : IsDiscreteValuationRing A :=
    ((IsDiscreteValuationRing.TFAE A hn).out 4 0 rfl rfl).mp ⟨a p,hw⟩
  have hu : IsUnit (a y) := by
    apply IsLocalization.map_units A (⟨y, ?_⟩ : I.primeCompl)
    change y ∉ I
    rwa [hI, Ideal.mem_span_singleton]
  apply dvr_fibre_length q hs ((irreducible_iff_uniformizer (a p)).mpr hw) n
  rw [hker, ht, map_mul, map_pow, Ideal.span_singleton_eq_span_singleton]
  exact (show Associated (a p ^ n) (a p ^ n * a y) from ⟨hu.unit, rfl⟩).symm

/-- The arithmetic of the fibre divisor from a factorial stalk. The
geometric input identifies each height-one quotient with a stalk of the
actual special fibre, without specifying its length. -/
theorem fibre_product_of_quotient_stalks {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [UniqueFactorizationMonoid R] {ι : Type*}
    (S : ι → Type*) [∀ i, CommRing (S i)] {t : R} (ht : t ≠ 0)
    (hquot : ∀ p : R, Prime p → p ∣ t →
      ∀ (I : Ideal R) [I.IsPrime], I = Ideal.span {p} →
        ∃ (i : ι) (q : Localization.AtPrime I →+* S i), Function.Surjective q ∧
          RingHom.ker q = Ideal.span {algebraMap R (Localization.AtPrime I) t}) :
    t ∈ Submonoid.closure {z : R | IsUnit z ∨
      ∃ m ∈ {m : ℕ | ∃ i : ι, Module.length (S i) (S i) = m}, ∃ f, z = f ^ m} := by
  apply fibre_product_of_exact_exponents _ ht
  intro p hp n hn y hy hnd
  have hd : p ∣ t := hy.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self p hn.ne') y
  let I := Ideal.span {p}
  haveI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  obtain ⟨i,q,hs,hq⟩ := hquot p hp hd I rfl
  exact ⟨i,prime_local_quotient_length I hp rfl hy hnd q hs hq⟩

end OrbifoldMordell
