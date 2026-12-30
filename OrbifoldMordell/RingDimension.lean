import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Tactic

/-! Krull dimension over a field. Incomparability and going up compare
strict chains across integral extensions. The triangular substitution of
Noether normalization reduces a principal quotient to one fewer variable. -/

namespace OrbifoldMordell

open Order

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Incomparability contracts every strict chain of primes to a strict chain. -/
theorem dim_integral_le (f : R →+* S) (hf : f.IsIntegral) :
    ringKrullDim S ≤ ringKrullDim R := by
  letI : Algebra R S := f.toAlgebra
  apply krullDim_le_of_strictMono (PrimeSpectrum.comap f)
  intro x y h
  obtain ⟨le,z,hy,hx⟩ := SetLike.lt_iff_le_and_exists.mp (show x.asIdeal < y.asIdeal from h)
  exact Ideal.comap_lt_comap_of_integral_mem_sdiff (R := R) le ⟨hy,hx⟩ (hf z)

private theorem liftPrimeChain [Algebra R S] [Algebra.IsIntegral R S]
    (hinj : Function.Injective (algebraMap R S)) (p : LTSeries (PrimeSpectrum R)) :
    ∃ q : LTSeries (PrimeSpectrum S), q.length = p.length ∧
      q.last.asIdeal.comap (algebraMap R S) = p.last.asIdeal := by
  by_cases hp : p.length = 0
  · have h : (⊥ : Ideal S).comap (algebraMap R S) ≤ p.last.asIdeal := by
      rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hinj]
      exact bot_le
    obtain ⟨J,_,hJ,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ _ h
    exact ⟨RelSeries.singleton _ ⟨J,hJ⟩,hp.symm,e⟩
  · obtain ⟨q,hq,eq⟩ := liftPrimeChain hinj p.eraseLast
    have H : q.last.asIdeal.comap (algebraMap R S) < p.last.asIdeal := by
      rw [eq]
      exact p.eraseLast_last_rel_last hp
    obtain ⟨J,hJ,hprime,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ _ H.le
    have lt : q.last < (⟨J,hprime⟩ : PrimeSpectrum S) := by
      refine lt_of_le_of_ne hJ ?_
      intro he
      have hj : q.last.asIdeal = J := congrArg PrimeSpectrum.asIdeal he
      exact H.ne (hj ▸ e)
    refine ⟨q.snoc _ lt,?_,?_⟩
    · simp [hq, Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)]
    · rw [RelSeries.last_snoc]
      exact e
termination_by p.length
decreasing_by simp only [RelSeries.eraseLast_length]; omega

/-- Going up preserves dimension for an injective integral ring map. -/
theorem dim_integral_eq (f : R →+* S) (hf : f.IsIntegral) (hi : Function.Injective f) :
    ringKrullDim S = ringKrullDim R := by
  letI : Algebra R S := f.toAlgebra
  letI : Algebra.IsIntegral R S := ⟨hf⟩
  refine le_antisymm (dim_integral_le f hf) ?_
  unfold ringKrullDim krullDim
  apply iSup_le
  intro p
  obtain ⟨q,hq,_⟩ := liftPrimeChain (S := S) hi p
  rw [← hq]
  exact LTSeries.length_le_krullDim q

open Polynomial in
theorem dim_univariate_quotient [IsDomain R] (p : Polynomial R)
    (hu : IsUnit p.leadingCoeff) (hn : ¬ IsUnit p) :
    ringKrullDim (Polynomial R ⧸ Ideal.span {p}) = ringKrullDim R := by
  let J := Ideal.span {p}
  let f := (Ideal.Quotient.mk J).comp (Polynomial.C : R →+* Polynomial R)
  have he : f.IsIntegral :=
    (monic_of_isUnit_leadingCoeff_inv_smul hu).quotient_isIntegral (I := J)
      (Submodule.smul_of_tower_mem _ _ (Ideal.subset_span (Set.mem_singleton p)))
  apply dim_integral_eq f he
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra h
  have hdvd : p ∣ Polynomial.C x := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  have hdeg := natDegree_le_of_dvd hdvd (Polynomial.C_ne_zero.mpr h)
  rw [natDegree_C, Nat.le_zero] at hdeg
  apply hn
  have e := eq_C_of_natDegree_eq_zero hdeg
  rw [e, leadingCoeff_C] at hu
  rw [e]
  exact hu.map _

end OrbifoldMordell

namespace OrbifoldMordell

open Order MvPolynomial
open private NoetherNormalization.T NoetherNormalization.T_leadingcoeff_isUnit
  from Mathlib.RingTheory.NoetherNormalization

variable {F : Type*} [Field F]

set_option synthInstance.maxHeartbeats 120000 in
/-- The triangular automorphism from the proof of Noether normalization
makes the leading coefficient a unit. The hypersurface ring is then an
integral extension of a polynomial ring in one fewer variable. -/
theorem dim_hypersurface_step {n : ℕ} (p : MvPolynomial (Fin (n+1)) F)
    (hp : p ≠ 0) (hn : ¬ IsUnit p) :
    ringKrullDim (MvPolynomial (Fin (n+1)) F ⧸ Ideal.span {p}) =
      ringKrullDim (MvPolynomial (Fin n) F) := by
  let e := (NoetherNormalization.T p).trans (MvPolynomial.finSuccEquiv F n)
  have he : IsUnit (e p).leadingCoeff := NoetherNormalization.T_leadingcoeff_isUnit p hp
  have hn' : ¬ IsUnit (e p) := fun h => hn (by simpa using h.map e.symm)
  let E := Ideal.quotientEquiv (Ideal.span {p}) (Ideal.span {e p}) e.toRingEquiv (by
    rw [Ideal.map_span, Set.image_singleton]
    rfl)
  exact (ringKrullDim_eq_of_ringEquiv E).trans (dim_univariate_quotient _ he hn')

private theorem dim_le_of_principal_quotients {R : Type*} [CommRing R] (n : ℕ)
    (h : ∀ p : R, p ≠ 0 → ¬ IsUnit p → ringKrullDim (R ⧸ Ideal.span {p}) ≤ n) :
    ringKrullDim R ≤ (↑(n+1 : ℕ) : WithBot ℕ∞) := by
  unfold ringKrullDim krullDim
  apply iSup_le
  intro l
  by_cases hl : l.length = 0
  · rw [hl]
    exact_mod_cast Nat.zero_le _
  let m : LTSeries (PrimeSpectrum R) := l.tail hl
  have hm : l.head < m.head := by
    change l 0 < (l.tail hl).head
    rw [RelSeries.head_tail]
    apply l.strictMono
    show (0 : ℕ) < 1 % (l.length+1)
    rw [Nat.mod_eq_of_lt (by omega)]
    decide
  obtain ⟨_,p,hp,hp'⟩ := SetLike.lt_iff_le_and_exists.mp
    (show l.head.asIdeal < m.head.asIdeal from hm)
  have hn : ¬ IsUnit p := fun u => m.head.isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ hp u)
  have hd := h p (fun e => hp' (e.symm ▸ l.head.asIdeal.zero_mem)) hn
  rw [ringKrullDim_quotient] at hd
  let f : Fin (m.length+1) → PrimeSpectrum.zeroLocus (R := R) (Ideal.span {p}) :=
    fun i => ⟨m i, (Ideal.span_singleton_le_iff_mem _).mpr
      (show p ∈ (m i).asIdeal from (show m.head.asIdeal ≤ (m i).asIdeal from
        m.monotone (Fin.zero_le i)) hp)⟩
  have hf : StrictMono f := fun _ _ hij => m.strictMono hij
  have hlen : (m.length : WithBot ℕ∞) ≤ n :=
    (LTSeries.length_le_krullDim (LTSeries.mk _ f hf)).trans hd
  have hle : l.length - 1 ≤ n := by exact_mod_cast hlen
  exact_mod_cast (show l.length ≤ n+1 by omega)

/-- Krull dimension of affine n-space over a field. -/
theorem dim_polynomial_field (F : Type*) [Field F] (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) F) = n := by
  induction n with
  | zero =>
    rw [ringKrullDim_mvPolynomial_of_isEmpty, ringKrullDim, krullDim_eq_zero, Nat.cast_zero]
  | succ n ih =>
    apply le_antisymm
    · exact dim_le_of_principal_quotients n fun p hp hn =>
        ((dim_hypersurface_step p hp hn).trans ih).le
    · have h := ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R := F) (Fin (n+1))
      have hF : ringKrullDim F = 0 := krullDim_eq_zero
      simpa only [hF, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] using h

/-- Dimension of an arbitrary nonempty affine hypersurface over a field,
with nonzero and nonunit equation in n+1 variables. -/
theorem dim_hypersurface {ι : Type} [Fintype ι] {n : ℕ} (hc : Fintype.card ι = n+1)
    (p : MvPolynomial ι F) (hp : p ≠ 0) (hn : ¬ IsUnit p) :
    ringKrullDim (MvPolynomial ι F ⧸ Ideal.span {p}) = n := by
  let e := renameEquiv F (Fintype.equivFinOfCardEq hc)
  let E := Ideal.quotientEquiv (Ideal.span {p}) (Ideal.span {e p}) e.toRingEquiv (by
    rw [Ideal.map_span, Set.image_singleton]
    rfl)
  have he : e p ≠ 0 := fun h => hp (e.injective (h.trans (map_zero e).symm))
  have hn' : ¬ IsUnit (e p) := fun h => hn (by simpa using h.map e.symm)
  rw [ringKrullDim_eq_of_ringEquiv E, dim_hypersurface_step _ he hn', dim_polynomial_field]

end OrbifoldMordell
