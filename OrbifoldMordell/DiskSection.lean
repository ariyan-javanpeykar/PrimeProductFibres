import OrbifoldMordell.IntersectionGrowth

namespace OrbifoldMordell

universe u
open IsLocalRing
section
variable {R : Type u} [CommRing R]

theorem mem_add_generator {I : Ideal R} {b y : R} :
    y ∈ I ⊔ Ideal.span {b} ↔ ∃ z, y - z*b ∈ I := by
  simpa only [cutPower_one,pow_one] using (cutPower_mem (I := I) (z := y) (b := b) (n := 1))

/-- If the two successive sections are integral and t is nonzero
on the second, the cutting parameter is regular modulo t on the first. -/
theorem regularMod_of_prime_sections {I : Ideal R} {b t : R} (hi : I.IsPrime)
    (hb : b ∉ I) (hj : (I ⊔ Ideal.span {b}).IsPrime) (ht : t ∉ I ⊔ Ideal.span {b}) :
    RegularMod (I ⊔ Ideal.span {t}) b := by
  intro y hy
  obtain ⟨z,hz⟩ := mem_add_generator.mp hy
  have H : z*t ∈ I ⊔ Ideal.span {b} := mem_add_generator.mpr ⟨y,by
    simpa only [neg_sub] using I.neg_mem hz⟩
  obtain ⟨w,hw⟩ := mem_add_generator.mp ((hj.mem_or_mem H).resolve_right ht)
  refine mem_add_generator.mpr ⟨w,(hi.mem_or_mem (y := b) ?_).resolve_right hb⟩
  convert I.add_mem hz (I.mul_mem_right t hw) using 1
  ring

variable [IsLocalRing R] [IsNoetherianRing R]

private theorem residual_chain (I : Ideal R) (a : Finset R) (v : R)
    (hm : maximalIdeal R = (I ⊔ Ideal.span (a : Set R)) ⊔ Ideal.span {v})
    (s : LTSeries (PrimeSpectrum R)) (hi : I ≤ s.head.asIdeal) (hl : a.card+1 ≤ s.length) :
    I.IsPrime ∧ s.length = a.card+1 := by
  classical
  have H : maximalIdeal R = I ⊔ Ideal.span ((insert v a : Finset R) : Set R) := by
    rw [hm,Finset.coe_insert,Ideal.span_insert]
    ac_rfl
  have he := le_antisymm (parameter_chain_bound I _ H s hi) ((Finset.card_insert_le v a).trans hl)
  have he' := parameter_chain_head I _ H s hi he
  exact ⟨he'.symm ▸ s.head.isPrime,le_antisymm (he.le.trans (Finset.card_insert_le _ _)) hl⟩

/-- Cut a regular local ring successively by all but one parameter.
At each cut the equation t remains nonzero in the integral section. -/
theorem slice_generators (I : Ideal R) (a : Finset R) (v t : R)
    (hm : maximalIdeal R = (I ⊔ Ideal.span (a : Set R)) ⊔ Ideal.span {v})
    (s : LTSeries (PrimeSpectrum R)) (hi : I ≤ s.head.asIdeal) (hl : a.card+1 ≤ s.length)
    (ht : t ∉ I ⊔ Ideal.span (a : Set R)) {D : AddSubmonoid ℕ}
    (hD : GenericLengthsIn (I ⊔ Ideal.span {t}) D) :
    (I ⊔ Ideal.span (a : Set R)).IsPrime ∧
      GenericLengthsIn ((I ⊔ Ideal.span (a : Set R)) ⊔ Ideal.span {t}) D := by
  classical
  induction a using Finset.induction_on generalizing I s with
  | empty =>
    have H := (residual_chain I ∅ v hm s hi hl).1
    rw [Finset.coe_empty,Ideal.span_empty,sup_bot_eq]
    exact ⟨H,hD⟩
  | @insert x a hx ih =>
    obtain ⟨hp,he⟩ := residual_chain I _ v hm s hi hl
    rw [Finset.coe_insert,Ideal.span_insert,← sup_assoc] at hm ht ⊢
    rw [Finset.card_insert_of_not_mem hx] at he
    have H : maximalIdeal R = (I ⊔ Ideal.span {x}) ⊔
        Ideal.span ((insert v a : Finset R) : Set R) := by
      rw [hm,Finset.coe_insert,Ideal.span_insert]
      ac_rfl
    have H' : maximalIdeal R = I ⊔ Ideal.span ((insert x (insert v a) : Finset R) : Set R) := by
      rw [H,Finset.coe_insert x,Ideal.span_insert x,sup_assoc]
    have h1 := (parameter_chain_bound _ _ H' s hi).trans (Finset.card_insert_le _ _)
    have h2 := Finset.card_insert_le v a
    obtain ⟨hxp,q,hq,_,hjq⟩ := parameter_chain_step I _ x H s hi (by omega)
    have hq' : a.card+1 ≤ q.length := by omega
    have hj := (residual_chain _ a v hm q hjq hq').1
    have hr := regularMod_of_prime_sections hp (fun h => hxp (hi h)) hj
      (show t ∉ I ⊔ Ideal.span {x} from fun h => ht (Submodule.mem_sup_left h))
    apply ih _ hm q hjq hq' ht
    rw [sup_right_comm]
    exact hD.cut hr

end
section
variable {R : Type u} [CommRing R] [IsLocalRing R] {k : Type*} [Field k]
open PowerSeries

/-- On a section whose local parameter maps to X, divisibility of
the image detects divisibility on the section up to the given precision. -/
theorem lift_divisibility (J : Ideal R) (v : R)
    (hm : maximalIdeal R = J ⊔ Ideal.span {v})
    (φ : R →+* PowerSeries k) (hv : φ v = X) {N : ℕ}
    (hJ : ∀ z ∈ J, X^N ∣ φ z) (n : ℕ) (hn : n ≤ N)
    (y : R) (hy : X^n ∣ φ y) : y ∈ cutPower J v n := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    have hy' : y ∈ maximalIdeal R := by
      by_contra h
      exact X_irreducible.not_isUnit (isUnit_of_dvd_unit
        ((dvd_pow_self _ (Nat.succ_ne_zero n)).trans hy)
        ((not_mem_maximalIdeal.mp h).map φ))
    rw [hm] at hy'
    obtain ⟨z,hz⟩ := mem_add_generator.mp hy'
    have hz' := (pow_dvd_pow X hn).trans (hJ _ hz)
    rw [map_sub,map_mul,hv] at hz'
    have hd : X^(n+1) ∣ φ z * X := by simpa using dvd_sub hy hz'
    rw [pow_succ,mul_dvd_mul_iff_right X_ne_zero] at hd
    obtain ⟨w,hw⟩ := cutPower_mem.mp (ih (by omega) z hd)
    refine cutPower_mem.mpr ⟨w,?_⟩
    convert J.add_mem hz (J.mul_mem_right v hw) using 1
    ring

/-- Agreement to order e+1 identifies the principal ideal on the
one-dimensional section, including its scheme-theoretic multiplicity. -/
theorem final_section_equation (J : Ideal R) (v t : R)
    (hm : maximalIdeal R = J ⊔ Ideal.span {v}) (φ : R →+* PowerSeries k)
    (hv : φ v = X) {e : ℕ} (ht : φ t = X^e) (hJ : ∀ z ∈ J, X^(e+1) ∣ φ z) :
    J ⊔ Ideal.span {t} = cutPower J v e := by
  have H := lift_divisibility J v hm φ hv hJ (e+1) le_rfl (t-v^e) (by simp [ht,hv])
  obtain ⟨a,ha⟩ := cutPower_mem.mp H
  have hu : IsUnit (1+a*v) := by
    apply not_mem_maximalIdeal.mp
    intro h
    have H' : v ∈ maximalIdeal R := hm.symm ▸
      Submodule.mem_sup_right (Ideal.mem_span_singleton_self v)
    have h1 := (maximalIdeal R).sub_mem h ((maximalIdeal R).mul_mem_left a H')
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr (by simp at h1))
  have hz : t - (1+a*v)*v^e ∈ J := by
    convert ha using 1
    ring
  unfold cutPower
  rw [← Ideal.span_singleton_mul_left_unit hu (v^e)]
  apply le_antisymm
  · exact sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr
      (mem_add_generator.mpr ⟨1,by simpa using hz⟩))
  · exact sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr
      (mem_add_generator.mpr ⟨1,by simpa only [one_mul,neg_sub] using J.neg_mem hz⟩))

/-- If the disk already carries a parameter v of order one, a regular
sequence of approximating equations computes its contact degree. -/
theorem degree_of_slice [IsNoetherianRing R] (a : Finset R) (v t : R)
    (hm : maximalIdeal R = Ideal.span (a : Set R) ⊔ Ideal.span {v})
    (s : LTSeries (PrimeSpectrum R)) (hl : a.card+1 ≤ s.length)
    (φ : R →+* PowerSeries k) (hv : φ v = X) {e : ℕ} (ht : φ t = X^e)
    (ha : ∀ z ∈ a, X^(e+1) ∣ φ z) {D : AddSubmonoid ℕ}
    (hD : GenericLengthsIn (Ideal.span {t}) D) : e ∈ D := by
  let J := Ideal.span (a : Set R)
  have hJ : ∀ z ∈ J, X^(e+1) ∣ φ z := by
    have H : J ≤ Ideal.comap φ (Ideal.span {X^(e+1)}) :=
      Ideal.span_le.mpr fun z hz => Ideal.mem_span_singleton.mpr (ha z hz)
    exact fun z hz => Ideal.mem_span_singleton.mp (H hz)
  have ht' : t ∉ J := by
    intro h
    have H := hJ _ h
    rw [ht,pow_dvd_pow_iff X_ne_zero X_irreducible.not_isUnit] at H
    omega
  have H := slice_generators ⊥ a v t (by rw [bot_sup_eq];exact hm) s bot_le hl
    (by rw [bot_sup_eq];exact ht') (D := D) (by rwa [bot_sup_eq])
  rw [bot_sup_eq] at H
  have hp : J.IsPrime := H.1
  have hd : GenericLengthsIn (J ⊔ Ideal.span {t}) D := H.2
  have he := final_section_equation J v t hm φ hv ht hJ
  rw [he] at hd
  by_cases h0 : e = 0
  · rw [h0]; exact D.zero_mem
  have hv' : v ∉ J := by
    intro h
    have H' : t ∈ cutPower J v e := he ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self t)
    have hle : cutPower J v e ≤ J := sup_le le_rfl ((Ideal.span_singleton_le_iff_mem _).mpr
      (J.pow_mem_of_mem h e (Nat.pos_of_ne_zero h0)))
    exact ht' (hle H')
  have hr : RegularMod J v := fun _ h => (hp.mem_or_mem h).resolve_right hv'
  have hmin : maximalIdeal R ∈ (cutPower J v e).minimalPrimes := by
    refine ⟨⟨inferInstance,?_⟩,?_⟩
    · rw [hm]
      exact sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.mem_span_singleton.mpr (dvd_pow_self _ h0))) J
    · rintro Q ⟨hq,hQ⟩ _
      rw [hm]
      exact sup_le (le_sup_left.trans hQ) ((Ideal.span_singleton_le_iff_mem _).mpr
        (hq.mem_of_pow_mem e (hQ (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)))))
  have h := hd _ hmin
  rw [hr.colengthAt_power,← hm,colengthAt_self,mul_one,ENat.toNat_coe] at h
  exact h

end
end OrbifoldMordell
