import OrbifoldMordell.PrimeFiltration

namespace OrbifoldMordell

/-- Linear growth with bounded error. The values are extended naturals,
so finiteness is part of the upper estimate. -/
def LinearGrowth (f : ℕ → ℕ∞) (d : ℕ) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, f n ≤ ↑(n*d+C) ∧ ↑(n*d) ≤ f n + C

namespace LinearGrowth

variable {f g : ℕ → ℕ∞} {d e : ℕ}

theorem exact (h : ∀ n, f n = ↑(n*d)) : LinearGrowth f d :=
  ⟨0,fun n => by simp [h]⟩

theorem bounded (C : ℕ) (h : ∀ n, f n ≤ ↑C) : LinearGrowth f 0 :=
  ⟨C,fun n => by simp [h n]⟩

theorem add (hf : LinearGrowth f d) (hg : LinearGrowth g e) :
    LinearGrowth (fun n => f n + g n) (d+e) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C+D,fun n => ⟨?_,?_⟩⟩
  · rw [mul_add,add_add_add_comm,Nat.cast_add (n*d+C)]
    exact add_le_add (hC n).1 (hD n).1
  · rw [mul_add,Nat.cast_add,Nat.cast_add,add_add_add_comm]
    exact add_le_add (hC n).2 (hD n).2

/-- A fixed shift of the lower estimate does not change the slope. -/
theorem squeeze (hg : LinearGrowth g d) (N : ℕ)
    (hu : ∀ n, f n ≤ g n) (hl : ∀ n, g n ≤ f (n+N)) :
    LinearGrowth f d := by
  obtain ⟨C,hC⟩ := hg
  refine ⟨C + N*d,fun n => ⟨?_,?_⟩⟩
  · exact (hu n).trans ((hC n).1.trans (ENat.coe_le_coe.mpr (by omega)))
  · by_cases h : N ≤ n
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [add_mul,Nat.cast_add,Nat.cast_add,← add_assoc]
      exact add_le_add ((hC r).2.trans (add_le_add (hl r) le_rfl)) le_rfl
    · have h' : n*d ≤ C+N*d := (Nat.mul_le_mul_right _ (le_of_not_ge h)).trans
        (Nat.le_add_left _ _)
      exact (ENat.coe_le_coe.mpr h').trans (le_add_self)

theorem slope_le (hf : LinearGrowth f d) (hg : LinearGrowth f e) : d ≤ e := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  let n := D+C+1
  have H := (hC n).2.trans (add_le_add (hD n).1 le_rfl)
  rw [← Nat.cast_add] at H
  have H' := ENat.coe_le_coe.mp H
  by_contra! h
  have h' := Nat.mul_le_mul_left n h
  rw [Nat.mul_succ] at h'
  omega

theorem unique (hf : LinearGrowth f d) (hg : LinearGrowth f e) : d = e :=
  Nat.le_antisymm (hf.slope_le hg) (hg.slope_le hf)

end LinearGrowth

universe u

section
variable {R : Type u} [CommRing R]

/-- Adjoin a power of b to I. -/
def cutPower (I : Ideal R) (b : R) (n : ℕ) := I ⊔ Ideal.span {b^n}

/-- Multiplication by b is injective on the quotient by I. -/
def RegularMod (I : Ideal R) (b : R) : Prop := ∀ y, y*b ∈ I → y ∈ I

@[simp] theorem cutPower_zero (I : Ideal R) (b : R) : cutPower I b 0 = ⊤ := by
  simp [cutPower]

@[simp] theorem cutPower_one (I : Ideal R) (b : R) : cutPower I b 1 = I ⊔ Ideal.span {b} := by
  simp [cutPower]

theorem cutPower_mem {I : Ideal R} {b z : R} {n : ℕ} :
    z ∈ cutPower I b n ↔ ∃ y, z - y*b^n ∈ I := by
  constructor
  · intro h
    obtain ⟨x,hx,c,hc,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hc
    exact ⟨a,by rw [mul_comm a];simpa⟩
  · rintro ⟨y,hy⟩
    exact Submodule.mem_sup.mpr ⟨_,hy,_,Ideal.mem_span_singleton.mpr (dvd_mul_left _ y),
      sub_add_cancel _ _⟩

theorem RegularMod.colon_power {I : Ideal R} {b : R} (h : RegularMod I b) (n : ℕ) :
    (cutPower I b (n+1)).colon (Ideal.span {b}) = cutPower I b n := by
  ext z
  rw [Ideal.mem_colon_singleton,cutPower_mem,cutPower_mem]
  simp only [pow_succ,← mul_assoc,← sub_mul]
  exact ⟨fun ⟨y,hy⟩ => ⟨y,h _ hy⟩,fun ⟨y,hy⟩ => ⟨y,I.mul_mem_right _ hy⟩⟩

theorem colengthAt_split (P : Ideal R) [P.IsPrime] (I : Ideal R) (a : R) :
    colengthAt P I = colengthAt P (I.colon (Ideal.span {a})) +
      colengthAt P (I ⊔ Ideal.span {a}) :=
  colength_split_map _ (localization_preservesColons P.primeCompl (Localization.AtPrime P)) I a

theorem RegularMod.colengthAt_power {I : Ideal R} {b : R} (h : RegularMod I b)
    (P : Ideal R) [P.IsPrime] (n : ℕ) :
    colengthAt P (cutPower I b n) = n * colengthAt P (I ⊔ Ideal.span {b}) := by
  induction n with
  | zero => simp [colengthAt,Ideal.map_top,Order.coheight_top]
  | succ n ih =>
    have he : cutPower I b (n+1) ⊔ Ideal.span {b} = I ⊔ Ideal.span {b} := by
      have hle : Ideal.span {b^(n+1)} ≤ Ideal.span {b} :=
        (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr
          (dvd_pow_self b (Nat.succ_ne_zero _)))
      rw [cutPower,sup_assoc,sup_eq_right.mpr hle]
    rw [colengthAt_split P _ b, h.colon_power, he,ih,Nat.cast_succ,add_mul,one_mul]

/-- The length modulo bⁿ has exactly the slope of the first quotient
when b is regular. -/
theorem RegularMod.growth {I : Ideal R} {b : R} (h : RegularMod I b)
    (P : Ideal R) [P.IsPrime] (hf : colengthAt P (I ⊔ Ideal.span {b}) ≠ ⊤) :
    LinearGrowth (fun n => colengthAt P (cutPower I b n))
      (colengthAt P (I ⊔ Ideal.span {b})).toNat :=
  LinearGrowth.exact fun n => by rw [h.colengthAt_power P n,Nat.cast_mul,ENat.coe_toNat hf]

end

section
variable {R : Type u} [CommRing R]

/-- Stabilization of J : bⁿ. This gives a uniform shift in the
colength estimates for one step of a cyclic filtration. -/
theorem stabilize_colon_power [IsNoetherianRing R] (J : Ideal R) (b : R) :
    ∃ N : ℕ, ∀ n : ℕ, ∀ y, y*b^(n+N) ∈ J → y*b^N ∈ J := by
  let F : ℕ →o Ideal R :=
    { toFun := fun n => J.colon (Ideal.span {b^n})
      monotone' := by
        intro n m h x hx
        rw [Ideal.mem_colon_singleton] at hx ⊢
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
        rw [pow_add,← mul_assoc]
        exact J.mul_mem_right _ hx }
  obtain ⟨N,hN⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) F
  refine ⟨N,fun n y hy => ?_⟩
  have H : y ∈ F (n+N) := Ideal.mem_colon_singleton.mpr hy
  rw [← hN _ (Nat.le_add_left _ _)] at H
  exact Ideal.mem_colon_singleton.mp H

private theorem colon_power_lower (I : Ideal R) (a b : R) (n : ℕ) :
    cutPower (I.colon (Ideal.span {a})) b n ≤ (cutPower I b n).colon (Ideal.span {a}) := by
  intro z hz
  obtain ⟨y,hy⟩ := cutPower_mem.mp hz
  rw [Ideal.mem_colon_singleton] at hy ⊢
  refine cutPower_mem.mpr ⟨y*a,?_⟩
  rw [sub_mul, mul_right_comm y] at hy
  exact hy

/-- The reverse inclusion holds after shifting the exponent by a
constant independent of n. -/
theorem colon_power_upper [IsNoetherianRing R] (I : Ideal R) (a b : R) :
    ∃ N : ℕ, ∀ n : ℕ, (cutPower I b (n+N)).colon (Ideal.span {a}) ≤
      cutPower (I.colon (Ideal.span {a})) b n := by
  let J := I ⊔ Ideal.span {a}
  obtain ⟨N,hN⟩ := stabilize_colon_power J b
  refine ⟨N,fun n z hz => ?_⟩
  obtain ⟨y,hy⟩ := cutPower_mem.mp (Ideal.mem_colon_singleton.mp hz)
  have hza : z*a ∈ J := Submodule.mem_sup_right
    (Ideal.mem_span_singleton.mpr (dvd_mul_left _ _))
  have hyJ : y*b^(n+N) ∈ J := by
    simpa using J.sub_mem hza ((show I ≤ J from le_sup_left) hy)
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp (hN n y hyJ)
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hv
  refine cutPower_mem.mpr ⟨c,Ideal.mem_colon_singleton.mpr ?_⟩
  rw [add_comm n, pow_add, ← mul_assoc, ← he] at hy
  have H := I.add_mem hy (I.mul_mem_right (b^n) hu)
  convert H using 1
  ring

end

section
variable {R : Type u} [CommRing R]

open scoped Classical in
/-- Slope contributed by the prime factor R/Q at P. If b lies in Q
then all its quotients by positive powers of b have bounded length. -/
noncomputable def cutWeight (P : Ideal R) [P.IsPrime] (b : R) (Q : Ideal R) : ℕ :=
  if b ∈ Q then 0 else (colengthAt P (Q ⊔ Ideal.span {b})).toNat

theorem prime_cut_growth (P : Ideal R) [P.IsPrime] (b : R) (Q : Ideal R) (hq : Q.IsPrime)
    (hf : colengthAt P (Q ⊔ Ideal.span {b}) ≠ ⊤) :
    LinearGrowth (fun n => colengthAt P (cutPower Q b n)) (cutWeight P b Q) := by
  classical
  unfold cutWeight
  split_ifs with h
  · have H : Q ⊔ Ideal.span {b} = Q := sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h)
    rw [H] at hf
    apply LinearGrowth.bounded (colengthAt P Q).toNat
    intro n
    rw [ENat.coe_toNat hf]
    exact colengthAt_anti P (show Q ≤ cutPower Q b n from le_sup_left)
  · have hr : RegularMod Q b := fun _ h' => (hq.mem_or_mem h').resolve_right h
    exact hr.growth P hf

/-- Add up the slopes of a cyclic prime filtration. The colon
estimates account for possible failure of exactness after restriction
to a thickening bⁿ = 0. -/
theorem PrimeFiltration.growth [IsNoetherianRing R] {I : Ideal R} {ps : List (Ideal R)}
    (h : PrimeFiltration I ps) (P : Ideal R) [P.IsPrime] (b : R)
    (hf : colengthAt P (I ⊔ Ideal.span {b}) ≠ ⊤) :
    LinearGrowth (fun n => colengthAt P (cutPower I b n)) (ps.map (cutWeight P b)).sum := by
  induction h with
  | top =>
    apply LinearGrowth.exact
    intro n
    simp [cutPower,colengthAt,Ideal.map_top,Order.coheight_top]
  | @step J a hp qs _ ih =>
    let Q := J.colon (Ideal.span {a})
    let K := J ⊔ Ideal.span {a}
    have hf' (U : Ideal R) (hu : J ≤ U) : colengthAt P (U ⊔ Ideal.span {b}) ≠ ⊤ :=
      ne_top_of_le_ne_top hf (colengthAt_anti P (sup_le_sup_right hu _))
    have hg := prime_cut_growth P b Q hp (hf' Q (fun _ hz =>
      Ideal.mem_colon_singleton.mpr (J.mul_mem_right _ hz)))
    obtain ⟨N,hN⟩ := colon_power_upper J a b
    have H := hg.squeeze (f := fun n => colengthAt P ((cutPower J b n).colon (Ideal.span {a})))
      N (fun n => colengthAt_anti P (colon_power_lower J a b n))
      (fun n => colengthAt_anti P (hN n))
    have he (n : ℕ) : colengthAt P (cutPower J b n) =
        colengthAt P ((cutPower J b n).colon (Ideal.span {a})) +
        colengthAt P (cutPower K b n) := by
      rw [colengthAt_split P _ a]
      simp only [cutPower,K,sup_right_comm]
    rw [List.map_cons,List.sum_cons]
    simp_rw [he]
    exact H.add (ih (hf' K le_sup_left))

/-- The local length of a regular cut is the sum of the slopes of
the cyclic prime factors with their actual repetitions. -/
theorem PrimeFiltration.length_of_cut [IsNoetherianRing R] {I : Ideal R} {ps : List (Ideal R)}
    (h : PrimeFiltration I ps) (P : Ideal R) [P.IsPrime] {b : R}
    (hb : RegularMod I b) (hp : P ∈ (I ⊔ Ideal.span {b}).minimalPrimes) :
    (colengthAt P (I ⊔ Ideal.span {b})).toNat = (ps.map (cutWeight P b)).sum :=
  let hf := finite_colengthAt_minimal _ _ hp
  (hb.growth P hf).unique (h.growth P b hf)

end

section
variable {R : Type u} [CommRing R]

/-- Every length at a minimal prime of I belongs to the chosen
additive submonoid. The local colengths are finite in a Noetherian ring. -/
def GenericLengthsIn (I : Ideal R) (D : AddSubmonoid ℕ) : Prop :=
  ∀ (P : Ideal R) [P.IsPrime], P ∈ I.minimalPrimes → (colengthAt P I).toNat ∈ D

/-- Only minimal primes of the original ideal can give nonzero
contributions to the length at a component of the cut. -/
theorem minimal_of_cutWeight [IsNoetherianRing R] {I P Q : Ideal R} [P.IsPrime]
    (hq : Q.IsPrime) (hi : I ≤ Q) {b : R}
    (hp : P ∈ (I ⊔ Ideal.span {b}).minimalPrimes) (hw : cutWeight P b Q ≠ 0) :
    Q ∈ I.minimalPrimes := by
  classical
  by_cases hb : b ∈ Q
  · exact (hw (by simp [cutWeight,hb])).elim
  have hbp := (Ideal.span_singleton_le_iff_mem P).mp (le_sup_right.trans hp.1.2)
  have hqp : Q < P := by
    refine lt_iff_le_not_le.mpr ⟨?_,fun h => hb (h hbp)⟩
    by_contra hn
    have H := colengthAt_zero (P := P) (I := Q ⊔ Ideal.span {b})
      (fun he => hn (le_sup_left.trans he))
    exact hw (by simp [cutWeight,hb,H])
  refine ⟨⟨hq,hi⟩,?_⟩
  rintro T ⟨ht,hit⟩ htq
  by_contra hn
  have hlt : T < Q := lt_iff_le_not_le.mpr ⟨htq,hn⟩
  obtain ⟨J,hj,htj,hjp,hbj⟩ := prime_between_after_cut hlt hqp hbp
  exact (not_le_of_gt hjp) (hp.2 ⟨hj,sup_le (hit.trans htj.le)
    ((Ideal.span_singleton_le_iff_mem J).mpr hbj)⟩ hjp.le)

/-- Intersection with a nonzerodivisor gives a nonnegative integral
combination of generic lengths. This formulation allows repeated cuts
without assuming a factorial ring or a normal-crossings divisor. -/
theorem GenericLengthsIn.cut [IsNoetherianRing R] {I : Ideal R} {D : AddSubmonoid ℕ}
    (h : GenericLengthsIn I D) {b : R} (hb : RegularMod I b) :
    GenericLengthsIn (I ⊔ Ideal.span {b}) D := by
  classical
  intro P hp hP
  obtain ⟨ps,H⟩ := exists_primeFiltration I
  rw [H.length_of_cut P hb hP,Finset.sum_list_map_count]
  apply D.sum_mem
  intro Q hQ
  by_cases h0 : cutWeight P b Q = 0
  · rw [h0,smul_zero]; exact D.zero_mem
  have hQ' := H.mem (List.mem_toFinset.mp hQ)
  haveI := hQ'.1
  have hmin := minimal_of_cutWeight hQ'.1 hQ'.2 hP h0
  have hx := h Q hmin
  rw [H.count_eq_colengthAt Q hmin,ENat.toNat_coe] at hx
  simpa only [smul_eq_mul,mul_comm (cutWeight P b Q)] using D.nsmul_mem hx (cutWeight P b Q)

end
end OrbifoldMordell
