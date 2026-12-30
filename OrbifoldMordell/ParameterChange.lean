import OrbifoldMordell.Transverse

namespace OrbifoldMordell

section Coordinates
open PowerSeries
variable {k : Type*} [Field k]

/-- Expand in a nonzero parameter that generates the kernel of a
k-rational point on a domain. Completeness of the domain is unnecessary. -/
theorem uniformizer_expansion {R : Type*} [CommRing R] [IsDomain R]
    (ι : k →+* R) (c : R →+* k) (hi : ∀ a, c (ι a) = a)
    (w : R) (hw : w ≠ 0) (hc : c w = 0) (hk : ∀ x, c x = 0 → w ∣ x) :
    ∃ b : R →+* PowerSeries k, b w = X ∧ ∀ a : k, b (ι a) = C k a := by
  have hs (x : R) : ∃ y, x = ι (c x) + w*y := by
    obtain ⟨y,hy⟩ := hk (x - ι (c x)) (by rw [map_sub,hi,sub_self])
    exact ⟨y,sub_eq_iff_eq_add'.mp hy⟩
  choose D hD using hs
  have hu (x y : R) (h : x = ι (c x) + w*y) : D x = y := by
    exact mul_left_cancel₀ hw (add_left_cancel ((hD x).symm.trans h))
  have hDa (x y) : D (x+y) = D x + D y := by
    apply hu
    rw [map_add, map_add, mul_add, add_add_add_comm, ← hD, ← hD]
  have hDc (a : k) : D (ι a) = 0 := by
    apply hu
    rw [hi,mul_zero,add_zero]
  have hDs (a : k) (x) : D (ι a*x) = ι a*D x := by
    apply hu
    rw [map_mul, show c (ι a) = a from hi _, map_mul]
    conv_lhs => rhs; rw [hD x]
    ring
  have hDm (x y) : D (x*y) = ι (c x)*D y + D x*y := by
    apply hu
    rw [map_mul, map_mul]
    calc
      x*y = (ι (c x) + w*D x)*y := by rw [← hD x]
      _ = ι (c x) * y + w * D x * y := add_mul _ _ _
      _ = ι (c x) * (ι (c y) + w*D y) + w * D x * y := by rw [← hD y]
      _ = _ := by ring
  let E (x) : PowerSeries k := PowerSeries.mk fun i => c (D^[i] x)
  have he0 (x) : coeff k 0 (E x) = c x := by simp [E]
  have he (x) (i : ℕ) : coeff k (i+1) (E x) = coeff k i (E (D x)) := by
    simp [E,Function.iterate_succ_apply]
  have hz : E 0 = 0 := by
    have hd0 : D 0 = 0 := by simpa using hDc 0
    ext n
    induction n with
    | zero => simp [he0]
    | succ n ih => rw [he,hd0,ih]; simp
  have ha (x y) : E (x+y) = E x + E y := by
    ext n
    induction n generalizing x y with
    | zero => rw [map_add,he0,he0,he0,map_add]
    | succ n ih => rw [map_add,he,he,he,hDa,ih,map_add]
  have hC (a : k) : E (ι a) = C k a := by
    ext n
    cases n with
    | zero => rw [he0,coeff_zero_C]; exact hi _
    | succ n => rw [he,hDc,hz]; simp
  have hscalar (a : k) (x) : E (ι a*x) = C k a * E x := by
    ext n
    induction n generalizing x with
    | zero => rw [coeff_C_mul,he0,he0,map_mul,show c (ι a) = a from hi _]
    | succ n ih => rw [coeff_C_mul,he,he,hDs,ih,coeff_C_mul]
  have hstep (x) : E x = C k (c x) + X * E (D x) := by
    ext n
    cases n with
    | zero => rw [map_add,coeff_zero_X_mul,add_zero,coeff_zero_C,he0]
    | succ n => rw [map_add,coeff_succ_X_mul,he]; simp
  have hm (x y) : E (x*y) = E x * E y := by
    ext n
    induction n generalizing x with
    | zero => rw [he0,coeff_zero_eq_constantCoeff_apply,map_mul,map_mul]
              rw [← coeff_zero_eq_constantCoeff_apply (E x), ← coeff_zero_eq_constantCoeff_apply (E y), he0,he0]
    | succ n ih =>
      rw [he, hDm, ha, hscalar, map_add, coeff_C_mul, ih]
      conv_rhs => rw [hstep x, add_mul, mul_assoc, map_add, coeff_C_mul, coeff_succ_X_mul, he]
  let b : R →+* PowerSeries k :=
    { toFun := E, map_zero' := hz, map_one' := by simpa using hC 1, map_add' := ha, map_mul' := hm }
  refine ⟨b, ?_, hC⟩
  have hdw : D w = 1 := hu _ _ (by rw [hc,map_zero,zero_add,mul_one])
  change E w = X
  rw [hstep, hc, hdw, show E 1 = 1 from b.map_one]
  simp

/-- Changing the parameter on a formal disk. The map is constructed by
successively dividing off the chosen uniformizer, one digit at a time. -/
theorem parameter_expansion (w : PowerSeries k) (hw : Irreducible w) :
    ∃ b : PowerSeries k →+* PowerSeries k, b w = X ∧ ∀ a : k, b (C k a) = C k a := by
  let c := constantCoeff k
  have hc : c w = 0 := by
    by_contra h
    exact hw.not_isUnit (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h))
  apply uniformizer_expansion (C k) c (fun a => constantCoeff_C a) w hw.ne_zero hc
  intro x hx
  have H : x ∈ IsLocalRing.maximalIdeal (PowerSeries k) := by
    rw [X_irreducible.maximalIdeal_eq, Ideal.mem_span_singleton, X_dvd_iff]
    exact hx
  rwa [hw.maximalIdeal_eq, Ideal.mem_span_singleton] at H

private theorem disk_hom_ext (φ ψ : PowerSeries k →+* PowerSeries k)
    (hc : ∀ a, φ (C k a) = ψ (C k a)) (hx : φ X = ψ X) (h : X ∣ φ X) : φ = ψ := by
  have H (n : ℕ) (x : PowerSeries k) : X ^ n ∣ φ x - ψ x := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      have hd : X ∣ x - C k (constantCoeff k x) := by
        rw [X_dvd_iff, map_sub, constantCoeff_C, sub_self]
      obtain ⟨y,hy⟩ := hd
      rw [sub_eq_iff_eq_add'.mp hy, map_add, map_add, hc, add_sub_add_left_eq_sub,
        map_mul, map_mul, ← hx, ← mul_sub, pow_succ']
      exact mul_dvd_mul h (ih y)
  apply RingHom.ext
  intro x
  apply sub_eq_zero.mp
  ext n
  rw [map_zero]
  exact X_pow_dvd_iff.mp (H (n+1) x) n (Nat.lt_succ_self _)

@[simp] theorem ramifyDisk_C {e : ℕ} (he : 0 < e) (a : k) :
    ramifyDisk k he (C k a) = C k a := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [ramifyDisk_fraction, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, ramify_single, mul_zero]

private theorem disk_unit_order (z : PowerSeries k) (hz : IsUnit z) :
    (HahnSeries.ofPowerSeries ℤ k z).order = 0 := by
  have hn : (HahnSeries.ofPowerSeries ℤ k z).coeff 0 ≠ 0 := by
    rw [← Nat.cast_zero (R := ℤ), HahnSeries.ofPowerSeries_apply_coeff,
      coeff_zero_eq_constantCoeff_apply]
    exact (isUnit_iff_constantCoeff.mp hz).ne_zero
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn)
  by_contra ht
  apply HahnSeries.coeff_order_ne_zero (hz.map (HahnSeries.ofPowerSeries ℤ k)).ne_zero
  generalize he : (HahnSeries.ofPowerSeries ℤ k z).order = i at *
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_notin_range
  rintro ⟨n,rfl⟩
  exact ht (Int.natCast_nonneg n)

/-- Absorb the unit in t = wᵉu and choose a disk coordinate for which
the structure homomorphism sends t to Xᵉ, retaining order one for w. -/
theorem normalize_disk [CharZero k] [IsAlgClosed k] {e : ℕ} (he : 0 < e)
    (f : PowerSeries k →+* PowerSeries k) (hc : ∀ a : k, f (C k a) = C k a)
    (w u : PowerSeries k) (hw : Irreducible w) (hu : IsUnit u) (ht : f X = w^e*u) :
    ∃ b : PowerSeries k →+* PowerSeries k, b.comp f = ramifyDisk k he ∧
      (HahnSeries.ofPowerSeries ℤ k (b w)).order = 1 := by
  obtain ⟨z,hz⟩ := powerSeriesUnitRoot he u hu
  have hzu : IsUnit z := isUnit_of_mul_isUnit_left (y := z ^ (e-1)) (by
    rw [← pow_succ', Nat.sub_add_cancel he, hz]; exact hu)
  obtain ⟨b,hb,hc'⟩ := parameter_expansion (w*z) ((irreducible_mul_isUnit hzu).mpr hw)
  have heq : (b.comp f) X = X^e := by
    rw [RingHom.comp_apply, ht, ← hz, ← mul_pow, map_pow, hb]
  refine ⟨b,disk_hom_ext _ _ (fun a => ?_) (heq.trans (ramifyDisk_X he).symm) ?_,?_⟩
  · rw [RingHom.comp_apply, hc, hc', ramifyDisk_C]
  · rw [heq]
    exact dvd_pow_self _ he.ne'
  · let i := HahnSeries.ofPowerSeries ℤ k
    have H : i (b w) * i (b z) = HahnSeries.single (1 : ℤ) (1 : k) := by
      rw [← map_mul, ← map_mul, hb]
      exact HahnSeries.ofPowerSeries_X
    have hne := left_ne_zero_of_mul (H.trans_ne (HahnSeries.single_ne_zero one_ne_zero))
    have HO := congrArg HahnSeries.order H
    rw [HahnSeries.order_mul hne ((hzu.map b).map i).ne_zero, HahnSeries.order_single one_ne_zero,
      disk_unit_order _ (hzu.map b), add_zero] at HO
    exact HO
end Coordinates

end OrbifoldMordell
