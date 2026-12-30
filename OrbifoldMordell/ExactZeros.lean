import OrbifoldMordell.LinearSystem
import OrbifoldMordell.Multiplicity

/-! The local comparison of exact pole bounds and the zero divisor of a
reciprocal in Theorem B. The eventual pole bounds and existence of local
uniformizers are explicit inputs to the last result. -/

namespace OrbifoldMordell

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u

/-- At a point with a uniformizer, attaining the pole bound n+1 makes
the reciprocal a generator of precisely the (n+1)-st power of the maximal ideal. -/
theorem inverse_exact_order {R L : Type*} [CommRing R] [IsLocalRing R] [Field L]
    (a : R →+* L) (inj : Function.Injective a) {w : R} (hw : w ≠ 0)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span {w}) {f : L} {n : ℕ}
    (hi : ∀ b ∈ IsLocalRing.maximalIdeal R ^ (n+1), a b * f ∈ a.range)
    (lo : ¬ ∀ b ∈ IsLocalRing.maximalIdeal R ^ n, a b * f ∈ a.range) :
    ∃ b : R, a b = f⁻¹ ∧ Ideal.span {b} = IsLocalRing.maximalIdeal R ^ (n+1) := by
  rw [hm, Ideal.span_singleton_pow] at hi lo ⊢
  obtain ⟨z,hz⟩ := hi _ (Ideal.subset_span (Set.mem_singleton _))
  have hw' : a w ≠ 0 := fun h => hw (inj (h.trans (map_zero a).symm))
  have hu : IsUnit z := by
    apply IsLocalRing.not_mem_maximalIdeal.mp
    rw [hm, Ideal.mem_span_singleton]
    rintro ⟨y,hy⟩
    rw [hy, map_mul, pow_succ', map_mul, mul_assoc] at hz
    have e := mul_left_cancel₀ hw' hz
    apply lo
    intro b hb
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hb
    exact ⟨q*y, by rw [map_mul, e, map_mul]; ring⟩
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  refine ⟨v * w^(n+1),?_,?_⟩
  · apply eq_inv_of_mul_eq_one_left
    rw [map_mul, mul_assoc, ← hz, ← map_mul, mul_comm v z, hv, map_one]
  · exact Ideal.span_singleton_mul_left_unit (isUnit_of_mul_eq_one_right _ _ hv) _

variable {K : Type u} [Field K] {C : Scheme.{u}} [IsIntegral C] (π : C ⟶ Spec (.of K))

/-- The zero divisor of a nonzero rational function, in local equations.
Away from the support this permits poles. -/
def ExactZeros (D : Boundary C) (m : ℕ) (s : C.functionField) : Prop :=
  s ≠ 0 ∧
  (∀ i : D.support, let R := C.presheaf.stalk i.val.val
                    ∃ b : R, algebraMap R C.functionField b = s ∧
                      Ideal.span {b} = IsLocalRing.maximalIdeal R ^ m) ∧
  ∀ x : {c : C // IsClosed ({c} : Set C)}, x ∉ D.support →
    let R := C.presheaf.stalk x.val
    ∀ b ∈ IsLocalRing.maximalIdeal R, algebraMap R C.functionField b ≠ s

/-- The precise local input about marked stalks required below. -/
def HasUniformizers (D : Boundary C) : Prop :=
  ∀ i : D.support, ∃ w : C.presheaf.stalk i.val.val, w ≠ 0 ∧
    IsLocalRing.maximalIdeal (C.presheaf.stalk i.val.val) = Ideal.span {w}

theorem reciprocal_exactZeros (D : Boundary C) (hD : D.support.Nonempty)
    (hw : HasUniformizers D)
    (n : ℕ) {f : C.functionField} (hf : f ∈ boundedPoles π D (n+1))
    (ha : ∀ i : D.support, f ∉ poleBound π i.val.val n) :
    ExactZeros D (n+1) f⁻¹ := by
  classical
  letI := functionScalars π
  obtain ⟨x,hx⟩ := hD
  have hn : f ≠ 0 := by
    intro e
    exact ha ⟨x,hx⟩ (e.symm ▸ (poleBound π x.val n).zero_mem)
  unfold boundedPoles at hf
  have H := (Submodule.mem_iInf _).mp hf
  refine ⟨inv_ne_zero hn,?_,?_⟩
  · intro i
    have hu := H i.val
    rw [if_pos i.property] at hu
    let R := C.presheaf.stalk i.val.val
    obtain ⟨w,hn,hm⟩ := hw i
    exact inverse_exact_order (algebraMap R C.functionField) (IsFractionRing.injective _ _)
      hn hm hu (ha i)
  · intro y hy
    let R := C.presheaf.stalk y.val
    let a := algebraMap R C.functionField
    have h := H y
    rw [if_neg hy] at h
    change ∀ b ∈ IsLocalRing.maximalIdeal R ^ 0, a b * f ∈ a.range at h
    obtain ⟨z,hz⟩ := h 1 (by simp)
    rw [map_one, one_mul] at hz
    intro _ b hb e
    have hb' : a b = f⁻¹ := e
    have he : b * z = (1 : R) := by
      apply IsFractionRing.injective R C.functionField
      change a (b*z) = a 1
      rw [map_mul, hz, hb', inv_mul_cancel₀ hn, map_one]
    exact (IsLocalRing.not_mem_maximalIdeal.mpr (isUnit_of_mul_eq_one _ _ he)) hb

/-- After finite avoidance the reciprocal has the desired zero divisor over
the ground field, and it cannot be a constant function. -/
theorem exists_exactZeros_of_pole_bounds [Infinite K] (D : Boundary C) (hD : D.support.Nonempty)
    (hw : HasUniformizers D)
    (n : ℕ) (h : ∀ i : D.support, ∃ f ∈ boundedPoles π D (n+1), f ∉ poleBound π i.val.val n) :
    letI := functionScalars π
    ∃ s : C.functionField, ExactZeros D (n+1) s ∧ s ∉ (algebraMap K C.functionField).range := by
  letI := functionScalars π
  obtain ⟨f,hf,ha⟩ := exists_simultaneous_poles π D n h
  refine ⟨f⁻¹,reciprocal_exactZeros π D hD hw n hf ha,?_⟩
  obtain ⟨x,hx⟩ := hD
  rintro ⟨k,hk⟩
  apply ha ⟨x,hx⟩
  have hu : (1 : C.functionField) ∈ poleBound π x.val n := by
    intro b _
    exact ⟨b,by simp⟩
  have hv := (poleBound π x.val n).smul_mem k⁻¹ hu
  rw [Algebra.smul_def, mul_one, map_inv₀, hk, inv_inv] at hv
  exact hv

/-- The arithmetic choice of a sufficiently large pole bound coprime to d
and the passage from independent sections to a single nonconstant parameter.
The two inputs concern the stalks and eventual pole bounds on the given curve. -/
theorem exists_parameter_of_eventual_bounds [Infinite K] (D : Boundary C) {g d : ℕ}
    (hg : g ≤ 1) (hlog : positiveLogDegree π D g) (hd : 0 < d)
    (hw : HasUniformizers D)
    (h : ∃ N : ℕ, ∀ n ≥ N, ∀ i : D.support,
      ∃ f ∈ boundedPoles π D (n+1), f ∉ poleBound π i.val.val n) :
    letI := functionScalars π
    ∀ B : ℕ, ∃ m ≥ B, 0 < m ∧ m.Coprime d ∧
      ∃ s : C.functionField, ExactZeros D m s ∧ s ∉ (algebraMap K C.functionField).range := by
  obtain ⟨N,hN⟩ := h
  intro B
  obtain ⟨m,hm,hc⟩ := exists_large_coprime (B+N+1) d hd
  cases m with
  | zero => omega
  | succ n =>
    exact ⟨n+1,by omega,Nat.succ_pos _,hc,
      exists_exactZeros_of_pole_bounds π D (support_nonempty hg hlog) hw n (hN n (by omega))⟩

end OrbifoldMordell
