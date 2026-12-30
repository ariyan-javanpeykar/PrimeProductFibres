import OrbifoldMordell.SeparatePlaces

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry

section
variable {K : Type u} [Field K] {C : Scheme.{u}} [IsIntegral C] (π : C ⟶ Spec (.of K))

/-- The rational function is represented by an element of the maximal
ideal at this point. -/
def vanishesAt (x : C) (f : C.functionField) : Prop :=
  ∃ z ∈ maximalIdeal (C.presheaf.stalk x), algebraMap (C.presheaf.stalk x) C.functionField z = f

theorem vanishesAt.regular {x : C} {f : C.functionField} (h : vanishesAt x f) :
    f ∈ regularAt π x := (mem_regularAt π x).mpr ⟨_,h.choose_spec.2⟩

theorem vanishesAt.mul {x : C} {f g : C.functionField} (h : vanishesAt x f)
    (hg : g ∈ regularAt π x) : vanishesAt x (f*g) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,rfl⟩ := (mem_regularAt π x).mp hg
  exact ⟨a*b,Ideal.mul_mem_right _ _ ha,map_mul _ _ _⟩

theorem regularAt_one (x : C) : 1 ∈ regularAt π x :=
  (mem_regularAt π x).mpr ⟨1,map_one _⟩

theorem regularAt_const (x : C) (c : K) :
    letI := functionScalars π
    algebraMap K C.functionField c ∈ regularAt π x := by
  letI := functionScalars π
  letI := stalkScalars π x
  haveI := stalk_function_tower π x
  exact (mem_regularAt π x).mpr ⟨algebraMap K (C.presheaf.stalk x) c,
    (IsScalarTower.algebraMap_apply K (C.presheaf.stalk x) C.functionField c).symm⟩

theorem inverse_of_pole [CharZero K] [IsSmooth π] [IsProper π]
    (hd : topologicalKrullDim C = 1) (x : ClosedPlace C) {f : C.functionField}
    (hf : f ∉ regularAt π x.val) : vanishesAt x.val f⁻¹ := by
  let R := C.presheaf.stalk x.val
  let F := C.functionField
  let a := algebraMap R F
  haveI : IsDomain R := Function.Injective.isDomain a (IsFractionRing.injective R F)
  haveI : ValuationRing R := curve_valuationRing π hd x
  have h0 : f ≠ 0 := fun h => hf (h.symm ▸ (regularAt π x.val).zero_mem)
  obtain ⟨y,z,hz,hf'⟩ := IsFractionRing.div_surjective (A := R) f
  have hz' : a z ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero hz)
  have hy : a y ≠ 0 := by
    intro h
    apply h0
    exact hf'.symm.trans (by change a y / a z = 0;rw [h,zero_div])
  obtain ⟨b,hb|hb⟩ := ValuationRing.cond y z
  · have H : a b = f⁻¹ := by
      rw [← hf',inv_div]
      exact (eq_div_iff hy).mpr (by rw [mul_comm,← map_mul,hb])
    refine ⟨b,?_,H⟩
    by_contra hu
    obtain ⟨c,hc⟩ := (not_mem_maximalIdeal.mp hu).exists_right_inv
    apply hf
    apply (mem_regularAt π x.val).mpr
    exact ⟨c,by
      change a c = f
      rw [← inv_inv f,← H]
      exact eq_inv_of_mul_eq_one_right (by rw [← map_mul,hc,map_one])⟩
  · exact (hf ((mem_regularAt π x.val).mpr ⟨b,by
      rw [← hf']
      exact (eq_div_iff hz').mpr (by rw [mul_comm,← map_mul,hb])⟩)).elim

theorem regular_inverse_of_not_vanishing [CharZero K] [IsSmooth π] [IsProper π]
    (hd : topologicalKrullDim C = 1) (x : ClosedPlace C) {f : C.functionField}
    (hf : ¬ vanishesAt x.val f) : f⁻¹ ∈ regularAt π x.val := by
  by_contra h
  exact hf (by simpa using inverse_of_pole π hd x h)

/-- At most one ground-field translate vanishes at a fixed point,
including when the residue degree is greater than one. -/
theorem bad_translates (x : C) (f : C.functionField) :
    letI := functionScalars π
    {c : K | vanishesAt x (f + algebraMap K C.functionField c)}.Subsingleton := by
  letI := functionScalars π
  letI := stalkScalars π x
  haveI := stalk_function_tower π x
  let R := C.presheaf.stalk x
  rintro c ⟨a,ha,he⟩ d ⟨b,hb,he'⟩
  have h : a-b = algebraMap K R (c-d) := by
    apply IsFractionRing.injective R C.functionField
    rw [map_sub,he,he',add_sub_add_left_eq_sub,← IsScalarTower.algebraMap_apply,map_sub]
  by_contra hne
  have h' := (maximalIdeal R).sub_mem ha hb
  rw [h] at h'
  exact h' ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map _)

theorem regularAt_mul {x : C} {f g : C.functionField}
    (hf : f ∈ regularAt π x) (hg : g ∈ regularAt π x) : f*g ∈ regularAt π x :=
  poleBound_mul_regular π _ hf hg

theorem regularAt_pow {x : C} {f : C.functionField}
    (hf : f ∈ regularAt π x) (n : ℕ) : f^n ∈ regularAt π x := by
  rw [mem_regularAt] at hf ⊢
  exact (algebraMap (C.presheaf.stalk x) C.functionField).range.pow_mem hf n

variable [CharZero K] [IsSmooth π] [IsProper π]

/-- A function vanishing at y, a unit at x and regular on a specified
finite set. Taking the reciprocal of a suitable translate retains the
pole at y as a zero and avoids introducing poles on the set. -/
theorem separate_finite (hd : topologicalKrullDim C = 1) (x y : ClosedPlace C)
    (hxy : x ≠ y) (S : Finset (ClosedPlace C)) :
    ∃ f : C.functionField, f ≠ 0 ∧ f ∈ regularAt π x.val ∧ f⁻¹ ∈ regularAt π x.val ∧
      (∀ z ∈ S, f ∈ regularAt π z.val) ∧ vanishesAt y.val f := by
  classical
  letI := functionScalars π
  obtain ⟨g,hg,hg'⟩ := pole_separates π hd x y hxy
  let B (z : ClosedPlace C) : Set K := {c | vanishesAt z.val (g + algebraMap K C.functionField c)}
  have H := (insert x S).finite_toSet.biUnion (t := B)
    (fun z _ => (bad_translates π z.val g).finite)
  obtain ⟨c,hc⟩ := H.exists_not_mem
  let v := g + algebraMap K C.functionField c
  have hv : v ∉ regularAt π y.val := by
    intro h
    exact hg' (by simpa [v] using (regularAt π y.val).sub_mem h (regularAt_const π y.val c))
  have hn : v ≠ 0 := fun h => hv (h.symm ▸ (regularAt π y.val).zero_mem)
  have he (z : ClosedPlace C) (hz : z ∈ insert x S) : v⁻¹ ∈ regularAt π z.val :=
    regular_inverse_of_not_vanishing π hd z (fun h => hc (Set.mem_iUnion₂.mpr ⟨z,hz,h⟩))
  exact ⟨v⁻¹,inv_ne_zero hn,he x (Finset.mem_insert_self _ _),
    by rw [inv_inv];exact (regularAt π x.val).add_mem hg (regularAt_const π x.val c),
    fun z hz => he z (Finset.mem_insert_of_mem hz),inverse_of_pole π hd y hv⟩

/-- Weak approximation in the form needed for the pole construction. -/
theorem simultaneous_vanishing (hd : topologicalKrullDim C = 1)
    (x : ClosedPlace C) (S : Finset (ClosedPlace C)) (hx : x ∉ S) :
    ∃ f : C.functionField, f ≠ 0 ∧ f ∈ regularAt π x.val ∧ f⁻¹ ∈ regularAt π x.val ∧
      ∀ z ∈ S, vanishesAt z.val f := by
  classical
  have H (T : Finset (ClosedPlace C)) (ht : T ⊆ S) :
      ∃ f : C.functionField, f ≠ 0 ∧ f ∈ regularAt π x.val ∧ f⁻¹ ∈ regularAt π x.val ∧
        (∀ z ∈ S, f ∈ regularAt π z.val) ∧ ∀ z ∈ T, vanishesAt z.val f := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨1,one_ne_zero,regularAt_one π _,by rw [inv_one]; exact regularAt_one π _,
        fun _ _ => regularAt_one π _,by simp⟩
    | @insert y T _ ih =>
      have hy : y ∈ S := ht (Finset.mem_insert_self _ _)
      obtain ⟨f,hf,hfx,hfi,hfs,hft⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) ht)
      obtain ⟨g,hg,hgx,hgi,hgs,hgy⟩ := separate_finite π hd x y (fun he => hx (he.symm ▸ hy)) S
      refine ⟨f*g,mul_ne_zero hf hg,regularAt_mul π hfx hgx,by
        rw [mul_inv];exact regularAt_mul π hfi hgi,fun z hz => regularAt_mul π (hfs z hz) (hgs z hz),?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rw [mul_comm]
        exact hgy.mul π (hfs _ hy)
      · exact (hft z hz).mul π (hgs z (ht (Finset.mem_insert_of_mem hz)))
  obtain ⟨f,hf,hfx,hfi,_,hft⟩ := H S (Finset.Subset.refl _)
  exact ⟨f,hf,hfx,hfi,hft⟩

end
end OrbifoldMordell
