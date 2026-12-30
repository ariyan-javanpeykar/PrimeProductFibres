import OrbifoldMordell.FiniteDefect
import OrbifoldMordell.ClosedComparison

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry
open private OrbifoldMordell.stalk_noetherian from OrbifoldMordell.FibreLengths

/-- The subspace of rational functions regular at x. -/
noncomputable abbrev regularAt {K : Type u} [Field K] {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of K)) (x : C) := poleBound π x 0

section
variable {K : Type u} [Field K] {C : Scheme.{u}} [IsIntegral C] (π : C ⟶ Spec (.of K))
    (x : C)

theorem mem_regularAt {f : C.functionField} :
    f ∈ regularAt π x ↔ f ∈ (algebraMap (C.presheaf.stalk x) C.functionField).range := by
  let a := algebraMap (C.presheaf.stalk x) C.functionField
  constructor
  · intro h
    have H := h 1 (by simp)
    simpa using H
  · exact fun h b _ => a.range.mul_mem (RingHom.mem_range_self a b) h

theorem poleBound_mono : Monotone (poleBound π x) :=
  fun _ _ h _ hf b hb => hf b (Ideal.pow_le_pow_right h hb)

theorem poleBound_mul_regular {f g : C.functionField} {n : ℕ}
    (hf : f ∈ poleBound π x n) (hg : g ∈ regularAt π x) :
    f*g ∈ poleBound π x n := by
  intro b hb
  rw [← mul_assoc]
  exact (algebraMap (C.presheaf.stalk x) C.functionField).range.mul_mem (hf b hb)
    ((mem_regularAt π x).mp hg)

theorem poleBound_parameter {w : C.presheaf.stalk x}
    (hw : maximalIdeal (C.presheaf.stalk x) = Ideal.span {w})
    (n : ℕ) {f : C.functionField} :
    f ∈ poleBound π x n ↔ (algebraMap (C.presheaf.stalk x) C.functionField w)^n * f ∈
      (algebraMap (C.presheaf.stalk x) C.functionField).range := by
  let R := C.presheaf.stalk x
  let a := algebraMap R C.functionField
  change (∀ b ∈ maximalIdeal R ^ n, a b * f ∈ a.range) ↔ _
  rw [hw,Ideal.span_singleton_pow,← map_pow]
  constructor
  · exact fun h => h _ (Ideal.mem_span_singleton_self _)
  · intro h b hb
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hb
    rw [map_mul,mul_right_comm]
    exact a.range.mul_mem h (RingHom.mem_range_self _ _)

/-- The ground-field structure on the stalk compatible with the
one used in the definition of the rational-function linear system. -/
noncomputable def stalkScalars : Algebra K (C.presheaf.stalk x) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ C.presheaf.germ ⊤ x trivial).hom.toAlgebra

omit [IsIntegral C] in
theorem spec_stalkScalars :
    C.fromSpecStalk x ≫ π = Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫
      π.appTop ≫ C.presheaf.germ ⊤ x trivial) := by
  rw [← Scheme.Spec_map_stalkMap_fromSpecStalk, Scheme.Spec_fromSpecStalk, ← Spec.map_comp,
    Category.assoc, Scheme.stalkMap_germ]
  rfl

theorem stalk_function_tower :
    letI := functionScalars π
    letI := stalkScalars π x
    IsScalarTower K (C.presheaf.stalk x) C.functionField := by
  letI := functionScalars π
  letI := stalkScalars π x
  apply IsScalarTower.of_algebraMap_eq
  intro c
  let κ := (Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop
  have H := C.presheaf.germ_stalkSpecializes (U := ⊤) (y := x) trivial
    ((genericPoint_spec C).specializes (Set.mem_univ x))
  exact (congrArg (fun φ => (φ : Γ(C, ⊤) ⟶ C.functionField).hom (κ c)) H).symm

omit [IsIntegral C] in
theorem finite_stalk_residue [LocallyOfFiniteType π] (hx : IsClosed ({x} : Set C)) :
    letI := stalkScalars π x
    FiniteDimensional K (ResidueField (C.presheaf.stalk x)) := by
  let r := (Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ C.presheaf.germ ⊤ x trivial
  have he : Spec.preimage (C.fromSpecResidueField x ≫ π) = r ≫ C.residue x := by
    apply Spec.map_injective
    rw [Spec.map_preimage,Scheme.fromSpecResidueField,Category.assoc,spec_stalkScalars,
      ← Spec.map_comp]
  have H := finite_closed_residue π x hx
  rw [he] at H
  exact H

/-- Allowing one more order of pole costs at most one copy of the
residue field. We exhibit representatives by a linear section of the
residue map, with scalars from the given structure morphism. -/
theorem pole_step_finite [LocallyOfFiniteType π] (hx : IsClosed ({x} : Set C))
    {w : C.presheaf.stalk x} (hw : w ≠ 0)
    (hm : maximalIdeal (C.presheaf.stalk x) = Ideal.span {w}) (n : ℕ) :
    letI := functionScalars π
    FiniteDefect (poleBound π x (n+1)) (poleBound π x n) := by
  let R := C.presheaf.stalk x
  let F := C.functionField
  letI := functionScalars π
  letI := stalkScalars π x
  haveI := stalk_function_tower π x
  haveI := finite_stalk_residue π x hx
  let r := (IsScalarTower.toAlgHom K R (ResidueField R)).toLinearMap
  obtain ⟨s,hs⟩ := Module.projective_lifting_property r LinearMap.id residue_surjective
  let a := algebraMap R F
  let l := (IsScalarTower.toAlgHom K R F).toLinearMap
  let T := (LinearMap.mulLeft K ((a w)^(n+1))⁻¹).comp (l.comp s)
  have ht : (LinearMap.range T).FG := by
    rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  apply FiniteDefect.of_le_sup _ ht
  intro f hf
  obtain ⟨y,hy⟩ := (poleBound_parameter π x hm (n+1)).mp hf
  have hres : y - s (r y) ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff,map_sub,sub_eq_zero]
    exact (LinearMap.congr_fun hs (r y)).symm
  rw [hm,Ideal.mem_span_singleton] at hres
  obtain ⟨z,hz⟩ := hres
  refine Submodule.mem_sup.mpr ⟨f-T (r y),?_,_,LinearMap.mem_range_self T _,sub_add_cancel _ _⟩
  apply (poleBound_parameter π x hm n).mpr
  refine ⟨z,?_⟩
  have hn : a w ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hw
  change a z = (a w)^n * (f - ((a w)^(n+1))⁻¹ * a (s (r y)))
  apply mul_left_cancel₀ hn
  rw [← map_mul,← hz,map_sub,show a y = _ from hy,← mul_assoc,← pow_succ',mul_sub,
    ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hn),one_mul]

/-- At each closed point the space of principal parts with a fixed
pole bound is finite dimensional over the original ground field. -/
theorem principal_parts_finite [CharZero K] [IsSmooth π] [IsProper π]
    (hd : topologicalKrullDim C = 1) (hx : IsClosed ({x} : Set C)) (n : ℕ) :
    letI := functionScalars π
    FiniteDefect (poleBound π x n) (regularAt π x) := by
  letI := functionScalars π
  obtain ⟨w,hw,hm⟩ := curve_uniformizer π hd x hx
  induction n with
  | zero => exact FiniteDefect.of_le le_rfl
  | succ n ih => exact (pole_step_finite π x hx hw hm n).trans ih

/-- A rational function has a finite pole bound at each point. -/
theorem some_pole_bound [IsProper π] (hd : topologicalKrullDim C = 1) (f : C.functionField) :
    ∃ n, f ∈ poleBound π x n := by
  let R := C.presheaf.stalk x
  let a := algebraMap R C.functionField
  obtain ⟨b,c,hc,rfl⟩ := IsFractionRing.div_surjective (A := R) f
  have hc' : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have hd' := curve_radical hd x c hc'
  haveI := noetherian_over_field π
  haveI := OrbifoldMordell.stalk_noetherian C x
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hd' (IsNoetherian.noetherian _)
  refine ⟨n,fun z hz => ?_⟩
  obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp (hn hz)
  have hnc : a c ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hc'
  refine ⟨d*b,?_⟩
  change a (d*b) = a (c*d) * (a b / a c)
  rw [map_mul,map_mul,mul_comm (a c),mul_assoc,mul_div_cancel₀ _ hnc]

end
end OrbifoldMordell
