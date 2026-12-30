import OrbifoldMordell.PoleSteps

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

section
variable {K : Type u} [Field K] {C : Scheme.{u}} [IsIntegral C] (π : C ⟶ Spec (.of K))

/-- Regularity at a finite set of closed points. -/
noncomputable def regularOn (S : Finset (ClosedPlace C)) :
    letI := functionScalars π
    Submodule K C.functionField := by
  letI := functionScalars π
  exact ⨅ z ∈ S, regularAt π z.val

theorem mem_regularOn {S : Finset (ClosedPlace C)} {f : C.functionField} :
    f ∈ regularOn π S ↔ ∀ z ∈ S, f ∈ regularAt π z.val := by
  letI := functionScalars π
  simp only [regularOn,Submodule.mem_iInf]

/-- At each point distinct from x, impose the indicated bound.
Allow arbitrary pole order at x. -/
noncomputable def localBounds (x : ClosedPlace C) (N : ClosedPlace C → ℕ) :
    letI := functionScalars π
    Submodule K C.functionField := by
  letI := functionScalars π
  exact ⨅ z : ClosedPlace C, ⨅ _ : z ≠ x, poleBound π z.val (N z)

theorem mem_localBounds {x : ClosedPlace C} {N : ClosedPlace C → ℕ} {f : C.functionField} :
    f ∈ localBounds π x N ↔ ∀ z : ClosedPlace C, z ≠ x → f ∈ poleBound π z.val (N z) := by
  letI := functionScalars π
  simp only [localBounds,Submodule.mem_iInf]

variable [CharZero K] [IsSmooth π] [IsProper π]

omit [CharZero K] [IsSmooth π] in
/-- A finite-dimensional space has a simultaneous pole bound at
each given closed point. -/
theorem finite_space_bound (hd : topologicalKrullDim C = 1) (x : C) :
    letI := functionScalars π
    ∀ T : Submodule K C.functionField, T.FG → ∃ n, T ≤ poleBound π x n := by
  letI := functionScalars π
  rintro T ⟨s,rfl⟩
  have H (f : C.functionField) (_ : f ∈ s) : ∃ n, ∀ m ≥ n, f ∈ poleBound π x m := by
    obtain ⟨n,hn⟩ := some_pole_bound π x hd f
    exact ⟨n,fun m h => poleBound_mono π x h hn⟩
  obtain ⟨n,hn⟩ := uniform_finset_threshold s (fun f n => f ∈ poleBound π x n) H
  exact ⟨n,Submodule.span_le.mpr (fun f hf => hn n le_rfl f hf)⟩

omit [CharZero K] [IsSmooth π] in
/-- The polar supports of all the elements of a finite-dimensional
space lie in a common finite set. -/
theorem finite_space_poles (hd : topologicalKrullDim C = 1) :
    letI := functionScalars π
    ∀ T : Submodule K C.functionField, T.FG →
      {z : ClosedPlace C | ¬ T ≤ regularAt π z.val}.Finite := by
  letI := functionScalars π
  rintro T ⟨s,rfl⟩
  apply (s.finite_toSet.biUnion (t := fun f => {z : ClosedPlace C | f ∉ regularAt π z.val})
    (fun f _ => finite_poles π hd f)).subset
  intro z hz
  by_contra hn
  exact hz (Submodule.span_le.mpr fun f hf => by
    by_contra h
    exact hn (Set.mem_iUnion₂.mpr ⟨f,hf,h⟩))

/-- Fixing regularity everywhere except x imposes only finitely many
linear conditions on a space with fixed, finitely supported pole bounds
away from x. -/
theorem bounds_finite_defect (hd : topologicalKrullDim C = 1)
    (x : ClosedPlace C) (N : ClosedPlace C → ℕ) (hN : {z | N z ≠ 0}.Finite) :
    letI := functionScalars π
    FiniteDefect (localBounds π x N) (localBounds π x 0) := by
  classical
  letI := functionScalars π
  let S := hN.toFinset.erase x
  have H : FiniteDefect (localBounds π x N) (regularOn π S) := by
    apply FiniteDefect.biInf S (fun z => regularAt π z.val)
    intro z hz
    exact (principal_parts_finite π z.val hd z.property (N z)).mono_left
      (fun f hf => (mem_localBounds π).mp hf z (Finset.mem_erase.mp hz).1)
  apply H.restrict.mono_right
  intro f hf
  apply (mem_localBounds π).mpr
  intro z hz
  by_cases hn : N z = 0
  · have H' := (mem_localBounds π).mp hf.1 z hz
    rw [hn] at H'
    exact H'
  · exact (mem_regularOn π).mp hf.2 z (Finset.mem_erase.mpr ⟨hz,hN.mem_toFinset.mpr hn⟩)

/-- Multiplication by a fixed rational function can create only a
finite-dimensional space of principal parts on S. The possible
corrections all lie in a single finite-dimensional subspace. -/
theorem pole_corrections (hd : topologicalKrullDim C = 1)
    (S : Finset (ClosedPlace C)) (b : C.functionField) :
    letI := functionScalars π
    ∃ W : Submodule K C.functionField, W.FG ∧
      ∀ f ∈ regularOn π S, ∃ w ∈ W, b*f-w ∈ regularOn π S := by
  letI := functionScalars π
  let U := (regularOn π S).map (LinearMap.mulLeft K b)
  have H : FiniteDefect U (regularOn π S) := by
    apply FiniteDefect.biInf S (fun z => regularAt π z.val)
    intro z hz
    obtain ⟨n,hn⟩ := some_pole_bound π z.val hd b
    apply (principal_parts_finite π z.val hd z.property n).mono_left
    rintro _ ⟨f,hf,rfl⟩
    exact poleBound_mul_regular π _ hn ((mem_regularOn π).mp hf z hz)
  obtain ⟨W,hw,_,hle⟩ := H.representatives
  refine ⟨W,hw,fun f hf => ?_⟩
  have hb : b*f ∈ U := ⟨f,hf,rfl⟩
  obtain ⟨g,hg,w,hw',he⟩ := Submodule.mem_sup.mp (hle hb)
  exact ⟨w,hw',by rw [← he,add_sub_cancel_right];exact hg⟩

end
end OrbifoldMordell
