import OrbifoldMordell.PoleLattice

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry

section
variable {K : Type u} [Field K] {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of K)) [CharZero K] [IsSmooth π] [IsProper π]

/-- At one closed point, produce every sufficiently large exact pole
order with all the other pole orders uniformly bounded. The proof
starts with any uniformizer and corrects its reciprocal at its other
poles after each multiplication. -/
theorem grow_pole (hd : topologicalKrullDim C = 1) (x : ClosedPlace C) :
    ∃ N : ClosedPlace C → ℕ, {z | N z ≠ 0}.Finite ∧
      ∃ M : ℕ, ∀ n ≥ M, ∃ f ∈ localBounds π x N,
        f ∈ poleBound π x.val (n+1) ∧ f ∉ poleBound π x.val n := by
  classical
  letI := functionScalars π
  obtain ⟨u,hu,hm⟩ := curve_uniformizer π hd _ x.property
  let b := (algebraMap (C.presheaf.stalk x.val) C.functionField u)⁻¹
  let S := (finite_poles π hd b).toFinset.erase x
  have hx : x ∉ S := Finset.not_mem_erase _ _
  obtain ⟨W,hw,hcorr⟩ := pole_corrections π hd S b
  obtain ⟨M,hM⟩ := finite_space_bound π hd x.val W hw
  obtain ⟨f₀,hS,hf₀⟩ := initial_pole π hd x S hx M
  let V := W ⊔ Submodule.span K ({f₀} : Set C.functionField)
  have hv : V.FG := hw.sup (Submodule.fg_span_singleton _)
  have hp := finite_space_poles π hd V hv
  choose B hB using fun z : ClosedPlace C => finite_space_bound π hd z.val V hv
  let N := fun z : ClosedPlace C => if z ∈ S ∨ V ≤ regularAt π z.val then 0 else B z
  have hn : {z | N z ≠ 0}.Finite := hp.subset fun z hz h => hz (if_pos (.inr h))
  have hs (z : ClosedPlace C) (hz : z ∈ S) : N z = 0 := if_pos (.inl hz)
  have hv' (z : ClosedPlace C) (hz : z ∉ S) : V ≤ poleBound π z.val (N z) := by
    unfold N
    split_ifs with h
    · exact h.resolve_left hz
    · exact hB z
  refine ⟨N,hn,M,?_⟩
  intro n hn'
  induction n, hn' using Nat.le_induction with
  | base =>
    refine ⟨f₀,(mem_localBounds π).mpr ?_,hf₀⟩
    intro z hz
    by_cases h : z ∈ S
    · rw [hs z h];exact hS z h
    · exact hv' z h (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
  | succ n hn' ih =>
    obtain ⟨f,hf,hf',hf''⟩ := ih
    have H := (mem_localBounds π).mp hf
    have hr : f ∈ regularOn π S := by
      apply (mem_regularOn π).mpr
      intro z hz
      have h := H z (Finset.mem_erase.mp hz).1
      rwa [hs z hz] at h
    obtain ⟨w,hw',hg⟩ := hcorr f hr
    have hwm : w ∈ poleBound π x.val (n+1) :=
      poleBound_mono π x.val (hn'.trans (Nat.le_succ n)) (hM hw')
    refine ⟨b*f-w,(mem_localBounds π).mpr ?_,?_,?_⟩
    · intro z hz
      by_cases h : z ∈ S
      · rw [hs z h]
        exact (mem_regularOn π).mp hg z h
      · have hb : b ∈ regularAt π z.val := by
          by_contra hb
          exact h (Finset.mem_erase.mpr ⟨hz,(finite_poles π hd b).mem_toFinset.mpr hb⟩)
        apply (poleBound π z.val (N z)).sub_mem _ (hv' z h (Submodule.mem_sup_left hw'))
        rw [mul_comm]
        exact poleBound_mul_regular π _ (H z hz) hb
    · exact (poleBound π x.val _).sub_mem ((inverse_parameter_step π x.val hu hm _).mpr hf')
        (poleBound_mono π x.val (Nat.le_succ _) hwm)
    · intro h
      exact hf'' ((inverse_parameter_step π x.val hu hm n).mp
        (((poleBound π x.val _).sub_mem_iff_left hwm).mp h))

/-- The gap theorem in the form needed here. On a smooth proper
integral curve in characteristic zero, all sufficiently large orders
occur as exact pole orders at x with no poles elsewhere. -/
theorem eventual_single_pole (hd : topologicalKrullDim C = 1) (x : ClosedPlace C) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ f ∈ localBounds π x 0,
      f ∈ poleBound π x.val (n+1) ∧ f ∉ poleBound π x.val n := by
  letI := functionScalars π
  obtain ⟨B,hB,h⟩ := grow_pole π hd x
  exact (bounds_finite_defect π hd x B hB).eventual_jumps (poleBound π x.val)
    (poleBound_mono π x.val) h

/-- A common threshold for all members of a finite boundary. -/
theorem eventual_marked_poles (hd : topologicalKrullDim C = 1) (D : Boundary C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i : D.support, ∃ f ∈ boundedPoles π D (n+1),
      f ∉ poleBound π i.val.val n := by
  classical
  letI := functionScalars π
  obtain ⟨N,hN⟩ := uniform_finset_threshold D.support
    (fun x n => ∃ f ∈ localBounds π x 0, f ∈ poleBound π x.val (n+1) ∧ f ∉ poleBound π x.val n)
    (fun x _ => eventual_single_pole π hd x)
  refine ⟨N,fun n hn i => ?_⟩
  obtain ⟨f,hf,hf',hf''⟩ := hN n hn i.val i.property
  refine ⟨f,?_,hf''⟩
  unfold boundedPoles
  apply (Submodule.mem_iInf _).mpr
  intro z
  by_cases hz : z = i.val
  · rw [hz,if_pos i.property]
    exact hf'
  · exact poleBound_mono π z.val (Nat.zero_le _) ((mem_localBounds π).mp hf z hz)

end

/-- The pole-bound input of Theorem B over the original number field. -/
theorem largePoleBounds : LargePoleBoundsStatement.{u} := by
  intro K _ _ C _ π D g h
  obtain ⟨hp,hs,_,hd,_⟩ := h
  exact eventual_marked_poles π hd D

/-- Choice of the rational parameter in Theorem B over the original
field, with the specified zero divisor and arbitrarily large order
coprime to d. -/
theorem exists_branch_parameter {K : Type u} [Field K] [NumberField K]
    {C : Scheme.{u}} [IsIntegral C] (π : C ⟶ Spec (.of K)) (D : Boundary C)
    {g d : ℕ} (hC : CurveHypotheses π D g) (hd : 0 < d) :
    letI := functionScalars π
    ∀ B : ℕ, ∃ m ≥ B, 0 < m ∧ m.Coprime d ∧
      ∃ s : C.functionField, ExactZeros D m s ∧ s ∉ (algebraMap K C.functionField).range := by
  have H := largePoleBounds K C π D g hC
  obtain ⟨hp,hs,_,hdim,_,hg,hlog⟩ := hC
  exact exists_parameter_of_eventual_bounds π D hg hlog hd (marked_uniformizers π hdim D) H

/-- All four generic-fibre properties of (2.3) and the marked zeros
of the very same parameter. Existence of a global smooth model and
its fibre properties are separate assertions. -/
theorem exists_branchFamily {K : Type u} [Field K] [NumberField K]
    {C : Scheme.{u}} [IsIntegral C] (π : C ⟶ Spec (.of K)) (D : Boundary C)
    {g p q : ℕ} (hC : CurveHypotheses π D g) (hp : p.Prime) (hq : q.Prime) :
    letI := functionScalars π
    ∀ B : ℕ, ∃ m ≥ B, 0 < m ∧ m.Coprime (p*q) ∧
      ∃ s : C.functionField, ExactZeros D m s ∧ s ∉ (algebraMap K C.functionField).range ∧
        let ρ := branchFamily p q s
        GeometricallyIntegral ρ ∧ IsSmooth ρ ∧ DegreeHypersurface ρ (p*q-1) (p*q) ∧
          IsotrivialGeneric (K := K) ρ :=
  branchFamily_of_pole_bounds π D hC hp hq (largePoleBounds K C π D g hC)

end OrbifoldMordell
