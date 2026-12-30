import OrbifoldMordell.MainStatements
import Mathlib.GroupTheory.CosetCover

namespace OrbifoldMordell
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u

variable {K : Type u} [Field K] {C : Scheme.{u}} [IsIntegral C] (π : C ⟶ Spec (.of K))

/-- At x, rational functions f with mₓⁿ f contained in the local ring.
On a smooth curve this is the usual pole bound ordₓ(f) ≥ −n. -/
noncomputable def poleBound (x : C) (n : ℕ) :
    letI := functionScalars π
    Submodule K C.functionField := by
  letI := functionScalars π
  let R := C.presheaf.stalk x
  let ρ := algebraMap R C.functionField
  let κ := (Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop
  have hc (a : K) : ∃ r : R, ρ r = algebraMap K C.functionField a := by
    refine ⟨C.presheaf.germ ⊤ x trivial (κ a), ?_⟩
    have H := C.presheaf.germ_stalkSpecializes (U := ⊤) (y := x) trivial
      ((genericPoint_spec C).specializes (Set.mem_univ x))
    exact congrArg (fun φ => (φ : Γ(C, ⊤) ⟶ C.functionField).hom (κ a)) H
  refine { carrier := { f | ∀ b ∈ IsLocalRing.maximalIdeal R ^ n, ρ b * f ∈ ρ.range }
           add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }
  · intro f g hf hg b hb
    simpa only [mul_add] using ρ.range.add_mem (hf b hb) (hg b hb)
  · intro b _
    exact ⟨0, by simp⟩
  · intro a f hf b hb
    obtain ⟨r, hr⟩ := hc a
    obtain ⟨v,hv⟩ := hf b hb
    refine ⟨r*v, ?_⟩
    rw [map_mul, hr, hv, Algebra.smul_def]
    ring

/-- Rational functions regular off the marked points, with poles bounded
by n on the reduced support. -/
noncomputable def boundedPoles (D : Boundary C) (n : ℕ) :
    letI := functionScalars π
    Submodule K C.functionField := by
  letI := functionScalars π
  classical
  exact ⨅ x : {c : C // IsClosed ({c} : Set C)}, poleBound π x.val (if x ∈ D.support then n else 0)

/-- Pole bounds in B, proved in LargePoles. For each sufficiently large
pole bound a section can attain that bound at any specified support point. -/
def LargePoleBoundsStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (C : Scheme.{u}) [IsIntegral C]
    (π : C ⟶ Spec (.of K)) (D : Boundary C) (g : ℕ),
    CurveHypotheses π D g → ∃ N : ℕ, ∀ n ≥ N, ∀ i : D.support,
      ∃ f ∈ boundedPoles π D (n+1), f ∉ poleBound π i.val.val n

/-- The finite-avoidance step of B over the original infinite field. If
the pole bound can be attained separately at each marked closed point, one
function attains it simultaneously at all of them. -/
theorem exists_simultaneous_poles [Infinite K] (D : Boundary C) (n : ℕ)
    (h : ∀ i : D.support, ∃ f ∈ boundedPoles π D (n+1), f ∉ poleBound π i.val.val n) :
    ∃ f ∈ boundedPoles π D (n+1), ∀ i : D.support, f ∉ poleBound π i.val.val n := by
  classical
  letI := functionScalars π
  let V : Submodule K C.functionField := boundedPoles π D (n+1)
  let W (i : D.support) := (poleBound π i.val.val n).comap V.subtype
  have hW (i : D.support) : W i ≠ ⊤ := by
    obtain ⟨f, hf, he⟩ := h i
    intro ht
    have H : (⟨f,hf⟩ : V) ∈ W i := ht ▸ Submodule.mem_top
    exact he H
  have hU : (⋃ i, (W i : Set V)) ≠ Set.univ := by
    intro he
    obtain ⟨i,hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ he
    exact hW i hi
  obtain ⟨f,hf⟩ := (Set.ne_univ_iff_exists_not_mem _).mp hU
  exact ⟨f.val, f.property, fun i hmem => hf (Set.mem_iUnion.mpr ⟨i,hmem⟩)⟩

end OrbifoldMordell
