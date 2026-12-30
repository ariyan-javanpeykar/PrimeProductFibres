import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic

/-! The diagonal equation on homogeneous coordinates over a field. -/
namespace OrbifoldMordell

open scoped BigOperators

variable {F : Type*} [Field F]

/-- At parameter t the coefficient of xᵢᵈ is tⁱ. -/
def diagonal (d : ℕ) (t : F) (x : Fin d → F) : F :=
  ∑ i, t ^ i.val * x i ^ d

theorem diagonal_smul (d : ℕ) (t a : F) (x : Fin d → F) :
    diagonal d t (a • x) = a ^ d * diagonal d t x := by
  simp only [diagonal, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The diagonal zero locus on field-valued projective points. -/
def diagonalLocus (d : ℕ) (t : F) : Set (Projectivization F (Fin d → F)) :=
  Projectivization.lift (fun x => diagonal d t x.1 = 0) (by
    intro x y a h
    have ha : a ≠ 0 := by
      rintro rfl
      exact x.2 (h.trans (zero_smul _ _))
    dsimp only
    rw [h, diagonal_smul]
    simp [ha])

theorem locus_nonempty_iff (d : ℕ) (t : F) :
    (diagonalLocus d t).Nonempty ↔ ∃ x : Fin d → F, x ≠ 0 ∧ diagonal d t x = 0 := by
  constructor
  · rintro ⟨P, hP⟩
    induction P using Projectivization.ind with
    | h x hx => exact ⟨x, hx, hP⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨Projectivization.mk F x hx, h⟩

/-- The coordinate substitution which trivializes the equation after t = sᵈ. -/
theorem fermat_substitution (d : ℕ) (s : F) (x : Fin d → F) :
    diagonal d (s ^ d) x = diagonal d 1 (fun i => s ^ i.val * x i) := by
  simp only [diagonal, one_pow, one_mul, mul_pow, ← pow_mul, Nat.mul_comm d]

/-- Removing a d-th power from the parameter preserves existence of a projective point. -/
theorem locus_mul_pow (d : ℕ) (t s : F) (hs : s ≠ 0) :
    (diagonalLocus d (t * s ^ d)).Nonempty ↔ (diagonalLocus d t).Nonempty := by
  simp only [locus_nonempty_iff]
  have changeVars (a b : F) (x : Fin d → F) :
      diagonal d (a * b ^ d) x = diagonal d a (fun i => b ^ i.val * x i) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_pow, ← pow_mul, Nat.mul_comm d, mul_assoc]
  have nz (b : F) (hb : b ≠ 0) (x : Fin d → F) (hx : x ≠ 0) :
      (fun i => b ^ i.val * x i) ≠ 0 := by
    intro h
    apply hx
    funext i
    simpa [hb] using congrFun h i
  constructor
  · rintro ⟨x, hx, he⟩
    exact ⟨_, nz s hs x hx, (changeVars t s x).symm.trans he⟩
  · rintro ⟨x, hx, he⟩
    refine ⟨_, nz s⁻¹ (inv_ne_zero hs) x hx, ?_⟩
    rw [← changeVars]
    simpa [mul_assoc, ← mul_pow, hs] using he

/-- Reversal identifies the equations at t and t⁻¹ up to t^(d−1). -/
theorem diagonal_reverse (d : ℕ) (t : F) (ht : t ≠ 0) (x : Fin d → F) :
    t ^ (d - 1) * diagonal d t⁻¹ x = diagonal d t (fun i => x i.rev) := by
  rw [diagonal, Finset.mul_sum, diagonal, ← Equiv.sum_comp (Fin.revPerm (n := d))]
  apply Finset.sum_congr rfl
  intro i _
  have h : d - 1 = i.rev.val + i.val := by simp [Fin.val_rev]; omega
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  rw [h, pow_add, inv_pow]
  field_simp
  ring

theorem locus_inv (d : ℕ) (t : F) (ht : t ≠ 0) :
    (diagonalLocus d t⁻¹).Nonempty ↔ (diagonalLocus d t).Nonempty := by
  have forward (a : F) (ha : a ≠ 0) (H : (diagonalLocus d a⁻¹).Nonempty) :
      (diagonalLocus d a).Nonempty := by
    obtain ⟨x, hx, he⟩ := (locus_nonempty_iff _ _).mp H
    refine (locus_nonempty_iff _ _).mpr ⟨fun i => x i.rev, ?_, ?_⟩
    · show (fun i : Fin d => x i.rev) ≠ 0
      intro h
      exact hx (funext fun i => by simpa using congrFun h i.rev)
    · rw [← diagonal_reverse _ _ ha, he, mul_zero]
  exact ⟨forward t ht, fun h => forward t⁻¹ (inv_ne_zero ht) (by simpa using h)⟩

end OrbifoldMordell
