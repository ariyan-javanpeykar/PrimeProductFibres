import OrbifoldMordell.ComponentParameter
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

namespace OrbifoldMordell

open IsLocalRing
universe u

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Over a characteristic-zero field every field extension is formally
smooth. The purely transcendental part is a localization of a polynomial
ring, and the remaining algebraic extension is separable. -/
theorem field_formallySmooth (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L] :
    Algebra.FormallySmooth k L := by
  haveI : CharZero L := ⟨fun _ _ h => Nat.cast_injective (R := k)
    ((algebraMap k L).injective (by simpa only [map_natCast] using h))⟩
  obtain ⟨ι,x,hx⟩ := exists_isTranscendenceBasis' k L
  let A := Algebra.adjoin k (Set.range x)
  let F := IntermediateField.adjoin k (Set.range x)
  haveI : Algebra.FormallySmooth k A := Algebra.FormallySmooth.of_equiv hx.1.aevalEquiv
  haveI : Algebra.FormallySmooth A F :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors A)
  haveI : Algebra.FormallySmooth k F := Algebra.FormallySmooth.comp k A F
  haveI : Algebra.IsAlgebraic F L := hx.isAlgebraic_field
  haveI : Algebra.FormallyEtale F L := Algebra.FormallyEtale.of_isSeparable F L
  exact Algebra.FormallySmooth.comp k F L

section

/-- At first order, k-linear lifts of the residue field exist even if
the point is not closed. -/
theorem first_order_section (k R : Type u) [Field k] [CharZero k] [CommRing R]
    [IsLocalRing R] [Algebra k R] :
    let B := R ⧸ maximalIdeal R ^ 2
    let r : B →ₐ[k] ResidueField R :=
      Ideal.Quotient.liftₐ _ (IsScalarTower.toAlgHom k R (ResidueField R))
        (fun x hx => (residue_eq_zero_iff x).mpr ((Ideal.pow_le_self (by decide : 2 ≠ 0)) hx))
    ∃ s : ResidueField R →ₐ[k] B, ∀ a, r (s a) = a := by
  intro B r
  let q := Ideal.Quotient.mk (maximalIdeal R ^ 2)
  have hs : Function.Surjective r := by
    intro x
    obtain ⟨y,rfl⟩ := residue_surjective x
    exact ⟨q y, rfl⟩
  have hc : IsNilpotent (RingHom.ker r) := by
    refine ⟨2,?_⟩
    rw [sq (RingHom.ker r), Ideal.zero_eq_bot, ← le_bot_iff, Ideal.mul_le]
    intro x hx y hy
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    have ha := (residue_eq_zero_iff a).mp hx
    have hb := (residue_eq_zero_iff b).mp hy
    change q a * q b = 0
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [sq]; exact Ideal.mul_mem_mul ha hb)
  haveI := field_formallySmooth k (ResidueField R)
  exact ⟨Algebra.FormallySmooth.liftOfSurjective (AlgHom.id _ _) r hs hc,
    Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _⟩

end

/-- The additive first-order part of a map to the dual numbers, for
a prescribed map to the residue field. -/
structure TangentAt {R L : Type u} [CommRing R] [Field L] (v : R →+* L) where
  d : R → L
  add : ∀ a b, d (a + b) = d a + d b
  mul : ∀ a b, d (a*b) = v a * d b + d a * v b

/-- At a point with a principal maximal ideal, a uniformizer admits
a k-linear tangent vector taking value one on it. -/
theorem parameter_tangent (k : Type u) [Field k] [CharZero k]
    {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [Algebra k R]
    (w : R) (hw : w ≠ 0) (hm : maximalIdeal R = Ideal.span {w}) :
    ∃ D : TangentAt (residue R), D.d w = 1 ∧ ∀ z : k, D.d (algebraMap k R z) = 0 := by
  classical
  let B := R ⧸ maximalIdeal R ^ 2
  let q := Ideal.Quotient.mk (maximalIdeal R ^ 2)
  let r : B →ₐ[k] ResidueField R :=
    Ideal.Quotient.liftₐ _ (IsScalarTower.toAlgHom k R (ResidueField R))
      (fun x hx => (residue_eq_zero_iff x).mpr ((Ideal.pow_le_self two_ne_zero) hx))
  obtain ⟨s,hs⟩ := first_order_section k R
  let c := residue R
  have wr : w ∈ maximalIdeal R := hm.symm ▸ Ideal.mem_span_singleton_self w
  have hc : c w = 0 := (residue_eq_zero_iff w).mpr wr
  have wne : q w ≠ 0 := by
    intro h
    have H := Ideal.Quotient.eq_zero_iff_mem.mp h
    rw [hm,Ideal.span_singleton_pow,Ideal.mem_span_singleton,sq] at H
    obtain ⟨z,hz⟩ := H
    have hu : w*z = 1 := mul_left_cancel₀ hw (by rw [← mul_assoc,← hz,mul_one])
    exact (mem_maximalIdeal _).mp wr (isUnit_of_mul_eq_one _ _ hu)
  have ws : q w * q w = 0 := by
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [sq]; exact Ideal.mul_mem_mul wr wr)
  have hd (x : R) : ∃ y : R, q x = s (c x) + q w * q y := by
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (s (c x))
    have ea : c a = c x := (congrArg r ha).trans (hs _)
    have h : x-a ∈ maximalIdeal R := (residue_eq_zero_iff _).mp
      (by change c (x-a) = 0; rw [map_sub,ea,sub_self])
    rw [hm,Ideal.mem_span_singleton] at h
    obtain ⟨y,hy⟩ := h
    refine ⟨y,?_⟩
    rw [← show q a = _ from ha, ← map_mul, ← map_add, ← sub_eq_iff_eq_add'.mp hy]
  have hex (x : R) : ∃ z, q x = s (c x) + q w * s z := by
    obtain ⟨a,ha⟩ := hd x
    obtain ⟨b,hb⟩ := hd a
    refine ⟨c a,?_⟩
    rw [ha,hb,mul_add,← mul_assoc,ws,zero_mul,add_zero]
  choose d H using hex
  have uniq (x : R) (z : ResidueField R) (hz : q x = s (c x) + q w*s z) : d x = z := by
    have h : q w * s (d x - z) = 0 := by
      rw [map_sub,mul_sub,sub_eq_zero]
      exact add_left_cancel ((H x).symm.trans hz)
    by_contra hn
    exact wne (((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map s).mul_left_eq_zero.mp h)
  have ha (x y : R) : d (x+y) = d x + d y := by
    apply uniq
    rw [map_add,map_add,map_add,map_add,mul_add,add_add_add_comm,← H,← H]
  have hp (x y : R) : d (x*y) = c x * d y + d x * c y := by
    apply uniq
    rw [map_mul,map_mul,map_mul,map_add,map_mul,map_mul,H x,H y]
    linear_combination s (d x) * s (d y) * ws
  refine ⟨⟨d,ha,hp⟩,uniq w 1 (by rw [hc,map_zero,map_one,mul_one,zero_add]),?_⟩
  intro z
  apply uniq
  rw [map_zero,mul_zero,add_zero,show c (algebraMap k R z) = algebraMap k (ResidueField R) z from rfl,
    s.commutes]
  rfl

end OrbifoldMordell
