import OrbifoldMordell.AffineLineModel

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped AlgebraicGeometry

open private OrbifoldMordell.powerseries_reduction from OrbifoldMordell.DiskRigid
open private OrbifoldMordell.noetherian_disk from OrbifoldMordell.DiskRegular
open private OrbifoldMordell.stalk_noetherian from OrbifoldMordell.FibreLengths

variable {k : Type u} [Field k] {Y : Scheme.{u}} (ψ : Y ⟶ Spec (.of (Polynomial k)))

noncomputable abbrev origin_disk (k : Type u) [Field k] :
    Spec (.of (PowerSeries k)) ⟶ Spec (.of (Polynomial k)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.coeToPowerSeries.ringHom : Polynomial k →+* PowerSeries k))

/-- The extension from polynomials to formal series creates no new
cotangent directions above the origin. -/
theorem polynomial_disk_rigid (y : (pullback ψ (origin_disk k) : Scheme.{u}))
    (hy : (pullback.snd ψ (origin_disk k)).base y = closedPoint (PowerSeries k)) :
    FibreRigid ((pullback.fst ψ (origin_disk k)).stalkMap y).hom := by
  let b := origin_disk k
  let M := pullback ψ b
  let p := pullback.fst ψ b
  let q := pullback.snd ψ b
  let j := M.fromSpecStalk y
  let l := Spec.preimage (j ≫ q)
  let r := Spec.preimage (Y.fromSpecStalk (p.base y) ≫ ψ)
  let v : Polynomial k →+* PowerSeries k := Polynomial.coeToPowerSeries.ringHom
  have hl : Spec.map l = j ≫ q := Spec.map_preimage _
  have hp : p ≫ ψ = q ≫ b := pullback.condition
  have hc : r ≫ p.stalkMap y = CommRingCat.ofHom v ≫ l := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_comp,Spec.map_preimage,← Category.assoc,
      Scheme.Spec_map_stalkMap_fromSpecStalk,hl,Category.assoc,hp,Category.assoc]
  have H (z : Polynomial k) : l.hom (v z) = (p.stalkMap y).hom (r.hom z) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc.symm) z
  have heX : l.hom PowerSeries.X = (p.stalkMap y).hom (r.hom Polynomial.X) := by
    rw [← H]
    exact congrArg l.hom Polynomial.coe_X.symm
  have hX : r.hom Polynomial.X ∈ maximalIdeal (Y.presheaf.stalk (p.base y)) := by
    have e : (Spec.map l).base (closedPoint (M.presheaf.stalk y)) = closedPoint (PowerSeries k) := by
      rw [hl,Scheme.comp_base_apply,Scheme.fromSpecStalk_closedPoint]; exact hy
    have h : PowerSeries.X ∈ (Spec.map l |>.base <| closedPoint (M.presheaf.stalk y)).asIdeal := by
      rw [e]
      change PowerSeries.X ∈ maximalIdeal (PowerSeries k)
      rw [PowerSeries.maximalIdeal_eq_span_X]
      exact Ideal.mem_span_singleton_self _
    change l.hom PowerSeries.X ∈ maximalIdeal (M.presheaf.stalk y) at h
    rw [heX] at h
    exact (mem_maximalIdeal _).mpr (fun hu => h (hu.map (p.stalkMap y).hom))
  intro T _ I hi a c he hz hd
  have ha : (a.comp l.hom) PowerSeries.X = 0 := by
    rw [RingHom.comp_apply,heX];exact hz _ hX
  have he' (z : Polynomial k) : (a.comp l.hom) (v z) = (c.comp l.hom) (v z) := by
    rw [RingHom.comp_apply,RingHom.comp_apply,H]
    exact DFunLike.congr_fun he (r.hom z)
  have hc' : (c.comp l.hom) PowerSeries.X = 0 := by
    rw [RingHom.comp_apply,heX]
    exact (DFunLike.congr_fun he.symm (r.hom Polynomial.X)).trans (hz _ hX)
  have H' : a.comp l.hom = c.comp l.hom := by
    apply RingHom.ext
    intro z
    rw [OrbifoldMordell.powerseries_reduction _ ha z,
      OrbifoldMordell.powerseries_reduction _ hc' z]
    have Hc (d : k) : v (Polynomial.C d) = PowerSeries.C k d := Polynomial.coe_C d
    rw [← Hc]
    exact he' _
  refine congrArg CommRingCat.Hom.hom (show CommRingCat.ofHom a = CommRingCat.ofHom c from ?_)
  apply Spec.map_injective
  apply (cancel_mono j).mp
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc]; exact stalk_test_eq p y a c he
  · rw [Category.assoc,Category.assoc,← hl,← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext H')

private theorem origin_flat (k : Type u) [Field k] : Flat (origin_disk k) := by
  let v : Polynomial k →+* PowerSeries k := Polynomial.coeToPowerSeries.ringHom
  have hv : Function.Injective v := Polynomial.coe_injective k
  have h : v.Flat := flat_of_pid_injective v hv
  exact (HasRingHomProperty.Spec_iff (P := @Flat) (φ := CommRingCat.ofHom v)).mpr h

/-- Completion of a regular proper model over the affine line is
regular when its completed generic fibre is smooth. -/
theorem polynomial_disk_regular [CharZero k] [IsProper ψ] (hr : RegularScheme Y) :
    let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
    IsSmooth (pullback.snd (pullback.snd ψ (origin_disk k)) η) →
      RegularScheme (pullback ψ (origin_disk k)) := by
  intro η hs
  let b := origin_disk k
  let p := pullback.fst ψ b
  let q := pullback.snd ψ b
  haveI : IsProper q := MorphismProperty.pullback_snd (P := @IsProper) ψ b inferInstance
  haveI := OrbifoldMordell.noetherian_disk q
  intro y
  by_cases hy : q.base y = closedPoint (PowerSeries k)
  · haveI : Flat b := origin_flat k
    haveI : Flat p := inferInstanceAs (Flat (pullback.fst ψ b))
    haveI := OrbifoldMordell.stalk_noetherian _ y
    haveI := (hr (p.base y)).1
    haveI : CharZero (ResidueField (Y.presheaf.stalk (p.base y))) :=
      residue_charZero (ψ ≫ Spec.map (CommRingCat.ofHom (Polynomial.C (R := k)))) _
    have hm := map_maximal_of_rigid _ (polynomial_disk_rigid ψ y hy)
    exact ⟨inferInstance,regular_flat_ascent _ (Flat.stalkMap p y) hm (hr (p.base y)).2⟩
  · exact regular_on_punctured_disk q hs y hy

end OrbifoldMordell
