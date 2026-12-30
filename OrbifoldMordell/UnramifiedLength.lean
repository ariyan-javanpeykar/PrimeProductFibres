import OrbifoldMordell.AllFibres

namespace OrbifoldMordell

universe u

open IsLocalRing
variable {R S : Type u} [CommRing R] [CommRing S]

/-- Uniqueness of first-order lifts on the closed fibre of a local map. -/
def FibreRigid [IsLocalRing R] (f : R →+* S) : Prop :=
  ∀ (T : Type u) [CommRing T] (I : Ideal T), I ^ 2 = ⊥ →
    ∀ a b : S →+* T, a.comp f = b.comp f → (∀ z ∈ maximalIdeal R, a (f z) = 0) →
      (∀ z, a z - b z ∈ I) → a = b

/-- A Noetherian local k-algebra with no infinitesimal motion is a field.
The residue extension need not be of finite type. -/
theorem field_of_rigid (k B : Type u) [Field k] [CharZero k] [CommRing B]
    [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
    (h : FibreRigid (algebraMap k B)) : IsField B := by
  let m := maximalIdeal B
  let T := B ⧸ m ^ 2
  let r : T →ₐ[k] ResidueField B :=
    Ideal.Quotient.liftₐ _ (IsScalarTower.toAlgHom k B (ResidueField B))
      (fun x hx => (residue_eq_zero_iff x).mpr ((Ideal.pow_le_self (by decide : 2 ≠ 0)) hx))
  let q := Ideal.Quotient.mk (m ^ 2)
  have hc : (RingHom.ker r) ^ 2 = ⊥ := by
    rw [sq (RingHom.ker r),← le_bot_iff,Ideal.mul_le]
    intro x hx y hy
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    have ha := (residue_eq_zero_iff a).mp hx
    have hb := (residue_eq_zero_iff b).mp hy
    change q a * q b = 0
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [sq]; exact Ideal.mul_mem_mul ha hb)
  obtain ⟨s,hs⟩ := first_order_section k B
  have he : q = s.toRingHom.comp (residue B) := by
    apply h T (RingHom.ker r) hc
    · ext z
      change algebraMap k T z = s (algebraMap k (ResidueField B) z)
      exact (s.commutes z).symm
    · intro z hz
      rw [isField_iff_maximalIdeal_eq.mp (Field.toIsField k)] at hz
      rw [show z = 0 from hz,map_zero,map_zero]
    · intro z
      apply RingHom.mem_ker.mpr
      rw [map_sub]
      exact sub_eq_zero.mpr (hs (residue B z)).symm
  apply isField_iff_maximalIdeal_eq.mpr
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m m (IsNoetherian.noetherian _)
  · intro z hz
    have hz' : q z = 0 := by
      rw [he,RingHom.comp_apply,(residue_eq_zero_iff z).mpr hz,map_zero]
    exact (show m ^ 2 = m • m from sq m) ▸ (Ideal.Quotient.eq_zero_iff_mem.mp hz')
  · exact (jacobson_eq_maximalIdeal _ bot_ne_top).ge

variable [IsLocalRing R] [IsLocalRing S]

theorem map_maximal_of_rigid [CharZero (ResidueField R)] [IsNoetherianRing S]
    (f : R →+* S) [IsLocalHom f] (h : FibreRigid f) :
    (maximalIdeal R).map f = maximalIdeal S := by
  letI : Algebra R S := f.toAlgebra
  let I := (maximalIdeal R).map (algebraMap R S)
  have hI : I ≤ maximalIdeal S := ((local_hom_TFAE f).out 0 2 rfl rfl).mp ‹_›
  let B := S ⧸ I
  let q := Ideal.Quotient.mk I
  haveI : Nontrivial B := Ideal.Quotient.nontrivial fun e =>
    (maximalIdeal.isMaximal S).ne_top (top_le_iff.mp (e.symm.trans_le hI))
  haveI : IsLocalRing B := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  letI : Algebra (ResidueField R) B := inferInstanceAs (Algebra (R ⧸ maximalIdeal R) (S ⧸ I))
  apply eq_maximalIdeal
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  apply field_of_rigid (ResidueField R) B
  intro T _ J hJ a b hab _ hd
  have he : a.comp q = b.comp q := by
    apply h T J hJ
    · ext z
      exact DFunLike.congr_fun hab (residue R z)
    · intro z hz
      have hh : q (f z) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem f hz)
      rw [RingHom.comp_apply,hh,map_zero]
    · exact fun z => hd (q z)
  ext z
  exact DFunLike.congr_fun he z

end OrbifoldMordell
