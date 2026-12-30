import OrbifoldMordell.ScalarRigid

namespace OrbifoldMordell

universe u

open TensorProduct IsLocalRing
variable {R S : Type u} [CommRing R] [CommRing S]

private theorem tensor_one_zero [Algebra R S] (I : Ideal R) (z : S) :
    z ⊗ₜ[R] (1 : R ⧸ I) = 0 ↔ z ∈ I.map (algebraMap R S) := by
  rw [← tensorQuotEquivQuotSMul_symm_mk, map_eq_zero_iff _ (LinearEquiv.injective _),
    Submodule.Quotient.mk_eq_zero,Ideal.smul_top_eq_map]
  rfl

/-- Flatness preserves quotients of ideals by principal ideals. -/
theorem flat_preservesColons (f : R →+* S) (hf : f.Flat) : PreservesColons f := by
  letI : Algebra R S := f.toAlgebra
  haveI : Module.Flat R S := hf
  intro I a
  let P := I.colon (Ideal.span {a})
  let l := LinearMap.mulRight R a
  let g := P.mapQ I l (fun z hz => Ideal.mem_colon_singleton.mp hz)
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero P).mpr
      (Ideal.mem_colon_singleton.mpr ((Submodule.Quotient.mk_eq_zero I).mp hx))
  have hg : g 1 = a • (1 : R ⧸ I) := by
    change Ideal.Quotient.mk I (1*a) = algebraMap R (R ⧸ I) a * 1
    rw [one_mul,mul_one]; rfl
  ext z
  rw [Ideal.mem_colon_singleton,mul_comm z]
  have H := Module.Flat.lTensor_preserves_injective_linearMap (M := S) g hi
  change z ∈ P.map (algebraMap R S) ↔ f a * z ∈ I.map (algebraMap R S)
  rw [← tensor_one_zero P z,← tensor_one_zero I (f a * z),
    ← map_eq_zero_iff _ H,LinearMap.lTensor_tmul,hg,← smul_tmul]
  rfl

private theorem maximal_coheight (A : Type u) [CommRing A] [IsLocalRing A] :
    Order.coheight (maximalIdeal A) = 1 := by
  have h := (maximalIdeal.isMaximal A).out
  apply le_antisymm
  · rw [← Nat.cast_one (R := ENat)]
    apply Order.coheight_le_coe_iff.mpr
    intro J hj
    rw [h.2 J hj,Order.coheight_top]
    simp
  · have H := Order.coheight_add_one_le (show maximalIdeal A < (⊤ : Ideal A) from
      lt_top_iff_ne_top.mpr h.1)
    rw [Order.coheight_top,zero_add] at H
    exact H

/-- A flat local extension with field closed fibre preserves the
length of an Artinian local ring, even for infinite residue extensions. -/
theorem flat_local_length [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R]
    [Ring.KrullDimLE 0 R] (f : R →+* S) (hf : f.Flat)
    (hm : (maximalIdeal R).map f = maximalIdeal S) :
    Module.length S S = Module.length R R := by
  obtain ⟨ps,hps⟩ := exists_primeFiltration (⊥ : Ideal R)
  have H (A : Type u) [CommRing A] :
      Module.length A A = Order.coheight (⊥ : Ideal A) := by
    rw [length_of_surjection (RingHom.id A) Function.surjective_id]
    rfl
  have hfid : PreservesColons (RingHom.id R) := by intro I a; simp
  have h₁ := hps.colength_map f (flat_preservesColons f hf)
  have h₂ := hps.colength_map _ hfid
  rw [Ideal.map_bot] at h₁ h₂
  rw [H,H,h₁,h₂]
  congr 1
  apply List.map_congr_left
  intro p hp
  have he := eq_maximalIdeal ((Ring.krullDimLE_zero_iff.mp
    (inferInstance : Ring.KrullDimLE 0 R)) p (hps.mem hp).1)
  rw [he,hm,Ideal.map_id,maximal_coheight,maximal_coheight]

end OrbifoldMordell
