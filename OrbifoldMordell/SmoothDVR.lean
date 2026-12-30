import OrbifoldMordell.ParameterTangent
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace OrbifoldMordell
open IsLocalRing
universe u

section
variable (K : Type u) [Field K] [CharZero K] {R : Type u} [CommRing R] [IsLocalRing R]
    [Algebra K R]

/-- Every nonzero cotangent class over a characteristic-zero field
is detected by a derivation into the residue field. -/
theorem cotangent_derivation (x : R) (hx : x ∈ maximalIdeal R)
    (hx' : x ∉ (maximalIdeal R)^2) :
    ∃ D : Derivation K R (ResidueField R), D x ≠ 0 := by
  let B := R ⧸ maximalIdeal R ^ 2
  let q := Ideal.Quotient.mkₐ K (maximalIdeal R ^ 2)
  let c := IsScalarTower.toAlgHom K R (ResidueField R)
  obtain ⟨s,hs⟩ := first_order_section K R
  letI : Algebra (ResidueField R) B := s.toRingHom.toAlgebra
  have hn : q x ∉ (⊥ : Submodule (ResidueField R) B) := fun h =>
    hx' (Ideal.Quotient.eq_zero_iff_mem.mp (show q x = 0 from h))
  obtain ⟨l,hl,_⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hn inferInstance
  let f := fun z => q z - s (c z)
  have fmul (a b : R) : f a * f b = 0 := by
    have H (z : R) : ∃ t, t ∈ maximalIdeal R ∧ f z = q t := by
      obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective (s (c z))
      have ht : c u = c z := (congrArg (Ideal.Quotient.liftₐ _
        (IsScalarTower.toAlgHom K R (ResidueField R)) (fun y hy =>
        (residue_eq_zero_iff y).mpr ((Ideal.pow_le_self two_ne_zero) hy))) hu).trans (hs _)
      refine ⟨z-u,(residue_eq_zero_iff _).mp ?_,?_⟩
      · change c (z-u) = 0
        rw [map_sub,ht,sub_self]
      · unfold f
        rw [map_sub,show q u = _ from hu]
    obtain ⟨a',ha,he⟩ := H a
    obtain ⟨b',hb,he'⟩ := H b
    rw [he,he',← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [sq];exact Ideal.mul_mem_mul ha hb)
  have hlin (z : ResidueField R) (b : B) : l (s z * b) = z * l b :=
    l.map_smul z b
  let d : R →ₗ[K] ResidueField R :=
    { toFun := fun a => l (f a)
      map_add' := by
        intro a b
        unfold f
        rw [map_add,map_add,map_add,add_sub_add_comm,map_add]
      map_smul' := by
        intro a b
        change l (f (a • b)) = a • l (f b)
        unfold f
        rw [Algebra.smul_def,map_mul,map_mul,map_mul,q.commutes,c.commutes,s.commutes,
          ← mul_sub,← s.commutes,hlin,Algebra.smul_def] }
  have hd (a b : R) : d (a*b) = a • d b + b • d a := by
    have H : f (a*b) = s (c a) * f b + s (c b) * f a := by
      have h := fmul a b
      unfold f at h ⊢
      rw [map_mul,map_mul,map_mul]
      linear_combination h
    change l (f (a*b)) = c a * l (f b) + c b * l (f a)
    rw [H,map_add,hlin,hlin]
  refine ⟨Derivation.mk' d hd,?_⟩
  change l (q x - s (c x)) ≠ 0
  rw [show c x = 0 from (residue_eq_zero_iff _).mpr hx,map_zero,sub_zero]
  exact hl

/-- For projective differentials, every nonzero cotangent class can
be differentiated to a unit in the local ring itself. -/
theorem derivative_unit [Module.Projective R (KaehlerDifferential K R)]
    (x : R) (hx : x ∈ maximalIdeal R) (hx' : x ∉ (maximalIdeal R)^2) :
    ∃ D : Derivation K R R, IsUnit (D x) := by
  obtain ⟨d,hd⟩ := cotangent_derivation K x hx hx'
  let r := Algebra.linearMap R (ResidueField R)
  obtain ⟨f,hf⟩ := Module.projective_lifting_property r d.liftKaehlerDifferential residue_surjective
  refine ⟨f.compDer (KaehlerDifferential.D K R),(residue_ne_zero_iff_isUnit _).mp ?_⟩
  change (r.comp f) (KaehlerDifferential.D K R x) ≠ 0
  rwa [hf,Derivation.liftKaehlerDifferential_comp_D]

/-- In characteristic zero a derivation killing x cannot send an
element of the radical of (x) to a unit if x lies in the maximal ideal. -/
theorem derivative_nonunit_of_radical (D : Derivation K R R) {x y : R}
    (hx : x ∈ maximalIdeal R) (hd : D x = 0) (hy : y ∈ (Ideal.span {x}).radical) :
    D y ∈ maximalIdeal R := by
  by_contra hu
  have he := not_mem_maximalIdeal.mp hu
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hy
  induction n with
  | zero =>
    rw [pow_zero] at hn
    have H := ((Ideal.span_singleton_le_iff_mem _).mpr hx) hn
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr H)
  | succ n ih =>
    have H : D (y^(n+1)) ∈ Ideal.span {x} := by
      obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hn
      rw [ha,D.leibniz,hd,smul_zero,add_zero,smul_eq_mul]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    have hunit : IsUnit ((n+1 : ℕ) : R) := by
      simpa only [map_natCast] using
        (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) :
          ((n+1 : ℕ) : K) ≠ 0)).map (algebraMap K R)
    rw [D.leibniz_pow,Nat.add_sub_cancel,smul_eq_mul,nsmul_eq_mul,
      Ideal.unit_mul_mem_iff_mem _ hunit,mul_comm,Ideal.unit_mul_mem_iff_mem _ he] at H
    exact ih H

/-- A one-dimensional local ring with projective differentials has
principal maximal ideal. In the intended application formal smoothness
gives projectivity and the curve dimension gives the radical condition. -/
theorem curve_parameter_of_projective [IsNoetherianRing R]
    [Module.Projective R (KaehlerDifferential K R)] (hm : maximalIdeal R ≠ ⊥)
    (hr : ∀ x ∈ maximalIdeal R, x ≠ 0 → maximalIdeal R ≤ (Ideal.span {x}).radical) :
    ∃ x : R, x ≠ 0 ∧ maximalIdeal R = Ideal.span {x} := by
  have hn : ¬ maximalIdeal R ≤ (maximalIdeal R)^2 := by
    intro h
    apply hm
    refine le_bot_iff.mp (Submodule.le_of_le_smul_of_le_jacobson_bot
      (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson ⊥) ?_)
    rw [bot_sup_eq]
    rw [sq] at h
    exact h
  obtain ⟨x,hx,hx'⟩ := SetLike.not_le_iff_exists.mp hn
  have h0 : x ≠ 0 := fun h => hx' (h.symm ▸ (maximalIdeal R ^ 2).zero_mem)
  obtain ⟨D,hD⟩ := derivative_unit K x hx hx'
  refine ⟨x,h0,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hx)⟩
  apply Submodule.le_of_le_smul_of_le_jacobson_bot
    (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson ⊥)
  intro y hy
  obtain ⟨a,ha⟩ := (hD.dvd : D x ∣ D y)
  let z := y - a*x
  have hz : z ∈ maximalIdeal R := (maximalIdeal R).sub_mem hy ((maximalIdeal R).mul_mem_left a hx)
  have hd : D z ∈ maximalIdeal R := by
    unfold z
    rw [D.map_sub,D.leibniz,smul_eq_mul,smul_eq_mul,ha,mul_comm (D x),sub_add_cancel_left]
    exact (maximalIdeal R).neg_mem ((maximalIdeal R).mul_mem_right _ hx)
  have hz' : z ∈ (maximalIdeal R)^2 := by
    by_contra hh
    obtain ⟨E,hE⟩ := derivative_unit K z hz hh
    let F : Derivation K R R := D x • E - E x • D
    have H := derivative_nonunit_of_radical K F hx (by
      simp only [F,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul,mul_comm,sub_self])
      (hr x hx h0 hz)
    simp only [F,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul] at H
    exact (not_mem_maximalIdeal.mpr (hD.mul hE))
      (by simpa using (maximalIdeal R).add_mem H ((maximalIdeal R).mul_mem_left (E x) hd))
  rw [sq] at hz'
  exact Submodule.mem_sup.mpr ⟨a*x,Ideal.mem_span_singleton.mpr (dvd_mul_left _ _),
    z,hz',add_sub_cancel _ _⟩

end
end OrbifoldMordell
