import OrbifoldMordell.SpecializeTangent

namespace OrbifoldMordell
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped AlgebraicGeometry
universe u
open private OrbifoldMordell.spec_fibre_parameter from OrbifoldMordell.ComponentStalks

section
variable {k : Type u} [Field k] {M : Scheme.{u}} (π : M ⟶ Spec (.of (PowerSeries k)))
    {U : M.Opens} (hU : IsAffineOpen U)

private theorem affine_parameter_value (x : M) (hx : x ∈ U) :
    (M.presheaf.germ U x hx).hom ((Spec.preimage (hU.fromSpec ≫ π)).hom PowerSeries.X) =
      fibreParameter π x := by
  let F := (Scheme.ΓSpecIso (.of (PowerSeries k))).inv ≫ π.appTop ≫
    M.presheaf.germ ⊤ x trivial
  have H : Spec.preimage (hU.fromSpec ≫ π) ≫ M.presheaf.germ U x hx = F := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage,← Category.assoc, ← OrbifoldMordell.spec_fibre_parameter]
    exact congrArg (· ≫ π) (hU.fromSpecStalk_eq_fromSpecStalk hx)
  exact congrArg (fun l : CommRingCat.of (PowerSeries k) ⟶ M.presheaf.stalk x =>
    l.hom PowerSeries.X) H

/-- Turn the specialization on the affine chart into a globally closed
point. The prime detected there is the kernel of the chosen evaluation. -/
private theorem closed_at_evaluation [IsSeparated π]
    (g : Γ(M,U) →+* k)
    (hg : g.comp (Spec.preimage (hU.fromSpec ≫ π)).hom = PowerSeries.constantCoeff k) :
    ∃ z : U, IsClosed ({z.val} : Set M) ∧ (hU.primeIdealOf z).asIdeal = RingHom.ker g := by
  let a := CommRingCat.ofHom g
  let P := Spec.map a ≫ hU.fromSpec
  let y := closedPoint k
  let x := P.base y
  have hu : x ∈ U := by
    rw [← SetLike.mem_coe,← hU.range_fromSpec]
    exact ⟨(Spec.map a).base y,rfl⟩
  have hP : P ≫ π = Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)) := by
    unfold P
    rw [Category.assoc, ← Spec.map_preimage (hU.fromSpec ≫ π),← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext hg)
  haveI : IsClosedImmersion (P ≫ π) := by
    rw [hP]
    exact IsClosedImmersion.spec_of_surjective _ (fun z =>
      ⟨PowerSeries.C k z,PowerSeries.constantCoeff_C z⟩)
  haveI := IsProper.of_comp_of_isSeparated P π
  have hr : Set.range P.base = {x} := by
    ext z
    constructor
    · rintro ⟨b,rfl⟩
      rw [show b = y from Subsingleton.elim (α := PrimeSpectrum k) _ _]
      exact Set.mem_singleton _
    · rintro rfl
      exact ⟨y,rfl⟩
  refine ⟨⟨x,hu⟩,hr ▸ P.isClosedMap.isClosed_range,?_⟩
  have he : hU.primeIdealOf ⟨x,hu⟩ = (Spec.map a).base y :=
    hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf _)
  rw [he]
  change Ideal.comap g (maximalIdeal k) = RingHom.ker g
  rw [isField_iff_maximalIdeal_eq.mp (Field.toIsField k),RingHom.ker_eq_comap_bot]

end

private theorem simple_in_localization {A R : Type u} [CommRing A] [CommRing R] [IsLocalRing R]
    [Algebra A R] (P : Ideal A) [P.IsPrime] [IsLocalization.AtPrime R P] (w : A)
    (hw : w ∈ P) (h : ∀ a, a*w ∈ P^2 → a ∈ P) :
    algebraMap A R w ∈ maximalIdeal R ∧ algebraMap A R w ∉ (maximalIdeal R)^2 := by
  refine ⟨(IsLocalization.AtPrime.to_map_mem_maximal_iff R P w).mpr hw, fun hh => ?_⟩
  have he : P.map (algebraMap A R) = maximalIdeal R := by
    conv_lhs => rhs; rw [← IsLocalization.AtPrime.comap_maximalIdeal R P]
    exact IsLocalization.map_comap P.primeCompl R _
  rw [← he, ← Ideal.map_pow] at hh
  obtain ⟨a,ha,hA⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    P.primeCompl R _ _).mp hh
  exact ha (h a hA)

section
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {M : Scheme.{u}} (π : M ⟶ Spec (.of (PowerSeries k)))
    [LocallyOfFiniteType π] [IsSeparated π] [AlgebraicGeometry.IsIntegral M]

/-- On an affine neighbourhood of a point of the special fibre where w
is a uniformizer, there is a closed zero of w with nonzero cotangent class. -/
theorem affine_closed_parameter {U : M.Opens} (hU : IsAffineOpen U)
    (x : M) (hx : x ∈ U) (w : Γ(M,U))
    (ht : fibreParameter π x ∈ maximalIdeal (M.presheaf.stalk x))
    (hw : (M.presheaf.germ U x hx).hom w ≠ 0)
    (hm : maximalIdeal (M.presheaf.stalk x) =
      Ideal.span {(M.presheaf.germ U x hx).hom w}) :
    ∃ z : U, IsClosed ({z.val} : Set M) ∧
      (M.presheaf.germ U z.val z.property).hom w ∈ maximalIdeal _ ∧
      (M.presheaf.germ U z.val z.property).hom w ∉ (maximalIdeal (M.presheaf.stalk z.val))^2 := by
  let R := M.presheaf.stalk x
  let f := Spec.preimage (hU.fromSpec ≫ π)
  have hf : f.hom.FiniteType := by
    apply HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) |>.mp
    rw [show Spec.map f = _ from Spec.map_preimage _]
    infer_instance
  let a := (M.presheaf.germ U x hx).hom
  letI : Algebra k R := (a.comp (f.hom.comp (PowerSeries.C k))).toAlgebra
  haveI : IsDomain R := Function.Injective.isDomain (algebraMap R M.functionField)
    (IsFractionRing.injective R M.functionField)
  obtain ⟨D,hd,hc⟩ := parameter_tangent k (a w) hw hm
  let v := (residue R).comp a
  let E : TangentAt v :=
    { d := fun z => D.d (a z)
      add := fun y z => by rw [map_add,D.add]
      mul := fun y z => by rw [map_mul,D.mul]; rfl }
  have ht' : v (f.hom PowerSeries.X) = 0 := by
    apply (residue_eq_zero_iff _).mpr
    rw [show a (f.hom PowerSeries.X) = _ from affine_parameter_value π hU x hx]
    exact ht
  have hw' : v w = 0 := (residue_eq_zero_iff _).mpr (by
    rw [hm];exact Ideal.mem_span_singleton_self _)
  obtain ⟨g,hg,hgw,hs⟩ := specialize_tangent f.hom hf v E ht' hc w hw' hd
  obtain ⟨z,hz,hP⟩ := closed_at_evaluation π hU g hg
  letI := (M.presheaf.germ U z.val z.property).hom.toAlgebra
  haveI := hU.isLocalization_stalk z
  refine ⟨z,hz,simple_in_localization (R := M.presheaf.stalk z.val)
    (hU.primeIdealOf z).asIdeal w ?_ ?_⟩
  · rw [hP]
    exact hgw
  · rw [hP]
    exact hs

omit [CharZero k] [IsAlgClosed k] [LocallyOfFiniteType π] [IsSeparated π] [AlgebraicGeometry.IsIntegral M] in
/-- Spread a power equation in one model stalk to an open
neighbourhood, keeping the cofactor invertible throughout. -/
theorem spread_parameter_power (x : M) (m : ℕ) (w v : M.presheaf.stalk x)
    (hv : IsUnit v) (ht : fibreParameter π x = w^m*v) :
    ∃ (U : M.Opens) (hx : x ∈ U) (s : Γ(M,U)),
      (M.presheaf.germ U x hx).hom s = w ∧
      ∀ (z : M) (hz : z ∈ U), ∃ b : M.presheaf.stalk z, IsUnit b ∧
        fibreParameter π z = ((M.presheaf.germ U z hz).hom s)^m*b := by
  obtain ⟨W,hxW,u,hu⟩ := M.presheaf.germ_exist x w
  obtain ⟨V,hxV,d,hd⟩ := M.presheaf.germ_exist x v
  let T := W ⊓ V
  have hxT : x ∈ T := ⟨hxW,hxV⟩
  let iw : T ⟶ W := homOfLE inf_le_left
  let iv : T ⟶ V := homOfLE inf_le_right
  let a := (M.presheaf.map iw.op).hom u
  let b := (M.presheaf.map iv.op).hom d
  let t := ((Scheme.ΓSpecIso (.of (PowerSeries k))).inv ≫ π.appTop).hom PowerSeries.X
  have ha : (M.presheaf.germ T x hxT).hom a = w :=
    (M.presheaf.germ_res_apply iw x hxT u).trans hu
  have hb : (M.presheaf.germ T x hxT).hom b = v :=
    (M.presheaf.germ_res_apply iv x hxT d).trans hd
  have H : (M.presheaf.germ ⊤ x trivial).hom t =
      (M.presheaf.germ T x hxT).hom (a^m*b) := by
    rw [map_mul,map_pow,ha,hb]
    exact ht
  obtain ⟨O,hxO,i,j,hO⟩ := M.presheaf.germ_eq x (show x ∈ (⊤ : M.Opens) from trivial) hxT t (a^m*b) H
  let U := O ⊓ M.basicOpen b
  have hxU : x ∈ U := ⟨hxO,(M.mem_basicOpen b x hxT).mpr (hb.symm ▸ hv)⟩
  let l : U ⟶ T := homOfLE (inf_le_left.trans j.le)
  refine ⟨U,hxU,(M.presheaf.map l.op).hom a,
    (M.presheaf.germ_res_apply l x hxU a).trans ha,?_⟩
  intro z hz
  have hzO : z ∈ O := hz.1
  have hzT : z ∈ T := j.le hzO
  refine ⟨(M.presheaf.germ T z hzT).hom b,(M.mem_basicOpen b z hzT).mp hz.2,?_⟩
  have he := congrArg (M.presheaf.germ O z hzO).hom hO
  rw [M.presheaf.germ_res_apply,M.presheaf.germ_res_apply,map_mul,map_pow] at he
  rw [M.presheaf.germ_res_apply]
  exact he

/-- Pass from a uniformizing equation at a component generic point
to a power of a regular parameter at a closed point. -/
theorem closed_parameter_of_generic (x : M) (m : ℕ) (w v : M.presheaf.stalk x)
    (h0 : w ≠ 0) (hm : maximalIdeal (M.presheaf.stalk x) = Ideal.span {w})
    (hv : IsUnit v) (ht : fibreParameter π x = w^m*v)
    (htm : fibreParameter π x ∈ maximalIdeal (M.presheaf.stalk x)) :
    ∃ (z : M) (_ : IsClosed ({z} : Set M)) (a b : M.presheaf.stalk z),
      IsUnit b ∧ fibreParameter π z = a^m*b ∧
        a ∈ maximalIdeal _ ∧ a ∉ (maximalIdeal (M.presheaf.stalk z)) ^ 2 := by
  obtain ⟨U,hx,s,hs,h⟩ := spread_parameter_power π x m w v hv ht
  obtain ⟨A,i,hi,hx',hle⟩ := Scheme.exists_affine_mem_range_and_range_subset hx
  let V := i.opensRange
  let j : V ⟶ U := homOfLE hle
  let c := (M.presheaf.map j.op).hom s
  have hc : (M.presheaf.germ V x hx').hom c = w :=
    (M.presheaf.germ_res_apply j x hx' s).trans hs
  obtain ⟨z,hz,hz₁,hz₂⟩ := affine_closed_parameter π (isAffineOpen_opensRange i) x hx' c htm
    (by rw [hc];exact h0) (by rw [hc];exact hm)
  obtain ⟨b,hb,he⟩ := h z.val (hle z.property)
  refine ⟨z.val,hz,_,b,hb,?_,hz₁,hz₂⟩
  unfold c
  rw [M.presheaf.germ_res_apply]
  exact he

/-- The closed-point parameter condition follows from the model
hypotheses. The exponent is measured in the given scheme fibre. -/
theorem componentParameters [Flat π] (hreg : RegularScheme M) :
    HasComponentParameters π := by
  rintro m ⟨y,hy⟩
  let b := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k))
  let x := (pullback.fst π b).base y.val
  have hp : 0 < m := by
    have H : 0 < componentLength _ y := Module.length_pos
    rw [hy] at H
    exact_mod_cast H
  obtain ⟨w,v,hm,hv,ht⟩ := generic_component_parameter π hreg y m hy
  have hn : w ≠ 0 := by
    intro e
    apply fibreParameter_ne_zero π x
    rw [ht,e,zero_pow hp.ne',zero_mul]
  have htm : fibreParameter π x ∈ maximalIdeal (M.presheaf.stalk x) := by
    rw [ht,hm,Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_left (dvd_pow_self w hp.ne') v
  exact closed_parameter_of_generic π x m w v hn hm hv ht htm

/-- Component realization, the closed-degree inclusion used in the
proof of Lemma 2.1. No factoriality or resolution is assumed. -/
theorem componentRealization [Flat π] (hreg : RegularScheme M) :
    ComponentRealization π :=
  componentRealization_of_parameters π hreg (componentParameters π hreg)

end

/-- An alternative reduction via factoriality of the local rings.
The unconditional proof in LocalIndex bypasses this route. -/
theorem localIndex_of_factorial (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (factorial : ∀ (M : Scheme.{u}) (π : M ⟶ Spec (.of (PowerSeries k))),
      let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
      let ρ := pullback.snd π η
      AlgebraicGeometry.IsIntegral M → RegularScheme M → IsProper π → Flat π →
        GeometricallyIntegral ρ → IsSmooth ρ → FactorialStalks M) :
    LocalIndexStatement k := by
  apply localIndex_of_factorial_and_realization
  intro M π η ρ hi hreg hp hflat hg hs
  exact ⟨factorial M π hi hreg hp hflat hg hs,componentRealization π hreg⟩

end OrbifoldMordell
