import OrbifoldMordell.FlatDisk

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped AlgebraicGeometry

private theorem powerseries_reduction {k T : Type u} [Field k] [CommRing T]
    (a : PowerSeries k →+* T) (h : a PowerSeries.X = 0) (z : PowerSeries k) :
    a z = a (PowerSeries.C k (PowerSeries.constantCoeff k z)) := by
  obtain ⟨r,hr⟩ : PowerSeries.X ∣ z - PowerSeries.C k (PowerSeries.constantCoeff k z) := by
    rw [PowerSeries.X_dvd_iff,map_sub,PowerSeries.constantCoeff_C,sub_self]
  rw [← sub_eq_zero,← map_sub,hr,map_mul,h,zero_mul]

private theorem stalk_over {X C : Scheme.{u}} (f : X ⟶ C) (y : X) (x : C) (he : f.base y = x) :
    ∃ r : C.presheaf.stalk x ⟶ X.presheaf.stalk y, IsLocalHom r.hom ∧
      Spec.map r ≫ C.fromSpecStalk x = X.fromSpecStalk y ≫ f := by
  subst x
  exact ⟨f.stalkMap y,inferInstance,Scheme.Spec_map_stalkMap_fromSpecStalk _⟩

namespace CurveExpansion
variable {K : Type u} [Field K] {C X : Scheme.{u}} [IsIntegral C]
    {π : C ⟶ Spec (.of K)} {x : ClosedPlace C} {k : Type u} [Field k]
    [Algebra (C.residueField x.val) k] [Algebra.IsSeparable (C.residueField x.val) k]
    (A : CurveExpansion π x (algebraMap (C.residueField x.val) k))

/-- If two first-order maps kill the parameter and agree on the
curve stalk, reduction and separability force them to agree everywhere. -/
theorem parameter_rigid {T : Type u} [CommRing T] (I : Ideal T) (hi : I ^ 2 = ⊥)
    (a b : PowerSeries k →+* T) (he : a.comp A.E = b.comp A.E)
    (hx : a PowerSeries.X = 0) (hd : ∀ z, a z - b z ∈ I) : a = b := by
  have hx' : b PowerSeries.X = 0 := by
    rw [← A.parameter]
    exact (DFunLike.congr_fun he.symm A.w).trans (by rw [RingHom.comp_apply,A.parameter,hx])
  have hc : (a.comp (PowerSeries.C k)).comp (algebraMap (C.residueField x.val) k) =
      (b.comp (PowerSeries.C k)).comp (algebraMap (C.residueField x.val) k) := by
    apply RingHom.ext
    intro z
    obtain ⟨r,hr⟩ := residue_surjective (show ResidueField (C.presheaf.stalk x.val) from z)
    change residue _ r = z at hr
    rw [← hr]
    simp only [RingHom.comp_apply,← A.centre,← powerseries_reduction a hx,← powerseries_reduction b hx']
    exact DFunLike.congr_fun he r
  have H := separable_rigid I hi _ _ hc (fun z => hd (PowerSeries.C k z))
  apply RingHom.ext
  intro z
  rw [powerseries_reduction a hx z,powerseries_reduction b hx' z]
  exact DFunLike.congr_fun H _

omit [Algebra.IsSeparable (C.residueField x.val) k] in
theorem disk_centre : A.disk.base (closedPoint (PowerSeries k)) = x.val := by
  have he : (Spec.map (CommRingCat.ofHom A.E)).base (closedPoint (PowerSeries k)) =
      closedPoint (C.presheaf.stalk x.val) := by
    apply PrimeSpectrum.ext
    change Ideal.comap A.E (maximalIdeal (PowerSeries k)) = maximalIdeal _
    ext z
    rw [Ideal.mem_comap,PowerSeries.maximalIdeal_eq_span_X,Ideal.mem_span_singleton,
      PowerSeries.X_dvd_iff,A.centre,
      map_eq_zero_iff (algebraMap (C.residueField x.val) k) (algebraMap (C.residueField x.val) k).injective,residue_eq_zero_iff]
  rw [disk,Scheme.comp_base_apply,he,Scheme.fromSpecStalk_closedPoint]

theorem disk_fibre_rigid (f : X ⟶ C) (y : (pullback f A.disk : Scheme.{u}))
    (hy : (pullback.snd f A.disk).base y = closedPoint (PowerSeries k)) :
    FibreRigid ((pullback.fst f A.disk).stalkMap y).hom := by
  let Y := pullback f A.disk
  let p := pullback.fst f A.disk
  let q := pullback.snd f A.disk
  let j := Y.fromSpecStalk y
  let l := Spec.preimage (j ≫ q)
  have hl : Spec.map l = j ≫ q := Spec.map_preimage _
  have hp : p ≫ f = q ≫ A.disk := pullback.condition
  have hxy : f.base (p.base y) = x.val := by
    rw [← Scheme.comp_base_apply,hp,Scheme.comp_base_apply,hy,A.disk_centre]
  obtain ⟨r,hr,hf⟩ := stalk_over f (p.base y) _ hxy
  have hc : r ≫ p.stalkMap y = CommRingCat.ofHom A.E ≫ l := by
    apply Spec.map_injective
    apply (cancel_mono (C.fromSpecStalk x.val)).mp
    rw [Spec.map_comp,Spec.map_comp,Category.assoc,hf,← Category.assoc,
      Scheme.Spec_map_stalkMap_fromSpecStalk,hl,Category.assoc,hp,Category.assoc]
    rfl
  intro T _ I hi a b he hz hd
  have he' : (a.comp l.hom).comp A.E = (b.comp l.hom).comp A.E := by
    rw [RingHom.comp_assoc,RingHom.comp_assoc]
    have H : l.hom.comp A.E = (p.stalkMap y).hom.comp r.hom := congrArg CommRingCat.Hom.hom hc.symm
    rw [H,← RingHom.comp_assoc,← RingHom.comp_assoc,he]
  have hx : (a.comp l.hom) PowerSeries.X = 0 := by
    rw [← A.parameter,RingHom.comp_apply]
    have e : l.hom (A.E A.w) = (p.stalkMap y).hom (r.hom A.w) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc.symm) A.w
    rw [e]
    apply hz
    exact ((local_hom_TFAE r.hom).out 0 3 rfl rfl).mp hr
      (show A.w ∈ maximalIdeal _ from A.generates.symm ▸ Ideal.mem_span_singleton_self _)
  have H := A.parameter_rigid I hi _ _ he' hx (fun z => hd (l.hom z))
  refine congrArg CommRingCat.Hom.hom (show CommRingCat.ofHom a = CommRingCat.ofHom b from ?_)
  apply Spec.map_injective
  apply (cancel_mono j).mp
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc]; exact stalk_test_eq p y a b he
  · rw [Category.assoc,Category.assoc,← hl,← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext H)

end CurveExpansion
end OrbifoldMordell
