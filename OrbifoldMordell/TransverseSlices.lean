import OrbifoldMordell.ParameterChange

namespace OrbifoldMordell

universe u

section Slices
open IsLocalRing
variable {k R : Type*} [Field k] [CommRing R] [IsLocalRing R]

/-- Cut a local scheme by I. If w generates the remaining maximal ideal
and is not nilpotent modulo I, a prime over I avoiding w gives a branch.
Its expansion produces a formal disk on which w is the coordinate. -/
theorem slice_expansion (ι : k →+* R) (hs : Function.Surjective ((residue R).comp ι))
    (I : Ideal R) (w : R) (hm : maximalIdeal R = I ⊔ Ideal.span {w})
    (hn : w ∉ I.radical) :
    ∃ b : R →+* PowerSeries k, b w = PowerSeries.X ∧ ∀ a : k, b (ι a) = PowerSeries.C k a := by
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf] at hn
  push_neg at hn
  obtain ⟨P,⟨hI,hP⟩,hw⟩ := hn
  let q := Ideal.Quotient.mk P
  have hp := le_maximalIdeal hP.ne_top
  let r := Ideal.Quotient.lift P (residue R) (fun x hx => (residue_eq_zero_iff x).mpr (hp hx))
  let e := RingEquiv.ofBijective ((residue R).comp ι) ⟨RingHom.injective _,hs⟩
  let c := e.symm.toRingHom.comp r
  have hzero (x : R) : c (q x) = 0 ↔ x ∈ maximalIdeal R := by
    change e.symm (residue R x) = 0 ↔ _
    rw [map_eq_zero_iff _ e.symm.injective, residue_eq_zero_iff]
  have hw' : w ∈ maximalIdeal R := by
    rw [hm]
    exact (show Ideal.span {w} ≤ I ⊔ Ideal.span {w} from le_sup_right)
      (Ideal.subset_span (by simp))
  have hd (x : R ⧸ P) (hx : c x = 0) : q w ∣ x := by
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    have H := (hzero y).mp hx
    rw [hm, Submodule.mem_sup] at H
    obtain ⟨z,hz,u,hu,rfl⟩ := H
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hu
    exact ⟨q a, by rw [map_add, show q z = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hI hz),
      zero_add, map_mul]⟩
  obtain ⟨b,hb,hc⟩ := uniformizer_expansion (q.comp ι) c (fun a => e.symm_apply_apply a)
    (q w) (mt Ideal.Quotient.eq_zero_iff_mem.mp hw) ((hzero w).mpr hw') hd
  exact ⟨b.comp q, hb, hc⟩

end Slices

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open private OrbifoldMordell.spec_fibre_parameter from OrbifoldMordell.ComponentStalks

section ModelSlices
variable {k : Type u} [Field k] [IsAlgClosed k] {M : Scheme.{u}}
    (π : M ⟶ Spec (.of (PowerSeries k)))

/-- At a closed point of the special fibre all residual constants are
obtained from k, for the k-structure induced by the model. -/
theorem closed_special_residue [LocallyOfFiniteType π] (x : M) (hx : IsClosed ({x} : Set M))
    (ht : fibreParameter π x ∈ IsLocalRing.maximalIdeal (M.presheaf.stalk x)) :
    let F := (Scheme.ΓSpecIso (.of (PowerSeries k))).inv ≫ π.appTop ≫
      M.presheaf.germ ⊤ x trivial
    Function.Surjective ((IsLocalRing.residue _).comp (F.hom.comp (PowerSeries.C k))) := by
  intro F
  haveI : IsClosedImmersion (M.fromSpecResidueField x) := by
    apply IsClosedImmersion.of_isPreimmersion
    have H : Set.range (M.fromSpecResidueField x).base = {x} := by
      ext y
      constructor
      · rintro ⟨z,rfl⟩
        exact Scheme.fromSpecResidueField_apply x z
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        subst y
        exact ⟨IsLocalRing.closedPoint (M.residueField x), Scheme.fromSpecResidueField_apply x _⟩
    rwa [H]
  let g := (F ≫ M.residue x).hom
  let c := g.comp (PowerSeries.C k)
  have hg : LocallyOfFiniteType (Spec.map (F ≫ M.residue x)) := by
    rw [Spec.map_comp, show Spec.map F = _ from (OrbifoldMordell.spec_fibre_parameter π x).symm,
      ← Category.assoc]
    exact (inferInstance : LocallyOfFiniteType (M.fromSpecResidueField x ≫ π))
  have heq : g = c.comp (PowerSeries.constantCoeff k) := by
    apply RingHom.ext
    intro z
    change g z = g (PowerSeries.C k (PowerSeries.constantCoeff k z))
    rw [← sub_eq_zero, ← map_sub]
    have hd : PowerSeries.X ∣ z - PowerSeries.C k (PowerSeries.constantCoeff k z) := by
      rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
    obtain ⟨v,hv⟩ := hd
    have H : g PowerSeries.X = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr ht
    rw [hv, map_mul, H, zero_mul]
  have hf : g.FiniteType := HasRingHomProperty.Spec_iff.mp hg
  rw [heq] at hf
  letI : Algebra k (M.residueField x) := c.toAlgebra
  haveI : Algebra.FiniteType k (M.residueField x) := (show c.FiniteType from hf.of_comp_finiteType)
  haveI : FiniteDimensional k (M.residueField x) :=
    finite_of_finite_type_of_isJacobsonRing k (M.residueField x)
  exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := M.residueField x)).2

/-- A geometric slice condition. It only asks for data in
a closed-point stalk, with no formal disk or extension field specified. -/
def HasTransverseSlices : Prop :=
  let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
  ∀ m ∈ componentDegrees Y,
    ∃ (x : M) (_ : IsClosed ({x} : Set M)) (w v : M.presheaf.stalk x)
      (I : Ideal (M.presheaf.stalk x)),
      IsUnit v ∧ fibreParameter π x = w^m*v ∧
      IsLocalRing.maximalIdeal _ = I ⊔ Ideal.span {w} ∧ w ∉ I.radical

/-- At a closed point with a transverse slice, form the disk, normalize
the parameter, and compare the resulting morphism with the base map. -/
theorem transverseDisk_of_slice [CharZero k] [LocallyOfFiniteType π]
    {m : ℕ} (hm : 0 < m) (x : M) (hx : IsClosed ({x} : Set M))
    (w v : M.presheaf.stalk x) (I : Ideal (M.presheaf.stalk x))
    (hv : IsUnit v) (ht : fibreParameter π x = w^m*v)
    (hi : IsLocalRing.maximalIdeal _ = I ⊔ Ideal.span {w})
    (hn : w ∉ I.radical) : TransverseDisk π hm := by
  let F := (Scheme.ΓSpecIso (.of (PowerSeries k))).inv ≫ π.appTop ≫
    M.presheaf.germ ⊤ x trivial
  have hw : w ∈ IsLocalRing.maximalIdeal (M.presheaf.stalk x) := by
    rw [hi]
    exact (show Ideal.span {w} ≤ I ⊔ Ideal.span {w} from le_sup_right)
      (Ideal.subset_span (by simp))
  have htm : fibreParameter π x ∈ IsLocalRing.maximalIdeal (M.presheaf.stalk x) := by
    rw [ht]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hw _ hm)
  obtain ⟨a,ha,ha'⟩ := slice_expansion (F.hom.comp (PowerSeries.C k))
    (closed_special_residue π x hx htm) I w hi hn
  obtain ⟨b,hb,hb'⟩ := normalize_disk hm (a.comp F.hom) ha' (a w) (a v)
    (ha.symm ▸ PowerSeries.X_irreducible) (hv.map a) (by
      change a (fibreParameter π x) = _
      rw [ht,map_mul,map_pow])
  refine ⟨x, CommRingCat.ofHom (b.comp a), ?_, w, hb'⟩
  rw [Category.assoc, OrbifoldMordell.spec_fibre_parameter, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext hb)

theorem transverseDisks_of_slices [CharZero k] [LocallyOfFiniteType π]
    (h : HasTransverseSlices π) : HasTransverseDisks π := by
  intro m hm
  have hp : 0 < m := by
    obtain ⟨z,hz⟩ := hm
    have H : 0 < componentLength _ z := Module.length_pos
    rw [hz] at H
    exact_mod_cast H
  obtain ⟨x,hx,w,v,I,hv,ht,hi,hn⟩ := h m hm
  exact ⟨hp, transverseDisk_of_slice π hp x hx w v I hv ht hi hn⟩

theorem componentRealization_of_slices [CharZero k] [LocallyOfFiniteType π] [IsSeparated π]
    (h : HasTransverseSlices π) : ComponentRealization π :=
  componentRealization_of_transverseDisks π (transverseDisks_of_slices π h)

/-- A reduction of Lemma 2.1 to local factoriality and existence of
closed points with transverse slices. Neither is assumed globally. -/
theorem localIndex_of_factorial_and_transverse_slices (k : Type u) [Field k] [CharZero k]
    [IsAlgClosed k]
    (geometry : ∀ (M : Scheme.{u}) (π : M ⟶ Spec (.of (PowerSeries k))),
      let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
      let ρ := pullback.snd π η
      AlgebraicGeometry.IsIntegral M → RegularScheme M → IsProper π → Flat π →
        GeometricallyIntegral ρ → IsSmooth ρ → FactorialStalks M ∧ HasTransverseSlices π) :
    LocalIndexStatement k := by
  apply localIndex_of_factorial_and_realization
  intro M π η ρ hi hreg hp hflat hg hs
  obtain ⟨hfac,ht⟩ := geometry M π hi hreg hp hflat hg hs
  exact ⟨hfac,componentRealization_of_slices π ht⟩

end ModelSlices
end OrbifoldMordell
