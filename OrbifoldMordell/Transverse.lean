import OrbifoldMordell.ComponentStalks

namespace OrbifoldMordell

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u

open private OrbifoldMordell.distinct_orders_prevent_zero OrbifoldMordell.residue_injective
  from OrbifoldMordell.Spectrum
open private OrbifoldMordell.finrank_over_fieldRange from OrbifoldMordell.ResidueDegrees
open private OrbifoldMordell.to_stalk_of_specializes from OrbifoldMordell.ComponentStalks

section
open HahnSeries
variable {k L : Type u} [Field k] [Field L]

private theorem divisor_of_range_degree {K U : Type u} [Field K] [Field U]
    [Algebra K L] (g : L →+* U) (f : K →+* U)
    (hc : ∀ a, g (algebraMap K L a) = f a) :
    Module.finrank K L ∣ Module.finrank f.fieldRange U := by
  letI : Algebra L U := g.toAlgebra
  letI : Algebra K U := f.toAlgebra
  haveI : IsScalarTower K L U := IsScalarTower.of_algebraMap_eq fun a => (hc a).symm
  have H : Module.finrank K U = Module.finrank f.fieldRange U := OrbifoldMordell.finrank_over_fieldRange K U
  exact ⟨_, H.symm.trans (Module.finrank_mul_finrank K L U).symm⟩

/-- An intermediate field containing an element of order one already has
the whole ramification degree. The powers 1,w,…,wᵉ⁻¹ cannot cancel. -/
theorem order_one_forces_degree [Algebra (LaurentSeries k) L] {e : ℕ} (he : 0 < e)
    (γ : L →+* LaurentSeries k) (hc : ∀ a, γ (algebraMap (LaurentSeries k) L a) = ramify k he a)
    (w : L) (hw : (γ w).order = 1) : Module.finrank (LaurentSeries k) L = e := by
  classical
  haveI : Module.Free (LaurentSeries k) L := Module.Free.of_divisionRing _ _
  have hd := divisor_of_range_degree γ (ramify k he) hc
  rw [ramificationDegree] at hd
  haveI : FiniteDimensional (LaurentSeries k) L :=
    Module.finite_of_finrank_pos (show 0 < Module.finrank (LaurentSeries k) L from Nat.pos_of_dvd_of_pos hd he)
  have hn : γ w ≠ 0 := fun h => by simp [h] at hw
  have hind : LinearIndependent (LaurentSeries k) (fun i : Fin e => w ^ i.val) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h j
    by_contra hj
    let v (i : Fin e) := ramify k he (c i) * γ w ^ i.val
    have hs : ∑ i, v i = 0 := by
      simpa only [v, map_sum, Algebra.smul_def, map_mul, hc, map_pow, map_zero] using congrArg γ h
    have hv (i : Fin e) (hi : v i ≠ 0) : ∃ a : ℤ, (v i).order = i.val + e*a := by
      have hi' := (mul_ne_zero_iff.mp hi).1
      have hmem : ∃ a : ℤ, (e : ℤ) * a = (ramify k he (c i)).order := by
        exact Classical.byContradiction fun hh => coeff_order_ne_zero hi' (embDomain_notin_range hh)
      obtain ⟨a,ha⟩ := hmem
      refine ⟨a,?_⟩
      unfold v
      rw [order_mul hi' (pow_ne_zero _ hn), order_pow, hw, nsmul_eq_mul, mul_one, ← ha, add_comm]
    apply OrbifoldMordell.distinct_orders_prevent_zero v ⟨j, mul_ne_zero ((map_ne_zero _).mpr hj)
      (pow_ne_zero _ hn)⟩ _ hs
    intro i l hi hl heq
    obtain ⟨a,ha⟩ := hv _ hi
    obtain ⟨b,hb⟩ := hv _ hl
    exact OrbifoldMordell.residue_injective (Nat.coprime_one_left e) (a := a) (b := b) (by
      push_cast; simp only [one_mul]; exact ha.symm.trans (heq.trans hb))
  exact le_antisymm (Nat.le_of_dvd he hd) (by simpa using hind.fintype_card_le_finrank)

end

section
variable {k : Type u} [Field k] {M V : Scheme.{u}}

/-- If an element of a model stalk has value of order one along a
ramified point, the point cannot descend to a smaller residue field. -/
theorem exact_degree_of_order_one (ρ : V ⟶ Spec (.of (LaurentSeries k))) [IsSeparated ρ]
    (j : V ⟶ M) (x : M) {e : ℕ} (he : 0 < e) (P : Spec (.of (LaurentSeries k)) ⟶ V)
    (hP : P ≫ ρ = Spec.map (CommRingCat.ofHom (ramify k he)))
    (f : M.presheaf.stalk x ⟶ CommRingCat.of (LaurentSeries k))
    (hf : Spec.map f ≫ M.fromSpecStalk x = P ≫ j)
    (w : M.presheaf.stalk x) (hw : (f.hom w).order = 1) : e ∈ closedDegrees ρ := by
  let K := LaurentSeries k
  let y := P.base (IsLocalRing.closedPoint K)
  let β := Spec.preimage (V.fromSpecResidueField y ≫ ρ)
  let γ := (Scheme.SpecToEquivOfField K V P).2
  have H : Spec.map γ ≫ V.fromSpecResidueField y = P :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K V P
  have hβγ : β ≫ γ = CommRingCat.ofHom (ramify k he) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc, H, hP]
  let g := V.fromSpecResidueField y ≫ j
  have hg : g.base (IsLocalRing.closedPoint (V.residueField y)) ⤳ x := by
    have H' : Spec.map γ ≫ g = Spec.map f ≫ M.fromSpecStalk x := by
      unfold g
      rw [← Category.assoc, H, hf]
    have hy : (Spec.map γ).base (IsLocalRing.closedPoint K) =
        IsLocalRing.closedPoint (V.residueField y) :=
      Subsingleton.elim (α := PrimeSpectrum (V.residueField y)) _ _
    rw [← hy]
    change (Spec.map γ ≫ g).base (IsLocalRing.closedPoint K) ∈ {z : M | z ⤳ x}
    rw [H', ← Scheme.range_fromSpecStalk]
    exact ⟨(Spec.map f).base (IsLocalRing.closedPoint K), rfl⟩
  obtain ⟨a,ha⟩ := OrbifoldMordell.to_stalk_of_specializes g hg
  have hae : a ≫ γ = f := by
    apply Spec.map_injective
    apply (cancel_mono (M.fromSpecStalk x)).mp
    rw [Spec.map_comp, Category.assoc, ha, hf]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) H)
  letI : Algebra K (V.residueField y) := β.hom.toAlgebra
  have hd : residueDegree ρ y = e := by
    refine order_one_forces_degree (L := V.residueField y) he γ.hom ?_ (a.hom w) ?_
    · exact fun z => congrArg (fun l : CommRingCat.of K ⟶ CommRingCat.of K => l.hom z) hβγ
    · have h := congrArg (fun z : M.presheaf.stalk x ⟶ CommRingCat.of K => z.hom w) hae
      exact (congrArg HahnSeries.order h).trans hw
  haveI : Module.Free K (V.residueField y) := Module.Free.of_divisionRing _ _
  haveI : FiniteDimensional K (V.residueField y) := Module.finite_of_finrank_pos
    (show 0 < residueDegree ρ y from hd.symm ▸ he)
  haveI : IsProper (V.fromSpecResidueField y ≫ ρ) := by
    rw [← Spec.map_preimage (V.fromSpecResidueField y ≫ ρ)]
    exact finiteSpecProper (K := K) (L := V.residueField y)
  haveI := IsProper.of_comp_of_isSeparated (V.fromSpecResidueField y) ρ
  have heq : Set.range (V.fromSpecResidueField y).base = {y} := by
    ext z
    constructor
    · rintro ⟨v,rfl⟩
      exact Scheme.fromSpecResidueField_apply y v
    · intro hz
      rw [Set.mem_singleton_iff] at hz
      subst z
      exact ⟨IsLocalRing.closedPoint (V.residueField y), Scheme.fromSpecResidueField_apply y _⟩
  exact ⟨y,heq ▸ (V.fromSpecResidueField y).isClosedMap.isClosed_range,hd⟩

end

section
variable {k : Type u} [Field k] {M : Scheme.{u}} (π : M ⟶ Spec (.of (PowerSeries k)))

/-- A disk over t = uᵉ, with a germ meeting its closed point to order one.
The condition is entirely on the local ring of the model. -/
def TransverseDisk {e : ℕ} (he : 0 < e) : Prop :=
  ∃ (x : M) (a : M.presheaf.stalk x ⟶ CommRingCat.of (PowerSeries k)),
    (Spec.map a ≫ M.fromSpecStalk x) ≫ π = Spec.map (CommRingCat.ofHom (ramifyDisk k he)) ∧
      ∃ w : M.presheaf.stalk x, (HahnSeries.ofPowerSeries ℤ k (a.hom w)).order = 1

/-- A transverse disk yields a closed point of exactly the prescribed
degree, including when e is composite. -/
theorem closedDegree_of_transverseDisk [IsSeparated π] {e : ℕ} (he : 0 < e)
    (h : TransverseDisk π he) :
    let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
    e ∈ closedDegrees (pullback.snd π η) := by
  intro η
  obtain ⟨x,a,ha,w,hw⟩ := h
  let i := CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k)
  let r := Spec.map (CommRingCat.ofHom (ramify k he))
  haveI : IsSeparated (pullback.snd π η) :=
    MorphismProperty.pullback_snd (P := @IsSeparated) π η inferInstance
  have H : (Spec.map (a ≫ i) ≫ M.fromSpecStalk x) ≫ π = r ≫ η := by
    rw [Spec.map_comp, Category.assoc (Spec.map i), Category.assoc (Spec.map i), ha]
    unfold r η i
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun z => ramifyDisk_fraction he z))
  let P := pullback.lift _ _ H
  exact exact_degree_of_order_one (pullback.snd π η) (pullback.fst π η) x he P
    (pullback.lift_snd _ _ H) (a ≫ i) (pullback.lift_fst _ _ H).symm w hw

/-- The existence of transverse disks on a model. -/
def HasTransverseDisks : Prop :=
  let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
  ∀ m ∈ componentDegrees Y, ∃ hm : 0 < m, TransverseDisk π hm

theorem componentRealization_of_transverseDisks [IsSeparated π] (h : HasTransverseDisks π) :
    ComponentRealization π := by
  intro m hm
  obtain ⟨hp,hd⟩ := h m hm
  exact closedDegree_of_transverseDisk π hp hd

end
end OrbifoldMordell
