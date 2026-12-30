import OrbifoldMordell.ClosedComparison
import OrbifoldMordell.FibreLengths
import Mathlib.AlgebraicGeometry.ValuativeCriterion

namespace OrbifoldMordell

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u

section RamifiedDisk
open HahnSeries
variable {k : Type*} [Field k] {e : ℕ}

private noncomputable def ramifiedPart (he : 0 < e) (x : PowerSeries k) : PowerSeries k :=
  PowerSeries.mk fun n => (ramify k he (ofPowerSeries ℤ k x)).coeff n

private theorem ramifiedPart_spec (he : 0 < e) (x : PowerSeries k) :
    ofPowerSeries ℤ k (ramifiedPart he x) = ramify k he (ofPowerSeries ℤ k x) := by
  ext i
  by_cases h : 0 ≤ i
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [ofPowerSeries_apply_coeff, ramifiedPart, PowerSeries.coeff_mk]
  have neg (y : PowerSeries k) (j : ℤ) (hj : ¬ 0 ≤ j) :
      (ofPowerSeries ℤ k y).coeff j = 0 := by
    rw [ofPowerSeries_apply]
    apply embDomain_notin_range
    rintro ⟨n, rfl⟩
    exact hj (Int.natCast_nonneg n)
  rw [neg _ _ h]
  symm
  by_cases h' : ∃ a : ℤ, (e : ℤ)*a = i
  · obtain ⟨a,rfl⟩ := h'
    exact (embDomain_coeff (a := a)).trans (neg x a fun ha =>
      h (mul_nonneg (Int.natCast_nonneg _) ha))
  · exact embDomain_notin_range h'

/-- The extension t ↦ uᵉ of power series rings, compatible with the
substitution already used on fraction fields. -/
noncomputable def ramifyDisk (k : Type*) [Field k] {e : ℕ} (he : 0 < e) :
    PowerSeries k →+* PowerSeries k where
  toFun := ramifiedPart he
  map_zero' := by apply ofPowerSeries_injective (Γ := ℤ); simp [ramifiedPart_spec]
  map_one' := by apply ofPowerSeries_injective (Γ := ℤ); simp [ramifiedPart_spec]
  map_add' x y := by apply ofPowerSeries_injective (Γ := ℤ); simp [ramifiedPart_spec]
  map_mul' x y := by apply ofPowerSeries_injective (Γ := ℤ); simp [ramifiedPart_spec]

theorem ramifyDisk_fraction (he : 0 < e) (x : PowerSeries k) :
    ofPowerSeries ℤ k (ramifyDisk k he x) = ramify k he (ofPowerSeries ℤ k x) :=
  ramifiedPart_spec he x

@[simp] theorem ramifyDisk_X (he : 0 < e) :
    ramifyDisk k he PowerSeries.X = PowerSeries.X ^ e := by
  apply ofPowerSeries_injective (Γ := ℤ)
  rw [ramifyDisk_fraction, map_pow, ofPowerSeries_X, ramify_single, single_pow]
  simp

end RamifiedDisk

section Model
variable {k : Type u} [Field k] {M : Scheme.{u}}
    (π : M ⟶ Spec (.of (PowerSeries k)))

/-- A map from the complete disk into the model, with the specified
ramification at its centre. -/
def DiskPoint {e : ℕ} (he : 0 < e) : Prop :=
  ∃ α : Spec (.of (PowerSeries k)) ⟶ M, α ≫ π = Spec.map (CommRingCat.ofHom (ramifyDisk k he))

/-- The extension from the generic point to the whole disk follows from
properness, even when the special fibre is singular or nonreduced. -/
theorem localDegree_iff_diskPoint [IsProper π] {e : ℕ} (he : 0 < e) :
    let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
    e ∈ localDegrees (pullback.snd π η) ↔ DiskPoint π he := by
  let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
  let r := Spec.map (CommRingCat.ofHom (ramify k he))
  let b := Spec.map (CommRingCat.ofHom (ramifyDisk k he))
  have eq : r ≫ η = η ≫ b := by
    unfold r η b
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => (ramifyDisk_fraction he x).symm))
  constructor
  · rintro ⟨_,P,hP⟩
    have H : (P ≫ pullback.fst π η) ≫ π = η ≫ b := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hP]
      exact eq
    let sq : ValuativeCommSq π :=
      { R := PowerSeries k
        K := LaurentSeries k
        i₁ := P ≫ pullback.fst π η
        i₂ := b
        commSq := ⟨H⟩ }
    have hπ : IsProper π := inferInstance
    rw [IsProper.eq_valuativeCriterion] at hπ
    have hv : ValuativeCriterion π := hπ.1.1.1
    obtain ⟨l⟩ := (CommSq.HasLift.iff _).mp (hv.existence sq)
    exact ⟨l.l,l.fac_right⟩
  · rintro ⟨α,hα⟩
    have H : (η ≫ α) ≫ π = r ≫ η := by rw [Category.assoc,hα]; exact eq.symm
    exact ⟨he,pullback.lift (η ≫ α) r H,pullback.lift_snd _ _ _⟩

end Model

/-- The germ of the pullback of t at a point of the total space. -/
noncomputable def fibreParameter {k : Type u} [Field k] {M : Scheme.{u}}
    (π : M ⟶ Spec (.of (PowerSeries k))) (x : M) : M.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (.of (PowerSeries k))).inv ≫ π.appTop ≫
    M.presheaf.germ ⊤ x trivial).hom PowerSeries.X

/-- An arc over the ramified disk sends the actual germ of the fibre
equation at its centre to uᵉ. -/
theorem fibreParameter_on_disk {k : Type u} [Field k] {M : Scheme.{u}}
    (π : M ⟶ Spec (.of (PowerSeries k))) {e : ℕ} (he : 0 < e)
    (α : Spec (.of (PowerSeries k)) ⟶ M)
    (hα : α ≫ π = Spec.map (CommRingCat.ofHom (ramifyDisk k he))) :
    (Scheme.stalkClosedPointTo α).hom
      (fibreParameter π (α.base (IsLocalRing.closedPoint (PowerSeries k)))) =
        (PowerSeries.X : PowerSeries k) ^ e := by
  let R := CommRingCat.of (PowerSeries k)
  have hg : M.presheaf.germ ⊤ _ trivial ≫ Scheme.stalkClosedPointTo α =
      α.appTop ≫ (Scheme.ΓSpecIso R).hom := by
    simpa using Scheme.germ_stalkClosedPointTo α ⊤ trivial
  have H : (Scheme.ΓSpecIso R).inv ≫ π.appTop ≫ M.presheaf.germ ⊤ _ trivial ≫
        Scheme.stalkClosedPointTo α = CommRingCat.ofHom (ramifyDisk k he) := by
    rw [hg, ← Category.assoc π.appTop]
    change (Scheme.ΓSpecIso R).inv ≫ (α ≫ π).appTop ≫ _ = _
    rw [hα, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  have hh := congrArg (fun f : R ⟶ R => f.hom PowerSeries.X) H
  exact hh.trans (ramifyDisk_X he)

/-- Local equation needed for the intersection step of Lemma 2.1.
At each stalk, t is a product of units and powers with exponents drawn
from the actual generic lengths of the special fibre. -/
def FibreFactorization {k : Type u} [Field k] {M : Scheme.{u}}
    (π : M ⟶ Spec (.of (PowerSeries k))) : Prop :=
  let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
  ∀ x : M, fibreParameter π x ∈ Submonoid.closure
    {z : M.presheaf.stalk x | IsUnit z ∨ ∃ m ∈ componentDegrees Y, ∃ f, z = f ^ m}

private theorem contact_sum {R k : Type*} [CommRing R] [Field k] (a : R →+* PowerSeries k)
    (A : Finset ℕ) {D : Set ℕ} (hD : ∀ m ∈ D, m ∈ A) {z : R}
    (h : z ∈ Submonoid.closure {z : R | IsUnit z ∨ ∃ m ∈ D, ∃ f, z = f ^ m})
    (hz : a z ≠ 0) : DegreeSum A (a z).order.toNat := by
  induction h using Submonoid.closure_induction with
  | one => exact ⟨[], by simp, by simp⟩
  | mem z ht =>
    rcases ht with hu | ⟨m,hm,f,rfl⟩
    · obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp (hu.map a)
      have hzero : (a z).order = 0 := by
        have hle : (a z).order ≤ (a z * v).order := by
          rw [PowerSeries.order_mul]
          exact le_self_add
        rw [hv,PowerSeries.order_one] at hle
        exact nonpos_iff_eq_zero.mp hle
      exact ⟨[], by simp, by simp [hzero]⟩
    · refine ⟨List.replicate (a f).order.toNat m, fun i hi => ?_, ?_⟩
      · exact (List.mem_replicate.mp hi).2.symm ▸ hD m hm
      · rw [List.sum_replicate, map_pow, PowerSeries.order_pow, nsmul_eq_mul, nsmul_eq_mul,
          ENat.toNat_mul, ENat.toNat_coe, Nat.mul_comm, Nat.cast_id]
  | mul x y _ _ ihx ihy =>
    rw [map_mul] at hz ⊢
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hz
    obtain ⟨l,hl,hsl⟩ := ihx hx
    obtain ⟨r,hr,hsr⟩ := ihy hy
    refine ⟨l ++ r, fun i hi => (List.mem_append.mp hi).elim (hl i) (hr i), ?_⟩
    rw [List.sum_append, hsl, hsr, PowerSeries.order_mul,
      ENat.toNat_add (PowerSeries.order_eq_top.not.mpr hx) (PowerSeries.order_eq_top.not.mpr hy)]

/-- With the local equation at the centre, order of contact gives an
actual nonnegative integral combination of the component lengths. -/
theorem degreeSum_of_fibreFactorization {k : Type u} [Field k] {M : Scheme.{u}}
    (π : M ⟶ Spec (.of (PowerSeries k))) [IsProper π] (hf : FibreFactorization π)
    (A : Finset ℕ) (hA : ∀ m ∈ componentDegrees
      (pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))), m ∈ A) :
    let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
    ∀ e ∈ localDegrees (pullback.snd π η), DegreeSum A e := by
  intro η e he
  obtain ⟨α,hα⟩ := (localDegree_iff_diskPoint π he.choose).mp he
  have H := fibreParameter_on_disk π he.choose α hα
  have hn := contact_sum (Scheme.stalkClosedPointTo α).hom A hA (hf _)
    (H.symm ▸ pow_ne_zero e PowerSeries.X_ne_zero)
  rw [H, PowerSeries.order_X_pow, ENat.toNat_coe] at hn
  exact hn

/-- The component-realization input from Kesteloot–Nicaise, in the
closed-degree form used by the paper. -/
def ComponentRealization {k : Type u} [Field k] {M : Scheme.{u}}
    (π : M ⟶ Spec (.of (PowerSeries k))) : Prop :=
  let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
  let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
  componentDegrees Y ⊆ closedDegrees (pullback.snd π η)

/-- Conditional variant via factorization and component realization.
The proof in LocalIndex instead uses the disk intersection formula. -/
theorem localIndex_of_factorization_and_realization {k : Type u} [Field k] [CharZero k]
    [IsAlgClosed k] {M : Scheme.{u}} [Nonempty M] (π : M ⟶ Spec (.of (PowerSeries k)))
    [IsProper π] (hf : FibreFactorization π) (hr : ComponentRealization π) :
    let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
    let ρ := pullback.snd π η
    let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
    (∃ n, IsLeast (componentDegrees Y) n ∧ IsLeast (localDegrees ρ) n) ∧
      (∀ a, (∀ n ∈ componentDegrees Y, a ∣ n) ↔ ∀ n ∈ closedDegrees ρ, a ∣ n) := by
  classical
  intro η ρ Y
  haveI : IsProper ρ := MorphismProperty.pullback_snd (P := @IsProper) π η inferInstance
  obtain ⟨hfin,n,_,hn⟩ := specialFibre_minimum π
  let A := hfin.toFinset
  have hA : A.Nonempty := ⟨n,hfin.mem_toFinset.mpr hn.1⟩
  have heq : ∀ i, i ∈ A ↔ i ∈ componentDegrees Y := fun _ => hfin.mem_toFinset
  have hd := degreeSum_of_fibreFactorization π hf A fun i hi => (heq i).mpr hi
  have hreal : ∀ i ∈ A, i ∈ localDegrees ρ := fun i hi =>
    closedDegrees_subset_localDegrees ρ (hr ((heq i).mp hi))
  obtain ⟨hl,hdvd⟩ := degree_min_and_divisors A hA (localDegrees ρ) hreal
    (fun e he => ⟨he.choose,hd e he⟩)
  refine ⟨⟨A.min' hA, ⟨(heq _).mp (A.min'_mem hA), fun i hi => A.min'_le i ((heq i).mpr hi)⟩,hl⟩,
    fun a => ?_⟩
  rw [closed_divisors_iff_local ρ, ← hdvd, Finset.dvd_gcd_iff]
  simp only [heq, id_eq]

/-- At a prime-product place the larger prime occurs as a component
length too. Knowing the minimum and gcd alone would not give this. -/
theorem prime_components_of_local_geometry {k : Type u} [Field k] [CharZero k]
    [IsAlgClosed k] {M : Scheme.{u}} [Nonempty M] (π : M ⟶ Spec (.of (PowerSeries k)))
    [IsProper π] (hf : FibreFactorization π) (hr : ComponentRealization π)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
    let ρ := pullback.snd π η
    let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
    localDegrees ρ = {e : ℕ | 0 < e ∧ (p ∣ e ∨ q ∣ e)} →
      IsLeast (componentDegrees Y) p ∧ q ∈ componentDegrees Y ∧
        ∀ a, (∀ n ∈ componentDegrees Y, a ∣ n) → a ∣ 1 := by
  classical
  intro η ρ Y H
  haveI : IsProper ρ := MorphismProperty.pullback_snd (P := @IsProper) π η inferInstance
  obtain ⟨⟨m,hm,hl⟩,hd⟩ := localIndex_of_factorization_and_realization π hf hr
  have hs : IsLeast (localDegrees ρ) p := H.symm ▸ least_prime_degree hp.pos hpq.le
  have hq' : q ∈ localDegrees ρ := H.symm ▸ (show q ∈ {e : ℕ | 0 < e ∧ (p ∣ e ∨ q ∣ e)}
    from ⟨hq.pos,.inr dvd_rfl⟩)
  obtain ⟨hfin,_⟩ := specialFibre_minimum π
  let A := hfin.toFinset
  have hsum : DegreeSum A q := degreeSum_of_fibreFactorization π hf A
    (fun _ hi => hfin.mem_toFinset.mpr hi) q hq'
  have ha (i : ℕ) (hi : i ∈ A) : 0 < i ∧ (p ∣ i ∨ q ∣ i) := by
    have H' := closedDegrees_subset_localDegrees ρ (hr (hfin.mem_toFinset.mp hi))
    rwa [H] at H'
  have hcop := (Nat.coprime_primes hp hq).mpr hpq.ne
  refine ⟨(hl.unique hs) ▸ hm, hfin.mem_toFinset.mp
    (component_of_degree_sum (hp.coprime_iff_not_dvd.mp hcop) ha hsum), fun a h => ?_⟩
  exact index_one_of_coprime_localDegrees ρ hs.1 hq' hcop a ((hd a).mp h)

/-- These two inputs suffice for the exact paper statement, restricted
to precisely the models in Lemma 2.1. -/
theorem localIndex_reduction (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (geometry : ∀ (M : Scheme.{u}) (π : M ⟶ Spec (.of (PowerSeries k))),
      let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
      let ρ := pullback.snd π η
      AlgebraicGeometry.IsIntegral M → RegularScheme M → IsProper π → Flat π →
        GeometricallyIntegral ρ → IsSmooth ρ → FibreFactorization π ∧ ComponentRealization π) :
    LocalIndexStatement k := by
  intro M π η V ρ Y hi hreg hp hflat hg hs
  obtain ⟨hf,hr⟩ := geometry M π hi hreg hp hflat hg hs
  exact localIndex_of_factorization_and_realization π hf hr

end OrbifoldMordell
