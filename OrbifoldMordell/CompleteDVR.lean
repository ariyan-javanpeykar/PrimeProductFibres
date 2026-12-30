import OrbifoldMordell.UnitRoots
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

namespace OrbifoldMordell
open IsLocalRing
section Complete
variable {R S : Type*} [CommRing R] [CommRing S]

private theorem principal_mod {t x y : R} {n : ℕ} :
    x ≡ y [SMOD ((Ideal.span {t}) ^ n • (⊤ : Submodule R R))] ↔ t ^ n ∣ x - y := by
  simp only [SModEq.sub_mem, Algebra.id.smul_eq_mul, Ideal.mul_top,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]

/-- A finite free algebra over a ring complete at a principal ideal is
complete for the extended ideal. Use the coordinates in a finite basis. -/
theorem finiteFree_complete [Algebra R S] [StrongRankCondition R]
    [Module.Free R S] [Module.Finite R S] (t : R)
    [IsAdicComplete (Ideal.span {t}) R] :
    IsAdicComplete (Ideal.span {algebraMap R S t}) S := by
  classical
  let b := (Module.finBasis R S).equivFun
  have div (n : ℕ) (x : S) : (algebraMap R S t) ^ n ∣ x ↔ ∀ i, t ^ n ∣ b x i := by
    rw [← map_pow]
    constructor
    · rintro ⟨y, rfl⟩ i
      exact ⟨b y i, by rw [← Algebra.smul_def, map_smul]; rfl⟩
    · intro h
      choose y hy using h
      refine ⟨b.symm y, b.injective ?_⟩
      rw [← Algebra.smul_def, map_smul, b.apply_symm_apply]
      exact funext hy
  have mod (n : ℕ) (x y : S) :
      x ≡ y [SMOD ((Ideal.span {algebraMap R S t}) ^ n • (⊤ : Submodule S S))] ↔
      ∀ i, b x i ≡ b y i [SMOD ((Ideal.span {t}) ^ n • (⊤ : Submodule R R))] := by
    simp only [principal_mod, div, map_sub, Pi.sub_apply]
  refine { haus' := ?_, prec' := ?_ }
  · intro x h
    apply b.injective
    funext i
    exact (IsHausdorff.eq_iff_smodEq (I := Ideal.span {t})).mpr fun n => (mod n x 0).mp (h n) i
  · intro f h
    choose z hz using fun i => IsPrecomplete.prec' (I := Ideal.span {t}) (fun n => b (f n) i)
      (fun {m n} hmn => (mod m _ _).mp (h hmn) i)
    refine ⟨b.symm z, fun n => (mod n _ _).mpr ?_⟩
    rw [b.apply_symm_apply]
    exact fun i => hz i n

/-- Completeness at a positive power is equivalent to completeness at
the original ideal. The two filtrations are cofinal. -/
theorem complete_of_power (I : Ideal R) {e : ℕ} (he : 0 < e)
    [IsAdicComplete (I ^ e) R] : IsAdicComplete I R := by
  have mono {n m : ℕ} {a b : R} (h : n ≤ m)
      (hab : a ≡ b [SMOD (I ^ m • (⊤ : Submodule R R))]) :
      a ≡ b [SMOD (I ^ n • (⊤ : Submodule R R))] := by
    simp only [SModEq.sub_mem, Algebra.id.smul_eq_mul, Ideal.mul_top] at *
    exact Ideal.pow_le_pow_right h hab
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    apply IsHausdorff.haus' (I := I ^ e)
    intro n
    rw [← pow_mul]
    exact hx _
  · intro f h
    obtain ⟨z, hz⟩ := IsPrecomplete.prec' (I := I ^ e) (fun n => f (e*n))
      (fun {m n} hmn => by rw [← pow_mul]; exact h (Nat.mul_le_mul_left e hmn))
    refine ⟨z, fun n => ?_⟩
    have hn : n ≤ e*n := Nat.le_mul_of_pos_left n he
    exact (h hn).trans (mono hn (by rw [pow_mul]; exact hz n))

open Polynomial in
private theorem quotient_idempotent [IsDomain R] (I : Ideal R) [HenselianRing R I]
    (x : R ⧸ I) (hx : x*x = x) : x = 0 ∨ x = 1 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  let f : Polynomial R := X ^ 2 - X
  have hm : f.Monic := monic_X_pow_sub (by rw [degree_X]; norm_num)
  have he : f.eval a ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp [f, sq, hx]
  have hd : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a)) := by
    simp only [f, derivative_sub, derivative_X_pow, derivative_X, eval_sub, eval_mul,
      eval_natCast, eval_pow, eval_X, eval_one, map_sub, map_mul, map_natCast, map_pow, map_one]
    norm_num
    apply isUnit_iff_exists_inv.mpr
    refine ⟨2 * Ideal.Quotient.mk I a - 1, ?_⟩
    linear_combination 4 * hx
  obtain ⟨b,hb,hba⟩ := HenselianRing.is_henselian f hm a he hd
  rw [← (Ideal.Quotient.eq).mpr hba]
  have hi : IsIdempotentElem b := by
    simpa [f, IsIdempotentElem, IsRoot, sq, sub_eq_zero] using hb
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hi with rfl | rfl <;> simp

private theorem artinian_alternative [IsArtinianRing R]
    (hid : ∀ x : R, x*x = x → x = 0 ∨ x = 1) (x : R) :
    IsUnit x ∨ IsUnit (1 - x) := by
  obtain ⟨n, hn⟩ := IsArtinian.range_smul_pow_stabilizes R x
  have h : x ^ (n+1) ∈ LinearMap.range (x ^ (2*(n+1)) • (LinearMap.id : R →ₗ[R] R)) := by
    rw [← hn _ (by omega)]
    exact ⟨x, by simp [pow_succ]⟩
  obtain ⟨y,hy⟩ := h
  change x ^ (2*(n+1)) * y = x ^ (n+1) at hy
  rw [mul_comm 2, pow_mul, sq, mul_assoc] at hy
  rcases hid (x ^ (n+1) * y) (by rw [← mul_assoc, mul_right_comm _ y, mul_assoc (x ^ _) (x ^ _) y, hy]) with hz | hu
  · have hh : IsNilpotent x := ⟨n+1, by simpa [hz] using hy.symm⟩
    exact .inr hh.isUnit_one_sub
  · rw [pow_succ', mul_assoc] at hu
    exact .inl (isUnit_iff_exists_inv.mpr ⟨_, hu⟩)

/-- An integral domain complete at an ideal with Artinian quotient is
local. A nontrivial idempotent in the quotient would lift by Hensel. -/
theorem local_of_artinian_reduction [IsDomain R] (I : Ideal R)
    [IsAdicComplete I R] [IsArtinianRing (R ⧸ I)] : IsLocalRing R := by
  haveI := isLocalHom_of_le_jacobson_bot I (IsAdicComplete.le_jacobson_bot I)
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  rcases artinian_alternative (quotient_idempotent I) (Ideal.Quotient.mk I x) with h | h
  · exact .inl (isUnit_of_map_unit _ _ h)
  · exact .inr (isUnit_of_map_unit (Ideal.Quotient.mk I) _ (by simpa using h))

/-- The reduction of a finite algebra over a local ring is Artinian. -/
theorem finite_artinian_reduction [IsLocalRing R] [Algebra R S] [Module.Finite R S] :
    IsArtinianRing (S ⧸ (maximalIdeal R).map (algebraMap R S)) := by
  let I := (maximalIdeal R).map (algebraMap R S)
  letI : Algebra (ResidueField R) (S ⧸ I) := inferInstanceAs (Algebra (R ⧸ _) _)
  letI : IsScalarTower R (ResidueField R) (S ⧸ I) := inferInstanceAs (IsScalarTower R (R ⧸ _) _)
  haveI := Module.Finite.of_restrictScalars_finite R (ResidueField R) (S ⧸ I)
  exact isArtinian_of_tower (ResidueField R) inferInstance

end Complete

section Uniformizer
variable {k S : Type*} [Field k] [CommRing S]

/-- Every residual class is the image of a constant. This uses finiteness
of the residue extension and algebraic closedness of the coefficient field. -/
theorem constant_residue_surjective [IsAlgClosed k] [IsLocalRing S]
    [Algebra (PowerSeries k) S] [IsLocalHom (algebraMap (PowerSeries k) S)]
    [Module.Finite (PowerSeries k) S] :
    Function.Surjective ((residue S).comp
      ((algebraMap (PowerSeries k) S).comp (PowerSeries.C k))) := by
  let R := PowerSeries k
  let c := (residue R).comp (PowerSeries.C k)
  have hc : Function.Surjective c := by
    intro x
    obtain ⟨a,rfl⟩ := residue_surjective x
    refine ⟨PowerSeries.constantCoeff k a, ?_⟩
    change residue R _ = _
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, PowerSeries.X_irreducible.maximalIdeal_eq,
      Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    rw [map_sub, PowerSeries.constantCoeff_C, sub_self]
  let f := ResidueField.map (algebraMap R S)
  have hf : f.Finite := by
    unfold RingHom.Finite
    exact ResidueField.finite_of_module_finite
  have H := (IsAlgClosed.ringHom_bijective_of_isIntegral (f.comp c)
    (hf.comp (RingHom.Finite.of_surjective _ hc)).to_isIntegral).surjective
  simpa only [f, c, RingHom.comp_apply, Function.Surjective, ResidueField.map_residue] using H

open Polynomial in
private theorem dvr_unit_root [CharZero k] [IsAlgClosed k] [IsLocalRing S]
    [IsAdicComplete (maximalIdeal S) S] (c : k →+* S)
    (hs : Function.Surjective ((residue S).comp c)) {d : ℕ} (hd : 0 < d)
    (x : S) (hx : IsUnit x) : ∃ w : S, w ^ d = x := by
  obtain ⟨b,hb⟩ := hs (residue S x)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq b hd
  have hv : residue S (c a) ^ d = residue S x := by
    rw [← map_pow, ← map_pow, ha]
    exact hb
  have ha0 : a ≠ 0 := by
    intro h
    exact (residue_ne_zero_iff_isUnit x).mpr hx (by simpa [h, hd.ne'] using hv.symm)
  let f : Polynomial S := X ^ d - C x
  have he : f.eval (c a) ∈ maximalIdeal S := by
    rw [← residue_eq_zero_iff]
    simp [f, hv]
  have hder : IsUnit (f.derivative.eval (c a)) := by
    have hu := ((isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hd.ne' : (d : k) ≠ 0)).map c).mul
      (((isUnit_iff_ne_zero.mpr ha0).map c).pow (d-1))
    simpa [f, derivative_X_pow] using hu
  obtain ⟨w, hw, _⟩ := HenselianRing.is_henselian (I := maximalIdeal S) f
    (monic_X_pow_sub_C _ hd.ne') (c a) he (hder.map _)
  exact ⟨w, sub_eq_zero.mp (by simpa [IsRoot, f] using hw)⟩

/-- For a finite free Dedekind domain over k[[t]], the maximal ideal is
principal with a generator u for which uᵉ = t, with no residual unit. -/
theorem finite_extension_uniformizer (k S : Type*) [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing S] [IsDomain S] [IsDedekindDomain S] [Algebra (PowerSeries k) S]
    [Module.Free (PowerSeries k) S] [Module.Finite (PowerSeries k) S]
    (hinj : Function.Injective (algebraMap (PowerSeries k) S)) :
    ∃ (e : ℕ) (u : S), 0 < e ∧ u ^ e = algebraMap (PowerSeries k) S PowerSeries.X ∧
      ∀ x : S, ∃ (a : PowerSeries k) (y : S), x = algebraMap (PowerSeries k) S a + u * y := by
  let R := PowerSeries k
  let f := algebraMap R S
  let t : R := PowerSeries.X
  let I := (maximalIdeal R).map f
  have heq : I = Ideal.span {f t} := by
    unfold I
    rw [PowerSeries.X_irreducible.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  letI : IsAdicComplete (Ideal.span {t}) R := powerSeriesAdicComplete
  haveI : IsAdicComplete I S := heq.symm ▸ finiteFree_complete (S := S) t
  haveI : IsArtinianRing (S ⧸ I) := finite_artinian_reduction
  haveI : IsLocalRing S := local_of_artinian_reduction I
  have hle : I ≤ maximalIdeal S :=
    (IsAdicComplete.le_jacobson_bot I).trans_eq (jacobson_eq_maximalIdeal _ bot_ne_top)
  haveI : IsLocalHom (algebraMap R S) := ((local_hom_TFAE f).out 2 0 rfl rfl).mp hle
  have ht : f t ≠ 0 := (map_ne_zero_iff f hinj).mpr PowerSeries.X_ne_zero
  have hm : f t ∈ maximalIdeal S := hle (by rw [heq]; exact Ideal.subset_span (by simp))
  have hnf : ¬ IsField S := by
    intro h
    rw [isField_iff_maximalIdeal_eq.mp h] at hm
    exact ht hm
  haveI : IsDiscreteValuationRing S := ((IsDiscreteValuationRing.TFAE S hnf).out 2 0 rfl rfl).mp
    (inferInstance : IsDedekindDomain S)
  obtain ⟨w, hw⟩ := IsDiscreteValuationRing.exists_irreducible S
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.associated_pow_irreducible ht hw
  have hepos : 0 < e := by
    by_contra! h
    exact ((mem_maximalIdeal _).mp hm) (he.isUnit_iff.mpr (by rw [Nat.eq_zero_of_le_zero h, pow_zero]; exact isUnit_one))
  have hpow : I = maximalIdeal S ^ e := by
    rw [heq, hw.maximalIdeal_eq, Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_span_singleton.mpr he
  haveI : IsAdicComplete (maximalIdeal S ^ e) S := hpow ▸ ‹IsAdicComplete I S›
  haveI := complete_of_power (maximalIdeal S) hepos
  have hs := constant_residue_surjective (k := k) (S := S)
  obtain ⟨v,hv⟩ := he.symm
  obtain ⟨z,hz⟩ := dvr_unit_root (f.comp (PowerSeries.C k)) hs hepos (v : S) v.isUnit
  have hu : IsUnit z := isUnit_of_mul_isUnit_left (y := z ^ (e-1)) (by
    rw [← pow_succ', Nat.sub_add_cancel hepos, hz]; exact v.isUnit)
  refine ⟨e, w*z, hepos, by rw [mul_pow, hz]; exact hv, fun x => ?_⟩
  obtain ⟨a, ha⟩ := hs (residue S x)
  have h : x - f (PowerSeries.C k a) ∈ maximalIdeal S := by
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact ha.symm
  rw [((irreducible_mul_isUnit hu).mpr hw).maximalIdeal_eq, Ideal.mem_span_singleton] at h
  obtain ⟨y,hy⟩ := h
  exact ⟨PowerSeries.C k a, y, (sub_eq_iff_eq_add'.mp hy)⟩

end Uniformizer

/-- The uniformizer generates the integral closure as an algebra. First
expand a residue representative e times, then use Nakayama at (t). -/
theorem uniformizer_generates {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R]
    [Algebra R S] [Module.Finite R S] {t : R} (ht : t ∈ maximalIdeal R)
    {e : ℕ} {u : S} (hu : u ^ e = algebraMap R S t)
    (hexp : ∀ x : S, ∃ (a : R) (y : S), x = algebraMap R S a + u * y) :
    Algebra.adjoin R ({u} : Set S) = ⊤ := by
  let A := Algebra.adjoin R ({u} : Set S)
  have he (n : ℕ) (x : S) : ∃ a ∈ A, ∃ y : S, x = a + u ^ n * y := by
    induction n generalizing x with
    | zero => exact ⟨0, A.zero_mem, x, by simp⟩
    | succ n ih =>
      obtain ⟨b,y,hb⟩ := hexp x
      obtain ⟨a,ha,z,hz⟩ := ih y
      refine ⟨_, A.add_mem (A.algebraMap_mem b) (A.mul_mem
        (show u ∈ A from Algebra.subset_adjoin (Set.mem_singleton _)) ha), z, ?_⟩
      rw [hb, hz, pow_succ']; ring
  have H : (⊤ : Submodule R S) ≤ A.toSubmodule := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (maximalIdeal_le_jacobson (⊥ : Ideal R))
    intro x _
    obtain ⟨a,ha,y,hy⟩ := he e x
    rw [hy, hu, ← Algebra.smul_def]
    exact Submodule.mem_sup.mpr ⟨a, ha, t • y,
      Submodule.smul_mem_smul ht (Submodule.mem_top), rfl⟩
  exact top_unique fun _ _ => H Submodule.mem_top

end OrbifoldMordell
