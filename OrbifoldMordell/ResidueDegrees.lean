import OrbifoldMordell.LocalModel
import OrbifoldMordell.Ramification
import Mathlib.AlgebraicGeometry.Morphisms.Finite

namespace OrbifoldMordell
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u

theorem finiteSpecProper {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    IsProper (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  let a := CommRingCat.ofHom (algebraMap K L)
  haveI : IsFinite (Spec.map a) := by
    apply (HasAffineProperty.iff_of_isAffine (P := @IsFinite)).mpr
    refine ⟨inferInstance, ?_⟩
    have H := Scheme.ΓSpecIso_naturality a
    have eq := ((Scheme.ΓSpecIso (.of L)).eq_comp_inv).mpr H
    rw [eq]
    have ha : a.hom.Finite := by
      change (algebraMap K L).Finite
      have hAlg : (algebraMap K L).toAlgebra = ‹Algebra K L› :=
        Algebra.algebra_ext _ _ fun _ => rfl
      unfold RingHom.Finite
      rw [hAlg]
      infer_instance
    apply RingHom.Finite.comp
    · exact RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of L)).inv).2
    · apply ha.comp
      exact RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).hom).2
  infer_instance

private theorem finrank_over_fieldRange (K L : Type u) [Field K] [Field L] [Algebra K L] :
    Module.finrank K L = Module.finrank (algebraMap K L).fieldRange L := by
  let f := algebraMap K L
  let R := f.fieldRange
  letI : Algebra K R := f.rangeRestrictField.toAlgebra
  haveI : IsScalarTower K R L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let i := LinearEquiv.ofBijective (Algebra.linearMap K R) f.rangeRestrictField_bijective
  have h : Module.finrank K R = 1 := i.finrank_eq.symm.trans (Module.finrank_self K)
  simpa only [h, one_mul] using (Module.finrank_mul_finrank K R L).symm

/-- A point over a finite field extension gives a closed point of residue
degree dividing the extension degree. Both embeddings respect the structure
map of the given scheme. -/
theorem closedDegree_of_fieldPoint {K L : Type u} [Field K] [Field L] (a : K →+* L)
    {V : Scheme.{u}} (π : V ⟶ Spec (.of K)) [IsSeparated π]
    (hd : 0 < Module.finrank a.fieldRange L)
    (P : Spec (.of L) ⟶ V) (hP : P ≫ π = Spec.map (CommRingCat.ofHom a)) :
    ∃ n ∈ closedDegrees π, 0 < n ∧ n ∣ Module.finrank a.fieldRange L := by
  letI : Algebra K L := a.toAlgebra
  have deg : Module.finrank K L = Module.finrank a.fieldRange L := finrank_over_fieldRange K L
  haveI : FiniteDimensional K L := Module.finite_of_finrank_pos (deg.symm ▸ hd)
  haveI : IsProper (Spec.map (CommRingCat.ofHom a)) := finiteSpecProper (K := K) (L := L)
  haveI : IsProper (P ≫ π) := hP.symm ▸ inferInstance
  haveI := IsProper.of_comp_of_isSeparated P π
  let x := P.base (IsLocalRing.closedPoint L)
  have hx : IsClosed ({x} : Set V) := by
    have H : Set.range P.base = {x} := by
      ext y
      constructor
      · rintro ⟨v, rfl⟩
        exact congrArg P.base (Subsingleton.elim (α := PrimeSpectrum L) _ _)
      · rintro rfl
        exact ⟨_, rfl⟩
    exact H ▸ P.isClosedMap.isClosed_range
  let β := Spec.preimage (V.fromSpecResidueField x ≫ π)
  let γ := (Scheme.SpecToEquivOfField L V P).2
  have hβγ : β ≫ γ = CommRingCat.ofHom a := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc]
    exact (congrArg (fun t => t ≫ π)
      (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L V P)).trans hP
  letI : Algebra K (V.residueField x) := β.hom.toAlgebra
  letI : Algebra (V.residueField x) L := γ.hom.toAlgebra
  haveI : IsScalarTower K (V.residueField x) L :=
    IsScalarTower.of_algebraMap_eq fun z => (congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of L => f.hom z) hβγ).symm
  have hn : residueDegree π x ∣ Module.finrank K L :=
    ⟨_, Module.finrank_mul_finrank K (V.residueField x) L |>.symm⟩
  rw [deg] at hn
  exact ⟨_, ⟨x, hx, rfl⟩, Nat.pos_of_dvd_of_pos hn hd, hn⟩

/-- One direction of the comparison between degrees of closed points and
the specified Laurent-series extensions in Lemma 2.1. -/
theorem closedDegree_dvd_localDegree {k : Type u} [Field k] {V : Scheme.{u}}
    (π : V ⟶ Spec (.of (LaurentSeries k))) [IsSeparated π] {e : ℕ} (h : e ∈ localDegrees π) :
    ∃ n ∈ closedDegrees π, 0 < n ∧ n ∣ e := by
  obtain ⟨he, P, hP⟩ := h
  have heq := ramificationDegree k he
  simpa only [heq] using closedDegree_of_fieldPoint (ramify k he) π (heq.symm ▸ he) P hP

/-- A residue extension of degree one gives a section over the ground
field, using the inverse of the induced field isomorphism. -/
theorem section_of_closedDegree_one {K : Type u} [Field K] {V : Scheme.{u}}
    (π : V ⟶ Spec (.of K)) (h : 1 ∈ closedDegrees π) :
    ∃ P : Spec (.of K) ⟶ V, P ≫ π = 𝟙 _ := by
  obtain ⟨x, _, hx⟩ := h
  let β := Spec.preimage (V.fromSpecResidueField x ≫ π)
  letI := β.hom.toAlgebra
  have hn : Module.finrank K (V.residueField x) = 1 := hx
  have hs : Function.Surjective β.hom := by
    intro w
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (1 : V.residueField x) one_ne_zero).mp hn w
    exact ⟨a, by simpa [Algebra.smul_def] using ha⟩
  let E := RingEquiv.ofBijective β.hom ⟨β.hom.injective,hs⟩
  refine ⟨Spec.map (CommRingCat.ofHom E.symm.toRingHom) ≫ V.fromSpecResidueField x, ?_⟩
  rw [Category.assoc, ← Spec.map_preimage (V.fromSpecResidueField x ≫ π), ← Spec.map_comp,
    ← Spec.map_id]
  congr 1
  ext y
  exact E.symm_apply_apply y

/-- Without a rational point, a local point over a prime degree
extension must have that exact residue degree. -/
theorem prime_closedDegree_of_localDegree {k : Type u} [Field k] {V : Scheme.{u}}
    (π : V ⟶ Spec (.of (LaurentSeries k))) [IsSeparated π] {p : ℕ} (hp : p.Prime)
    (h : p ∈ localDegrees π) (h1 : 1 ∉ localDegrees π) : p ∈ closedDegrees π := by
  obtain ⟨n, hn, _, hnp⟩ := closedDegree_dvd_localDegree π h
  rcases (Nat.dvd_prime hp).mp hnp with rfl | rfl
  · obtain ⟨P,hP⟩ := section_of_closedDegree_one π hn
    exact (h1 ⟨by decide, P, by simpa [ramify_one] using hP⟩).elim
  · exact hn

/-- Two relatively prime local extension degrees force index one, even
before comparing with multiplicities on any regular model. -/
theorem index_one_of_coprime_localDegrees {k : Type u} [Field k] {V : Scheme.{u}}
    (π : V ⟶ Spec (.of (LaurentSeries k))) [IsSeparated π] {a b : ℕ}
    (ha : a ∈ localDegrees π) (hb : b ∈ localDegrees π) (hcop : a.Coprime b) :
    ∀ n : ℕ, (∀ m ∈ closedDegrees π, n ∣ m) → n ∣ 1 := by
  obtain ⟨i, hi, _, hia⟩ := closedDegree_dvd_localDegree π ha
  obtain ⟨j, hj, _, hjb⟩ := closedDegree_dvd_localDegree π hb
  intro n hn
  rw [← hcop.gcd_eq_one]
  exact Nat.dvd_gcd ((hn i hi).trans hia) ((hn j hj).trans hjb)

end OrbifoldMordell
