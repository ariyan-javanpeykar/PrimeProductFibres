import OrbifoldMordell.LaurentExtension
import OrbifoldMordell.ResidueDegrees

namespace OrbifoldMordell

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u

/-- Zariski's lemma on the residue field, with the ground field structure
induced by the given morphism. -/
theorem finite_closed_residue {K : Type u} [Field K] {V : Scheme.{u}}
    (π : V ⟶ Spec (.of K)) [LocallyOfFiniteType π] (x : V) (hx : IsClosed ({x} : Set V)) :
    letI := (Spec.preimage (V.fromSpecResidueField x ≫ π)).hom.toAlgebra
    FiniteDimensional K (V.residueField x) := by
  let β := Spec.preimage (V.fromSpecResidueField x ≫ π)
  letI : Algebra K (V.residueField x) := β.hom.toAlgebra
  haveI : IsClosedImmersion (V.fromSpecResidueField x) := by
    apply IsClosedImmersion.of_isPreimmersion
    have H : Set.range (V.fromSpecResidueField x).base = {x} := by
      ext y
      constructor
      · rintro ⟨z,rfl⟩
        exact Scheme.fromSpecResidueField_apply x z
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        subst y
        exact ⟨IsLocalRing.closedPoint (V.residueField x), Scheme.fromSpecResidueField_apply x _⟩
    rwa [H]
  have h : LocallyOfFiniteType (Spec.map β) := by
    rw [show Spec.map β = _ from Spec.map_preimage _]
    infer_instance
  haveI : Algebra.FiniteType K (V.residueField x) :=
    (show β.hom.FiniteType from HasRingHomProperty.Spec_iff.mp h)
  exact finite_of_finite_type_of_isJacobsonRing K (V.residueField x)

/-- Every closed point of exact degree n gives a point over the particular
Laurent-series extension t = uⁿ. No regular model is needed for this step. -/
theorem closedDegrees_subset_localDegrees {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {V : Scheme.{u}} (π : V ⟶ Spec (.of (LaurentSeries k))) [LocallyOfFiniteType π] :
    closedDegrees π ⊆ localDegrees π := by
  rintro n ⟨x, hx, rfl⟩
  let β := Spec.preimage (V.fromSpecResidueField x ≫ π)
  letI : Algebra (LaurentSeries k) (V.residueField x) := β.hom.toAlgebra
  haveI : FiniteDimensional (LaurentSeries k) (V.residueField x) := finite_closed_residue π x hx
  obtain ⟨he,E,hE⟩ := laurent_extension (k := k) (L := V.residueField x)
  refine ⟨he, Spec.map (CommRingCat.ofHom E.toRingHom) ≫ V.fromSpecResidueField x, ?_⟩
  rw [Category.assoc, ← Spec.map_preimage (V.fromSpecResidueField x ≫ π), ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  exact hE z

section Comparison
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {V : Scheme.{u}}
    (π : V ⟶ Spec (.of (LaurentSeries k))) [LocallyOfFiniteType π] [IsSeparated π]

/-- Equality of minima, including the case in which neither set has a least element. -/
theorem least_closed_iff_local (n : ℕ) :
    IsLeast (closedDegrees π) n ↔ IsLeast (localDegrees π) n := by
  have h := closedDegrees_subset_localDegrees π
  constructor
  · intro hn
    refine ⟨h hn.1, fun m hm => ?_⟩
    obtain ⟨r, hr, _, hdiv⟩ := closedDegree_dvd_localDegree π hm
    exact (hn.2 hr).trans (Nat.le_of_dvd hm.choose hdiv)
  · intro hn
    obtain ⟨r, hr, _, hdiv⟩ := closedDegree_dvd_localDegree π hn.1
    have heq : r = n := le_antisymm (Nat.le_of_dvd hn.1.choose hdiv) (hn.2 (h hr))
    exact ⟨heq ▸ hr, fun _ hm => hn.2 (h hm)⟩

/-- Equivalence of the common-divisor tests for the index. -/
theorem closed_divisors_iff_local (a : ℕ) :
    (∀ n ∈ closedDegrees π, a ∣ n) ↔ ∀ n ∈ localDegrees π, a ∣ n := by
  constructor
  · intro h n hn
    obtain ⟨m, hm, _, hdiv⟩ := closedDegree_dvd_localDegree π hn
    exact (h m hm).trans hdiv
  · exact fun h n hn => h n (closedDegrees_subset_localDegrees π hn)

end Comparison

open HahnSeries in
theorem ramify_comp (k : Type*) [Field k] {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (ramify k hn).comp (ramify k hm) = ramify k (Nat.mul_pos hm hn) := by
  ext1 x
  rw [RingHom.comp_apply]
  ext a
  by_cases h : ∃ b : ℤ, (n : ℤ)*b = a
  · obtain ⟨b,rfl⟩ := h
    rw [show (ramify k hn (ramify k hm x)).coeff ((n : ℤ)*b) =
      (ramify k hm x).coeff b from embDomain_coeff (a := b)]
    by_cases h' : ∃ c : ℤ, (m : ℤ)*c = b
    · obtain ⟨c,rfl⟩ := h'
      rw [show (n : ℤ)*(m*c) = ((↑(m*n) : ℤ)*c) by push_cast; ring]
      exact (embDomain_coeff (a := c)).trans (embDomain_coeff (a := c)).symm
    · rw [show (ramify k hm x).coeff b = 0 from embDomain_notin_range h']
      symm
      apply embDomain_notin_range
      rintro ⟨c,hc⟩
      change ((m*n : ℕ) : ℤ)*c = n*b at hc
      push_cast at hc
      exact h' ⟨c, mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn.ne')
        (show (n : ℤ)*(m*c) = n*b by rw [← hc]; ring)⟩
  · rw [show (ramify k hn (ramify k hm x)).coeff a = 0 from embDomain_notin_range h]
    symm
    apply embDomain_notin_range
    rintro ⟨c,hc⟩
    change ((m*n : ℕ) : ℤ)*c = a at hc
    exact h ⟨m*c, by rw [← hc]; push_cast; ring⟩

/-- The extension degrees admitting points are precisely the positive
multiples of closed-point degrees. These two sets need not coincide. -/
theorem localDegree_iff_closedDegree_dvd {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {V : Scheme.{u}} (π : V ⟶ Spec (.of (LaurentSeries k))) [LocallyOfFiniteType π]
    [IsSeparated π] (e : ℕ) :
    e ∈ localDegrees π ↔ 0 < e ∧ ∃ n ∈ closedDegrees π, n ∣ e := by
  constructor
  · intro h
    obtain ⟨n,hn,_,hd⟩ := closedDegree_dvd_localDegree π h
    exact ⟨h.choose, n,hn,hd⟩
  · rintro ⟨he,n,hn,m,rfl⟩
    obtain ⟨hp,P,hP⟩ := closedDegrees_subset_localDegrees π hn
    have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h] at he)
    refine ⟨he, Spec.map (CommRingCat.ofHom (ramify k hm)) ≫ P, ?_⟩
    rw [Category.assoc, hP, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (ramify_comp k hp hm))

end OrbifoldMordell
