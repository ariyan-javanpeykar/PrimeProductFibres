import OrbifoldMordell.DiskSection
import OrbifoldMordell.GraphExtension

namespace OrbifoldMordell

universe u

open Polynomial IsLocalRing
section
variable {R : Type u} [CommRing R] [IsLocalRing R] {k : Type*} [Field k]

/-- At the origin of the extra affine line the localized polynomial
ring has a prime chain one step longer than the original chain. -/
theorem graph_chain (P : Ideal R[X]) [P.IsPrime]
    (hp : P = (maximalIdeal R).map C ⊔ Ideal.span {X})
    (s : LTSeries (PrimeSpectrum R)) :
    ∃ q : LTSeries (PrimeSpectrum (Localization.AtPrime P)), q.length = s.length + 1 := by
  let A := Localization.AtPrime P
  let E := (IsLocalization.AtPrime.orderIsoOfPrime A P).symm
  let w : PrimeSpectrum R → {Q : Ideal R[X] // Q.IsPrime ∧ Q ≤ P} :=
    fun p => ⟨p.asIdeal.map C,Ideal.isPrime_map_C_of_isPrime p.isPrime,by
      rw [hp]
      exact (Ideal.map_mono (le_maximalIdeal p.isPrime.ne_top)).trans le_sup_left⟩
  have hw : StrictMono w := by
    intro x y hxy
    change x.asIdeal.map C < y.asIdeal.map C
    refine lt_iff_le_not_le.mpr ⟨Ideal.map_mono hxy.le,fun h => (not_le_of_gt hxy) ?_⟩
    change y.asIdeal ≤ x.asIdeal
    exact (Ideal.map_le_iff_le_comap.mp h).trans (comap_polynomial_extension _).le
  let v : {Q : Ideal A // Q.IsPrime} → PrimeSpectrum A := fun p => ⟨p.val,p.property⟩
  have hv : StrictMono v := fun _ _ h => h
  let F := v ∘ E ∘ w
  have hF : StrictMono F := hv.comp (E.strictMono.comp hw)
  let m : {Q : Ideal R[X] // Q.IsPrime ∧ Q ≤ P} := ⟨P,inferInstance,le_rfl⟩
  have hl : (s.map F hF).last < v (E m) := by
    rw [LTSeries.last_map]
    apply hv
    apply E.strictMono
    refine lt_iff_le_not_le.mpr ⟨(w s.last).property.2,fun h => ?_⟩
    have hx : (X : R[X]) ∈ P := by rw [hp];exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
    have H := Ideal.mem_map_C_iff.mp (show X ∈ s.last.asIdeal.map C from h hx) 1
    exact s.last.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using H))
  exact ⟨(s.map F hF).snoc _ hl,rfl⟩

/-- Evaluation on the disk, with the new variable sent to its uniformizer. -/
noncomputable def graphEval (φ : R →+* PowerSeries k) : R[X] →+* PowerSeries k :=
  eval₂RingHom φ PowerSeries.X

omit [IsLocalRing R] in
@[simp] theorem graphEval_C (φ : R →+* PowerSeries k) (x : R) : graphEval φ (C x) = φ x :=
  eval₂_C _ _

omit [IsLocalRing R] in
@[simp] theorem graphEval_X (φ : R →+* PowerSeries k) : graphEval φ X = PowerSeries.X :=
  eval₂_X _ _

theorem graph_origin (φ : R →+* PowerSeries k) [IsLocalHom φ] :
    (maximalIdeal (PowerSeries k)).comap (graphEval φ) =
      (maximalIdeal R).map C ⊔ Ideal.span {X} := by
  let P := (maximalIdeal (PowerSeries k)).comap (graphEval φ)
  have hc (z : R) : C z ∈ P ↔ z ∈ maximalIdeal R := by
    change graphEval φ (C z) ∈ maximalIdeal (PowerSeries k) ↔ _
    rw [graphEval_C,← not_iff_not,not_mem_maximalIdeal,not_mem_maximalIdeal,isUnit_map_iff]
  have hx : X ∈ P := by
    change graphEval φ X ∈ maximalIdeal (PowerSeries k)
    rw [graphEval_X]
    exact PowerSeries.X_irreducible.not_isUnit
  refine le_antisymm ?_ (sup_le (Ideal.map_le_iff_le_comap.mpr (fun z hz => (hc z).mpr hz))
    ((Ideal.span_singleton_le_iff_mem _).mpr hx))
  intro p h
  obtain ⟨a,ha⟩ : X ∣ p - C (p.coeff 0) := X_dvd_iff.mpr (by simp)
  have H : C (p.coeff 0) ∈ P := by simpa [← ha] using P.sub_mem h (P.mul_mem_right a hx)
  exact Submodule.mem_sup.mpr ⟨_,Ideal.mem_map_of_mem _ ((hc _).mp H),_,
    Ideal.mem_span_singleton.mpr (show X ∣ p - C (p.coeff 0) from ⟨a,ha⟩),by abel⟩

omit [IsLocalRing R] in
/-- Polynomial approximation needs only surjectivity on residue fields. -/
theorem graph_approx (φ : R →+* PowerSeries k)
    (hc : ∀ c : k, ∃ z, PowerSeries.constantCoeff k (φ z) = c)
    (n : ℕ) (b : PowerSeries k) : ∃ p, PowerSeries.X^n ∣ b - graphEval φ p := by
  induction n generalizing b with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := hc (PowerSeries.constantCoeff k b)
    obtain ⟨d,hd⟩ : PowerSeries.X ∣ b - φ z := PowerSeries.X_dvd_iff.mpr (by simp [hz])
    obtain ⟨p,hp⟩ := ih d
    refine ⟨C z + X*p,?_⟩
    rw [map_add,map_mul,graphEval_C,graphEval_X,← sub_sub,hd,← mul_sub,pow_succ']
    exact mul_dvd_mul_left _ hp

theorem graph_parameters (φ : R →+* PowerSeries k) [IsLocalHom φ]
    (hc : ∀ c : k, ∃ z, PowerSeries.constantCoeff k (φ z) = c)
    (n : ℕ) (a : Finset R) (ha : Ideal.span (a : Set R) = maximalIdeal R) :
    ∃ b : Finset R[X], b.card ≤ a.card ∧
      (maximalIdeal R).map C ⊔ Ideal.span {X} = Ideal.span (b : Set R[X]) ⊔ Ideal.span {X} ∧
      ∀ p ∈ b, PowerSeries.X^(n+1) ∣ graphEval φ p := by
  classical
  have H (z : R) (hz : z ∈ a) :
      ∃ p, PowerSeries.X^(n+1) ∣ graphEval φ (C z - X*p) := by
    have hm : z ∈ maximalIdeal R := ha ▸ Ideal.subset_span hz
    have hu : ¬ IsUnit (φ z) := fun h => hm ((isUnit_map_iff φ z).mp h)
    rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not] at hu
    obtain ⟨d,hd⟩ := PowerSeries.X_dvd_iff.mpr hu
    obtain ⟨p,hp⟩ := graph_approx φ hc n d
    refine ⟨p,?_⟩
    rw [map_sub,map_mul,graphEval_C,graphEval_X,hd,← mul_sub,pow_succ']
    exact mul_dvd_mul_left _ hp
  choose! p hp using H
  let f := fun z => C z - X*p z
  refine ⟨a.image f,Finset.card_image_le,?_,?_⟩
  · rw [← ha,Ideal.map_span,Finset.coe_image]
    apply le_antisymm
    · refine sup_le (Ideal.span_le.mpr ?_) le_sup_right
      rintro _ ⟨z,hz,rfl⟩
      exact mem_add_generator.mpr ⟨p z,by rw [mul_comm];exact Ideal.subset_span ⟨z,hz,rfl⟩⟩
    · refine sup_le (Ideal.span_le.mpr ?_) le_sup_right
      rintro _ ⟨z,hz,rfl⟩
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (Ideal.subset_span ⟨z,hz,rfl⟩))
        (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact hp z hz

/-- Local intersection formula for a disk on a regular scheme. The
contact degree belongs to every additive submonoid containing the
generic multiplicities. Passing to the graph supplies a uniformizer
even for disks tangent to every original parameter. -/
theorem degree_of_regular_disk [IsNoetherianRing R]
    (hreg : ringKrullDim R = (maximalIdeal R).spanFinrank)
    (φ : R →+* PowerSeries k) [IsLocalHom φ]
    (hc : ∀ c : k, ∃ z, PowerSeries.constantCoeff k (φ z) = c)
    {t : R} {e : ℕ} (ht : φ t = PowerSeries.X^e)
    {D : AddSubmonoid ℕ} (hD : GenericLengthsIn (Ideal.span {t}) D) : e ∈ D := by
  classical
  obtain ⟨s,hc',hs⟩ := (IsNoetherian.noetherian (maximalIdeal R)).exists_span_set_encard_eq_spanFinrank
  have hf := Set.finite_of_encard_eq_coe hc'
  let a := hf.toFinset
  have ha : Ideal.span (a : Set R) = maximalIdeal R := by
    unfold a
    rw [hf.coe_toFinset]
    exact hs
  have hn : a.card = (maximalIdeal R).spanFinrank :=
    Nat.cast_injective (R := ENat) (hf.encard_eq_coe_toFinset_card.symm.trans hc')
  obtain ⟨p,hp⟩ := (Order.le_krullDim_iff (α := PrimeSpectrum R) (n := a.card)).mp
    (by change _ ≤ ringKrullDim R;rw [hreg,hn])
  let P := (maximalIdeal (PowerSeries k)).comap (graphEval φ)
  let A := Localization.AtPrime P
  let f := algebraMap R[X] A
  have hP : P = (maximalIdeal R).map C ⊔ Ideal.span {X} := graph_origin φ
  have hu : ∀ y : P.primeCompl, IsUnit (graphEval φ y) := fun y => not_mem_maximalIdeal.mp y.property
  let ψ : A →+* PowerSeries k := IsLocalization.lift hu
  have hψ (x : R[X]) : ψ (f x) = graphEval φ x := IsLocalization.lift_eq hu x
  obtain ⟨q,hq⟩ := graph_chain P hP p
  obtain ⟨b,hb,hb',hb''⟩ := graph_parameters φ hc e a ha
  have hm : maximalIdeal A = Ideal.span (↑(b.image f) : Set A) ⊔ Ideal.span {f X} := by
    calc
      _ = P.map f := Localization.AtPrime.map_eq_maximalIdeal.symm
      _ = (Ideal.span (b : Set R[X]) ⊔ Ideal.span {X}).map f := congrArg (Ideal.map f) (hP.trans hb')
      _ = _ := by
        rw [Ideal.map_sup,Ideal.map_span,Ideal.map_span,Set.image_singleton,Finset.coe_image]
  haveI : IsNoetherianRing A := IsLocalization.isNoetherianRing P.primeCompl A inferInstance
  have Hd := hD.polynomial.localize P.primeCompl A
  rw [Ideal.map_span,Set.image_singleton,Ideal.map_span,Set.image_singleton] at Hd
  refine degree_of_slice (b.image f) (f X) (f (C t)) hm q ?_ ψ (by rw [hψ,graphEval_X])
    (e := e) (by rw [hψ,graphEval_C,ht]) ?_ Hd
  · rw [hq,hp]
    exact Nat.succ_le_succ (Finset.card_image_le.trans hb)
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    rw [hψ]
    exact hb'' z hz

end
end OrbifoldMordell
