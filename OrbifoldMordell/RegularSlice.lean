import OrbifoldMordell.HeightBound

namespace OrbifoldMordell
open IsLocalRing
universe u

section RegularSlice
variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- Exchange one member of a finite generating set of the maximal ideal
for any w with nonzero cotangent class. -/
theorem exchange_parameter (a : Finset R) (ha : Ideal.span (a : Set R) = maximalIdeal R)
    {w : R} (hw : w ∈ maximalIdeal R) (hn : w ∉ maximalIdeal R ^ 2) :
    ∃ b : Finset R, b.card < a.card ∧
      maximalIdeal R = Ideal.span (b : Set R) ⊔ Ideal.span {w} := by
  classical
  have hm (x : R) (hx : x ∈ a) : x ∈ maximalIdeal R := ha ▸
    (Ideal.subset_span (show x ∈ (a : Set R) from hx))
  obtain ⟨f,_,hf⟩ := Submodule.mem_span_finset.mp
    (show w ∈ Ideal.span (a : Set R) by rwa [ha])
  simp only [smul_eq_mul] at hf
  have hunit : ∃ z ∈ a, IsUnit (f z) := by
    by_contra h
    push_neg at h
    apply hn
    rw [sq, ← hf]
    exact Ideal.sum_mem _ (fun x hx =>
      Ideal.mul_mem_mul ((mem_maximalIdeal _).mpr (h x hx)) (hm x hx))
  obtain ⟨z,hz,hzu⟩ := hunit
  let I := Ideal.span (a.erase z : Set R)
  let J := I ⊔ Ideal.span {w}
  have hle : I ≤ maximalIdeal R := Ideal.span_le.mpr (fun x hx => hm x (Finset.mem_of_mem_erase hx))
  have hJ (x : R) (hx : x ∈ a.erase z) : x ∈ J :=
    (show I ≤ J from le_sup_left) (Ideal.subset_span hx)
  have he : f z * z + ∑ x ∈ a.erase z, f x*x = w :=
    (Finset.add_sum_erase a (fun x => f x * x) hz).trans hf
  have hzz : f z*z ∈ J := by
    have H : w ∈ J := (show Ideal.span {w} ≤ J from le_sup_right)
      (Ideal.subset_span (Set.mem_singleton w))
    have HS : ∑ x ∈ a.erase z, f x*x ∈ J :=
      J.sum_mem (fun x hx => J.mul_mem_left _ (hJ x hx))
    simpa only [← he,add_sub_cancel_right] using J.sub_mem H HS
  have hzJ : z ∈ J := by
    obtain ⟨y,hy⟩ := hzu.exists_left_inv
    simpa only [← mul_assoc, hy, one_mul] using J.mul_mem_left y hzz
  refine ⟨a.erase z,Finset.card_erase_lt_of_mem hz,le_antisymm ?_
    (sup_le hle ((Ideal.span_singleton_le_iff_mem _).mpr hw))⟩
  rw [← ha,Ideal.span_le]
  intro y hy
  by_cases e : y = z
  · exact e.symm ▸ hzJ
  · exact hJ y (Finset.mem_erase.mpr ⟨e,hy⟩)

/-- In a regular local ring, a parameter with nonzero cotangent
class admits a transverse slice. The height bound prevents the remaining
parameters from cutting out just the closed point. -/
theorem regular_parameter_slice [IsNoetherianRing R]
    (hreg : ringKrullDim R = (maximalIdeal R).spanFinrank)
    {w : R} (hw : w ∈ maximalIdeal R) (hn : w ∉ maximalIdeal R ^ 2) :
    ∃ I : Ideal R, maximalIdeal R = I ⊔ Ideal.span {w} ∧ w ∉ I.radical := by
  classical
  obtain ⟨s,hc,hs⟩ := (IsNoetherian.noetherian (maximalIdeal R)).exists_span_set_encard_eq_spanFinrank
  have hfin := Set.finite_of_encard_eq_coe hc
  have he : Ideal.span (hfin.toFinset : Set R) = maximalIdeal R := by
    rw [hfin.coe_toFinset]
    exact hs
  obtain ⟨b,hb,hb'⟩ := exchange_parameter hfin.toFinset he hw hn
  refine ⟨Ideal.span (b : Set R),hb',fun h => ?_⟩
  have H := dimension_le_equations b (fun x hx => by
    rw [hb']
    exact Submodule.mem_sup_left (Ideal.subset_span hx)) (by
      rw [hb']
      exact sup_le Ideal.le_radical ((Ideal.span_singleton_le_iff_mem _).mpr h))
  have eq : hfin.toFinset.card = (maximalIdeal R).spanFinrank :=
    Nat.cast_injective (R := ENat) (hfin.encard_eq_coe_toFinset_card.symm.trans hc)
  rw [hreg, ← eq] at H
  exact (not_le_of_gt hb) (by exact_mod_cast H)

end RegularSlice

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

section
variable {k : Type u} [Field k] {M : Scheme.{u}} (π : M ⟶ Spec (.of (PowerSeries k)))

/-- For each distinct multiplicity find a closed point at which the
fibre equation is that power of a regular parameter, up to a unit. -/
def HasComponentParameters : Prop :=
  let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
  ∀ m ∈ componentDegrees Y,
    ∃ (x : M) (_ : IsClosed ({x} : Set M)) (w v : M.presheaf.stalk x),
      IsUnit v ∧ fibreParameter π x = w^m*v ∧
        w ∈ maximalIdeal _ ∧ w ∉ (maximalIdeal (M.presheaf.stalk x)) ^ 2

theorem transverseSlices_of_componentParameters (hreg : RegularScheme M)
    (h : HasComponentParameters π) : HasTransverseSlices π := by
  intro m hm
  obtain ⟨x,hx,w,v,hv,ht,hw,hn⟩ := h m hm
  haveI : IsNoetherianRing (M.presheaf.stalk x) := (hreg x).1
  obtain ⟨I,hi,hr⟩ := regular_parameter_slice (hreg x).2 hw hn
  exact ⟨x,hx,w,v,I,hv,ht,hi,hr⟩

/-- Existence of a power of a parameter in one closed-point stalk
suffices to realize that exponent as an exact closed-point degree. -/
theorem closedDegree_of_regular_parameter [CharZero k] [IsAlgClosed k]
    [LocallyOfFiniteType π] [IsSeparated π] (hreg : RegularScheme M) {m : ℕ} (hm : 0 < m)
    (x : M) (hx : IsClosed ({x} : Set M)) (w v : M.presheaf.stalk x)
    (hv : IsUnit v) (ht : fibreParameter π x = w^m*v)
    (hw : w ∈ maximalIdeal _) (hn : w ∉ (maximalIdeal (M.presheaf.stalk x)) ^ 2) :
    let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
    m ∈ closedDegrees (pullback.snd π η) := by
  haveI : IsNoetherianRing (M.presheaf.stalk x) := (hreg x).1
  obtain ⟨I,hi,hr⟩ := regular_parameter_slice (hreg x).2 hw hn
  exact closedDegree_of_transverseDisk π hm
    (transverseDisk_of_slice π hm x hx w v I hv ht hi hr)

theorem componentRealization_of_parameters [CharZero k] [IsAlgClosed k]
    [LocallyOfFiniteType π] [IsSeparated π] (hreg : RegularScheme M)
    (h : HasComponentParameters π) : ComponentRealization π :=
  componentRealization_of_slices π (transverseSlices_of_componentParameters π hreg h)

/-- The remaining inputs to this reduction are factoriality and
existence of points with a single regular parameter as above. -/
theorem localIndex_of_factorial_and_parameters (k : Type u) [Field k] [CharZero k]
    [IsAlgClosed k]
    (geometry : ∀ (M : Scheme.{u}) (π : M ⟶ Spec (.of (PowerSeries k))),
      let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
      let ρ := pullback.snd π η
      AlgebraicGeometry.IsIntegral M → RegularScheme M → IsProper π → Flat π →
        GeometricallyIntegral ρ → IsSmooth ρ → FactorialStalks M ∧ HasComponentParameters π) :
    LocalIndexStatement k := by
  apply localIndex_of_factorial_and_transverse_slices
  intro M π η ρ hi hreg hp hflat hg hs
  obtain ⟨hfac,ht⟩ := geometry M π hi hreg hp hflat hg hs
  exact ⟨hfac,transverseSlices_of_componentParameters π hreg ht⟩

end
end OrbifoldMordell
