import OrbifoldMordell.Prescribed

namespace OrbifoldMordell

universe u

open IsLocalRing
variable {R S : Type u} [CommRing R] [CommRing S]

private theorem flat_chain (f : R →+* S) (hf : f.Flat) (p : LTSeries (PrimeSpectrum R))
    (y : PrimeSpectrum S) (hy : p.last ≤ PrimeSpectrum.comap f y) :
    p.length ≤ Order.height y := by
  by_cases hp : p.length = 0
  · simp [hp]
  have h : p.eraseLast.last < PrimeSpectrum.comap f y :=
    lt_of_lt_of_le (p.eraseLast_last_rel_last hp) hy
  obtain ⟨z,hz,he⟩ := hf.generalizingMap_comap ((PrimeSpectrum.le_iff_specializes _ _).mp h.le)
  have hzy : z < y := lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes _ _).mpr hz)
    (fun e => h.ne (he.symm.trans (congrArg (PrimeSpectrum.comap f) e)))
  have hi := flat_chain f hf p.eraseLast z he.ge
  have H := (add_le_add hi le_rfl).trans (Order.height_add_one_le hzy)
  rwa [← Nat.cast_succ,RelSeries.eraseLast_length,Nat.succ_eq_add_one,Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)] at H
termination_by p.length
decreasing_by simp only [RelSeries.eraseLast_length]; omega

variable [IsLocalRing R] [IsLocalRing S]

theorem flat_local_dimension (f : R →+* S) [IsLocalHom f] (hf : f.Flat) :
    ringKrullDim R ≤ ringKrullDim S := by
  unfold ringKrullDim
  apply le_trans _ (Order.height_le_krullDim (closedPoint S))
  unfold Order.krullDim
  apply iSup_le
  intro p
  have h : (PrimeSpectrum.comap f (closedPoint S)).asIdeal = maximalIdeal R :=
    ((local_hom_TFAE f).out 0 4 rfl rfl).mp ‹_›
  have he : p.last ≤ PrimeSpectrum.comap f (closedPoint S) :=
    (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp (by rw [h];exact le_maximalIdeal p.last.isPrime.ne_top)
  exact_mod_cast flat_chain f hf p (closedPoint S) he

theorem dimension_le_spanFinrank (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] : ringKrullDim R ≤ (maximalIdeal R).spanFinrank := by
  obtain ⟨s,hc,hs⟩ := (IsNoetherian.noetherian (maximalIdeal R)).exists_span_set_encard_eq_spanFinrank
  have hf := Set.finite_of_encard_eq_coe hc
  have he : Ideal.span (hf.toFinset : Set R) = maximalIdeal R := by
    rw [hf.coe_toFinset]
    exact hs
  have hn : hf.toFinset.card = (maximalIdeal R).spanFinrank :=
    Nat.cast_injective (R := ENat) (hf.encard_eq_coe_toFinset_card.symm.trans hc)
  rw [← hn]
  exact dimension_le_equations _ (fun x hx => he ▸ Ideal.subset_span
    (show x ∈ (hf.toFinset : Set R) from hx)) (by rw [he]; exact Ideal.le_radical)

/-- Regularity ascends along flat local maps with field closed fibre. -/
theorem regular_flat_ascent [IsNoetherianRing R] [IsNoetherianRing S]
    (f : R →+* S) [IsLocalHom f] (hf : f.Flat)
    (hm : (maximalIdeal R).map f = maximalIdeal S)
    (hr : ringKrullDim R = (maximalIdeal R).spanFinrank) :
    ringKrullDim S = (maximalIdeal S).spanFinrank := by
  apply le_antisymm (dimension_le_spanFinrank S)
  apply le_trans _ (flat_local_dimension f hf)
  rw [hr]
  obtain ⟨s,hc,hs⟩ := (IsNoetherian.noetherian (maximalIdeal R)).exists_span_set_encard_eq_spanFinrank
  have hs' : Ideal.span s = maximalIdeal R := hs
  have hf' := Set.finite_of_encard_eq_coe hc
  have ha : s.ncard = (maximalIdeal R).spanFinrank := by
    rw [Set.ncard_def,hc,ENat.toNat_coe]
  have h : (maximalIdeal S).spanFinrank ≤ (maximalIdeal R).spanFinrank := by
    rw [← hm,← hs',Ideal.map_span,hs']
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (hf'.image f)).trans
      ((Set.ncard_image_le (f := f) (s := s) hf').trans ha.le)
  exact_mod_cast h

end OrbifoldMordell
