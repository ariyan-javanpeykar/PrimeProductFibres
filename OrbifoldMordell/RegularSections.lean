import OrbifoldMordell.HeightBound

namespace OrbifoldMordell
open IsLocalRing
universe u

open private OrbifoldMordell.raise_chain from OrbifoldMordell.HeightBound

section
variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- The remaining parameters a generate the maximal ideal modulo I.
No chain of primes over I can be longer than the list of parameters. -/
theorem parameter_chain_bound (I : Ideal R) (a : Finset R)
    (hm : maximalIdeal R = I ⊔ Ideal.span (a : Set R))
    (s : LTSeries (PrimeSpectrum R)) (hi : I ≤ s.head.asIdeal) : s.length ≤ a.card := by
  apply chain_length_le_equations a _ s
  · intro P hp hx
    rw [hm]
    exact sup_le (hi.trans hp) (Ideal.span_le.mpr (fun x h => hx x h))
  · intro x hx
    rw [hm]
    exact Submodule.mem_sup_right (Ideal.subset_span hx)

/-- Removing one generator from a full-length system leaves a chain
of the appropriate length on the new section. Its first prime contains
the old first prime. -/
theorem parameter_chain_step (I : Ideal R) (a : Finset R) (x : R)
    (hm : maximalIdeal R = (I ⊔ Ideal.span {x}) ⊔ Ideal.span (a : Set R))
    (s : LTSeries (PrimeSpectrum R)) (hi : I ≤ s.head.asIdeal) (hl : s.length = a.card+1) :
    x ∉ s.head.asIdeal ∧ ∃ q : LTSeries (PrimeSpectrum R), q.length = a.card ∧
      s.head ≤ q.head ∧ I ⊔ Ideal.span {x} ≤ q.head.asIdeal := by
  constructor
  · intro hx
    have H := parameter_chain_bound _ a hm s
      (sup_le hi ((Ideal.span_singleton_le_iff_mem _).mpr hx))
    omega
  · let T : PrimeSpectrum R := ⟨maximalIdeal R,inferInstance⟩
    have ht : s.last ≤ T := le_maximalIdeal s.last.isPrime.ne_top
    have hlt : s.eraseLast.last < s.last := s.eraseLast_last_rel_last (by omega)
    have hx : x ∈ maximalIdeal R := by
      rw [hm]
      exact Submodule.mem_sup_left (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
    obtain ⟨q,hq,hhead,hxq,_⟩ := OrbifoldMordell.raise_chain s.eraseLast T (hlt.trans_le ht) x hx
    exact ⟨q,by rw [hq,RelSeries.eraseLast_length]; omega,hhead,
      sup_le (hi.trans hhead) ((Ideal.span_singleton_le_iff_mem _).mpr hxq)⟩

private theorem prime_eq_of_parameter_step (I P : Ideal R) (hp : P.IsPrime)
    (x : R) (hx : x ∈ maximalIdeal R) (hxp : x ∉ P) (hi : I ≤ P) (hle : P ≤ I ⊔ Ideal.span {x}) :
    I = P := by
  refine le_antisymm hi ?_
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (((Ideal.span_singleton_le_iff_mem _).mpr hx).trans (maximalIdeal_le_jacobson ⊥))
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (hle hz)
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hb
  have H : x*y ∈ P := by simpa using P.sub_mem hz (hi ha)
  have hy : y ∈ P := (hp.mem_or_mem H).resolve_left hxp
  exact Submodule.mem_sup.mpr ⟨a,ha,_,Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hy,rfl⟩

/-- A quotient of a Noetherian local ring whose maximal ideal has as many
generators as its dimension is a domain. In fact the kernel is the first
prime of any maximal-length chain above it. -/
theorem parameter_chain_head (I : Ideal R) (a : Finset R)
    (hm : maximalIdeal R = I ⊔ Ideal.span (a : Set R))
    (s : LTSeries (PrimeSpectrum R)) (hi : I ≤ s.head.asIdeal) (hl : s.length = a.card) :
    I = s.head.asIdeal := by
  classical
  induction a using Finset.induction_on generalizing I s with
  | empty =>
    rw [Finset.coe_empty,Ideal.span_empty,sup_bot_eq] at hm
    exact le_antisymm hi ((le_maximalIdeal s.head.isPrime.ne_top).trans_eq hm)
  | @insert x a hx ih =>
    rw [Finset.coe_insert,Ideal.span_insert,← sup_assoc] at hm
    rw [Finset.card_insert_of_not_mem hx] at hl
    obtain ⟨hxp,q,hq,hhead,hjq⟩ := parameter_chain_step I a x hm s hi hl
    have he := ih _ hm q hjq hq
    have hx' : x ∈ maximalIdeal R := by
      rw [hm]
      exact Submodule.mem_sup_left (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
    exact prime_eq_of_parameter_step I _ s.head.isPrime x hx' hxp hi (le_trans hhead he.ge)

end

/-- The domain consequence of regularity, with the dimension convention
used in RegularScheme. -/
theorem regular_local_domain (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (hreg : ringKrullDim R = (maximalIdeal R).spanFinrank) : IsDomain R := by
  classical
  obtain ⟨s,hc,hs⟩ := (IsNoetherian.noetherian (maximalIdeal R)).exists_span_set_encard_eq_spanFinrank
  have hf := Set.finite_of_encard_eq_coe hc
  have he : Ideal.span (hf.toFinset : Set R) = maximalIdeal R := by
    rw [hf.coe_toFinset]
    exact hs
  have hn : hf.toFinset.card = (maximalIdeal R).spanFinrank :=
    Nat.cast_injective (R := ENat) (hf.encard_eq_coe_toFinset_card.symm.trans hc)
  obtain ⟨p,hp⟩ := (Order.le_krullDim_iff (α := PrimeSpectrum R) (n := hf.toFinset.card)).mp
    (by change _ ≤ ringKrullDim R; rw [hreg,hn])
  have hb : (⊥ : Ideal R) = p.head.asIdeal :=
    parameter_chain_head ⊥ hf.toFinset (by rw [bot_sup_eq,he]) p bot_le hp
  have hi : (⊥ : Ideal R).IsPrime := hb.symm ▸ p.head.isPrime
  haveI : NoZeroDivisors R := ⟨fun {_ _} h => hi.mem_or_mem h⟩
  exact NoZeroDivisors.to_isDomain R

end OrbifoldMordell
