import OrbifoldMordell.TransverseSlices

namespace OrbifoldMordell
open IsLocalRing
universe u

section
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

private theorem artinian_single_prime [IsLocalRing R] (I : Ideal R)
    (h : ∀ P : Ideal R, P.IsPrime → I ≤ P → maximalIdeal R ≤ P) :
    IsArtinianRing (R ⧸ I) := by
  apply isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr
  refine ⟨inferInstance,Ring.KrullDimLE.mk₀ ?_⟩
  let f := Ideal.Quotient.mk I
  intro P hp
  have H := h _ (Ideal.IsPrime.comap f (K := P)) (by
    convert Ideal.ker_le_comap (K := P) f using 1
    exact Ideal.mk_ker.symm)
  refine ⟨hp.ne_top, fun Q hQ => by
    by_contra hn
    have H' : Q.comap f ≠ ⊤ := by
      intro he
      apply hn
      rw [← Ideal.map_comap_of_surjective f Ideal.Quotient.mk_surjective Q, he, Ideal.map_top]
    exact (not_le_of_gt hQ) ((Ideal.comap_le_comap_iff_of_surjective f
      Ideal.Quotient.mk_surjective _ _).mp ((le_maximalIdeal H').trans H))⟩

private theorem stabilization_mod [IsLocalRing R] (I : Ideal R)
    (h : ∀ P : Ideal R, P.IsPrime → I ≤ P → maximalIdeal R ≤ P)
    (J : ℕ → Ideal R) (hJ : Antitone J) :
    ∃ n, J n ⊔ I = J (n+1) ⊔ I := by
  haveI := artinian_single_prime I h
  let f := Ideal.Quotient.mk I
  let F : ℕ →o (Ideal (R ⧸ I))ᵒᵈ := ⟨fun n => (J n).map f, fun _ _ hle => Ideal.map_mono (hJ hle)⟩
  obtain ⟨n,hn⟩ := IsArtinian.monotone_stabilizes F
  have e := (Ideal.map_eq_iff_sup_ker_eq_of_surjective (I := J n) (J := J (n+1)) f
    Ideal.Quotient.mk_surjective).mp (hn _ n.le_succ)
  rw [show RingHom.ker f = I from Ideal.mk_ker] at e
  exact ⟨n,e⟩

/-- The images of an x-saturated decreasing chain stabilize modulo x.
Nakayama then shows the chain itself has a stationary step. -/
private theorem stabilize_saturated [IsLocalRing R] (Q : Ideal R) (x : R)
    (hx : x ∈ maximalIdeal R)
    (h : ∀ P : Ideal R, P.IsPrime → Q ≤ P → x ∈ P → maximalIdeal R ≤ P)
    (J : ℕ → Ideal R) (hJ : Antitone J) (hle : ∀ n, Q ≤ J n)
    (hs : ∀ n y, x*y ∈ J n → y ∈ J n) : ∃ n, J n ≤ J (n+1) := by
  obtain ⟨n,hn⟩ := stabilization_mod (Q ⊔ Ideal.span {x})
    (fun P hp hq => h P hp (le_sup_left.trans hq)
      ((Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans hq))) J hJ
  rw [← sup_assoc, ← sup_assoc, sup_eq_left.mpr (hle _), sup_eq_left.mpr (hle _)] at hn
  refine ⟨n,Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (((Ideal.span_singleton_le_iff_mem _).mpr hx).trans (maximalIdeal_le_jacobson ⊥)) ?_⟩
  intro z hz
  have H : z ∈ J (n+1) ⊔ Ideal.span {x} := hn ▸ Submodule.mem_sup_left hz
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp H
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hb
  have hxy : x*y ∈ J n := by
    simpa using (J n).sub_mem hz (hJ n.le_succ ha)
  exact Submodule.mem_sup.mpr ⟨a,ha,_,Ideal.mul_mem_mul
    (Ideal.subset_span (Set.mem_singleton x)) (hs n y hxy),rfl⟩

private theorem saturated_powers_strict {S : Type*} [CommRing S] [IsNoetherianRing S]
    [IsLocalRing S] (Q : Ideal S) [hq : Q.IsPrime] (n : ℕ)
    (h : Q ⊔ maximalIdeal S ^ n ≤ Q ⊔ maximalIdeal S ^ (n+1)) :
    maximalIdeal S ≤ Q := by
  have hp : maximalIdeal S ^ n ≤ Q := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (maximalIdeal_le_jacobson ⊥)
    rw [pow_succ'] at h
    exact le_sup_right.trans h
  exact fun _ hx => hq.mem_of_pow_mem n (hp (Ideal.pow_mem_pow hx n))

/-- Local principal ideal theorem modulo a prime. Between Q and the
closed point there is no intermediate prime if x cuts out only that point
on V(Q). The contracting powers come from the localization at P. -/
theorem principal_height_local [IsLocalRing R] (Q P : Ideal R) [hq : Q.IsPrime] [hp : P.IsPrime]
    (hqp : Q < P) (hpm : P < maximalIdeal R)
    (x : R) (hx : x ∈ maximalIdeal R)
    (h : ∀ J : Ideal R, J.IsPrime → Q ≤ J → x ∈ J → maximalIdeal R ≤ J) : False := by
  let S := Localization.AtPrime P
  haveI : IsNoetherianRing S := IsLocalization.isNoetherianRing P.primeCompl S inferInstance
  let f := algebraMap R S
  let U := Q.map f
  have hd : Disjoint (P.primeCompl : Set R) Q := by
    simp [Ideal.primeCompl, ← le_compl_iff_disjoint_left, hqp.le]
  haveI : U.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl S Q hq hd
  have hu : U.comap f = Q := IsLocalization.comap_map_of_isPrime_disjoint P.primeCompl S Q hq hd
  have hx' : x ∉ P := fun e => (not_le_of_gt hpm) (h P hp hqp.le e)
  have hunit : IsUnit (f x) := IsLocalization.map_units S (⟨x,hx'⟩ : P.primeCompl)
  let J (n : ℕ) := (U ⊔ maximalIdeal S ^ n).comap f
  have hj : Antitone J := fun _ _ hle => Ideal.comap_mono (sup_le_sup_left
    (Ideal.pow_le_pow_right hle) _)
  have hle (n) : Q ≤ J n := hu ▸ (Ideal.comap_mono (f := f)
    (show U ≤ U ⊔ maximalIdeal S ^ n from le_sup_left))
  have hs (n : ℕ) (y : R) (hy : x*y ∈ J n) : y ∈ J n := by
    let W := U ⊔ maximalIdeal S ^ n
    change f (x*y) ∈ W at hy
    rw [map_mul] at hy
    obtain ⟨z,hz⟩ := hunit.exists_left_inv
    change f y ∈ W
    simpa only [← mul_assoc,hz,one_mul] using W.mul_mem_left z hy
  obtain ⟨n,hn⟩ := stabilize_saturated Q x hx h J hj hle hs
  have hm := Ideal.map_mono (f := f) hn
  unfold J f at hm
  rw [IsLocalization.map_comap P.primeCompl S, IsLocalization.map_comap P.primeCompl S] at hm
  have H := Ideal.comap_mono (f := f) (saturated_powers_strict U n hm)
  rw [hu, show (maximalIdeal S).comap f = P from Localization.AtPrime.comap_maximalIdeal] at H
  exact (not_le_of_gt hqp) H

/-- Cutting a strict two-step interval of primes by one equation
through its upper endpoint leaves a strict intermediate prime. -/
theorem prime_between_after_cut {Q P T : Ideal R} [hq : Q.IsPrime] [hp : P.IsPrime]
    [ht : T.IsPrime] (hqp : Q < P) (hpt : P < T) {x : R} (hx : x ∈ T) :
    ∃ J : Ideal R, J.IsPrime ∧ Q < J ∧ J < T ∧ x ∈ J := by
  by_cases hxq : x ∈ Q
  · exact ⟨P,hp,hqp,hpt,hqp.le hxq⟩
  let S := Localization.AtPrime T
  haveI : IsNoetherianRing S := IsLocalization.isNoetherianRing T.primeCompl S inferInstance
  let f := algebraMap R S
  let e := IsLocalization.AtPrime.orderIsoOfPrime S T
  let q := e.symm ⟨Q,hq,(hqp.trans hpt).le⟩
  let p := e.symm ⟨P,hp,hpt.le⟩
  have eq : q.val.comap f = Q := congrArg Subtype.val (e.apply_symm_apply _)
  have ep : p.val.comap f = P := congrArg Subtype.val (e.apply_symm_apply _)
  have em : (maximalIdeal S).comap f = T := Localization.AtPrime.comap_maximalIdeal
  have hqp' : q.val < p.val := e.symm.strictMono (show (⟨Q,hq,(hqp.trans hpt).le⟩ :
    {J : Ideal R // J.IsPrime ∧ J ≤ T}) < ⟨P,hp,hpt.le⟩ from hqp)
  have hpt' : p.val < maximalIdeal S := by
    refine lt_iff_le_not_le.mpr ⟨le_maximalIdeal p.property.ne_top,fun h => ?_⟩
    have H := Ideal.comap_mono (f := f) h
    rw [ep,em] at H
    exact (not_le_of_gt hpt) H
  haveI := q.property
  haveI := p.property
  by_contra hn
  apply principal_height_local _ _ hqp' hpt' (f x) (show x ∈ (maximalIdeal S).comap f from em.symm ▸ hx)
  intro J hJ hqJ hxJ
  have hJT : J.comap f ≤ T := (Ideal.comap_mono (f := f)
    (le_maximalIdeal hJ.ne_top)).trans_eq em
  have hQJ : Q < J.comap f := lt_of_le_of_ne (eq.ge.trans (Ideal.comap_mono hqJ))
    (fun h => hxq (h.symm ▸ (show x ∈ J.comap f from hxJ)))
  have htJ : T ≤ J.comap f := by
    by_contra h
    exact hn ⟨J.comap f,Ideal.IsPrime.comap f,hQJ,lt_iff_le_not_le.mpr ⟨hJT,h⟩,hxJ⟩
  have H := Ideal.map_mono (f := f) htJ
  unfold f at H
  rw [IsLocalization.map_comap T.primeCompl S, Localization.AtPrime.map_eq_maximalIdeal] at H
  exact H

/-- Starting with a chain strictly below T, move the chain up so
that it ends in T and lies on the hypersurface of x. -/
private theorem raise_chain (s : LTSeries (PrimeSpectrum R)) (T : PrimeSpectrum R)
    (ht : s.last < T) (x : R) (hx : x ∈ T.asIdeal) :
    ∃ p : LTSeries (PrimeSpectrum R), p.length = s.length ∧ s.head ≤ p.head ∧
      x ∈ p.head.asIdeal ∧ p.last = T := by
  by_cases hn : s.length = 0
  · exact ⟨RelSeries.singleton _ T,hn.symm,(LTSeries.head_le_last s).trans ht.le,hx,rfl⟩
  have ha : s.eraseLast.last < s.last := s.eraseLast_last_rel_last hn
  obtain ⟨J,hj,h1,h2,h3⟩ := prime_between_after_cut
    ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr ha)
    ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr ht) hx
  let U : PrimeSpectrum R := ⟨J,hj⟩
  obtain ⟨q,hq,hq',hxq,hl⟩ := raise_chain s.eraseLast U h1 x h3
  have hlt : q.last < T := by rw [hl]; exact h2
  exact ⟨q.snoc T hlt, by rw [RelSeries.snoc_length,hq,RelSeries.eraseLast_length]; omega,
    by rw [RelSeries.head_snoc]; exact hq',by rw [RelSeries.head_snoc]; exact hxq,
    RelSeries.last_snoc _ _ _⟩
termination_by s.length
decreasing_by simp only [RelSeries.eraseLast_length]; omega

/-- A chain ending at the closed point has length at most the number
of equations cutting out that point on the closure of its first member. -/
theorem chain_length_le_equations [IsLocalRing R] (a : Finset R)
    (ha : ∀ x ∈ a, x ∈ maximalIdeal R) (s : LTSeries (PrimeSpectrum R))
    (h : ∀ P : PrimeSpectrum R, s.head ≤ P → (∀ x ∈ a, x ∈ P.asIdeal) →
      maximalIdeal R ≤ P.asIdeal) : s.length ≤ a.card := by
  classical
  induction a using Finset.induction_on generalizing s with
  | empty =>
    by_contra! hne
    have H := h _ le_rfl (by simp)
    have hlt : s.eraseLast.last < s.last := s.eraseLast_last_rel_last (Nat.ne_of_gt (by simpa using hne))
    have hle : s.last ≤ s.head :=
      (le_maximalIdeal s.last.isPrime.ne_top).trans H
    exact (not_le_of_gt hlt) (hle.trans (LTSeries.head_le_last s.eraseLast))
  | @insert x a hx ih =>
    rw [Finset.card_insert_of_not_mem hx]
    by_cases hn : s.length = 0
    · simp [hn]
    let T : PrimeSpectrum R := ⟨maximalIdeal R,inferInstance⟩
    have hlt : s.eraseLast.last < s.last := s.eraseLast_last_rel_last hn
    have ht : s.last ≤ T := le_maximalIdeal s.last.isPrime.ne_top
    obtain ⟨q,hq,hle,hxq,_⟩ := raise_chain s.eraseLast T (hlt.trans_le ht) x
      (ha x (Finset.mem_insert_self _ _))
    have H := ih (fun y hy => ha y (Finset.mem_insert_of_mem hy)) q (by
      intro P hp hP
      apply h P (hle.trans hp)
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hp hxq
      · exact hP y hy)
    rw [hq,RelSeries.eraseLast_length] at H
    omega

/-- The height bound for an ideal of definition in a Noetherian local ring. -/
theorem dimension_le_equations [IsLocalRing R] (a : Finset R)
    (ha : ∀ x ∈ a, x ∈ maximalIdeal R)
    (h : maximalIdeal R ≤ (Ideal.span (a : Set R)).radical) :
    ringKrullDim R ≤ a.card := by
  unfold ringKrullDim Order.krullDim
  apply iSup_le
  intro s
  have H := chain_length_le_equations a ha s (fun P _ hP => by
    have h' := Ideal.radical_mono (Ideal.span_le.mpr (show (a : Set R) ⊆ P.asIdeal from
      fun _ hy => hP _ hy))
    rw [P.isPrime.radical] at h'
    exact h.trans h')
  exact_mod_cast H

end
end OrbifoldMordell
