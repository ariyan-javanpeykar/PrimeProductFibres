import OrbifoldMordell.RegularAscent

namespace OrbifoldMordell

universe u

open IsLocalRing
variable (K : Type u) [Field K] [CharZero K] {R : Type u} [CommRing R] [Algebra K R]

/-- At a prime containing x and the previously chosen parameters, a
derivation transverse to x produces a strictly smaller prime still
containing those earlier parameters. -/
theorem taylor_prime_step {P : PrimeSpectrum R} {x : R} (hx : x ∈ P.asIdeal)
    (D : Derivation K R R) (hd : D x = 1) :
    ∃ Q : PrimeSpectrum R, Q < P ∧ ∀ z ∈ P.asIdeal, D z = 0 → z ∈ Q.asIdeal := by
  let k := FractionRing (R ⧸ P.asIdeal)
  let a := algebraMap (R ⧸ P.asIdeal) k
  let φ := a.comp (Ideal.Quotient.mk P.asIdeal)
  letI : Algebra K k := (φ.comp (algebraMap K R)).toAlgebra
  haveI : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  obtain ⟨E,hc,he,_⟩ := taylor_expansion φ D
  have hφ (z : R) : φ z = 0 ↔ z ∈ P.asIdeal := by
    exact (map_eq_zero_iff a (IsFractionRing.injective _ k)).trans Ideal.Quotient.eq_zero_iff_mem
  refine ⟨⟨RingHom.ker E,RingHom.ker_isPrime E⟩,?_,?_⟩
  · apply lt_of_le_of_ne
    · intro z hz
      exact (hφ z).mp (by rw [← hc,show E z = 0 from hz,map_zero])
    · intro h
      have H := he x
      have hle : P.asIdeal ≤ RingHom.ker E := (congrArg PrimeSpectrum.asIdeal h.symm).le
      have hx' : x ∈ RingHom.ker E := hle hx
      rw [show E x = 0 from hx',hd,map_one,map_zero] at H
      exact zero_ne_one H
  · intro z hz h
    change E z = 0
    apply PowerSeries.derivative.ext
    · rw [he,h,map_zero,map_zero]
    · rw [hc,(hφ z).mpr hz,map_zero]

variable [IsLocalRing R]

/-- Derivations detect every tangent direction left after fixing
the parameters in s. -/
def DetectsDirections (s : Finset R) : Prop :=
  ∀ y ∈ maximalIdeal R, y ∉ Ideal.span (s : Set R) ⊔ maximalIdeal R ^ 2 →
    ∃ D : Derivation K R R, D y = 1 ∧ ∀ z ∈ s, D z = 0

omit [CharZero K] in
omit [IsLocalRing R] in
private theorem normalized_derivative {s : Finset R} {x : R} (D : Derivation K R R)
    (h : IsUnit (D x)) (hs : ∀ z ∈ s, D z = 0) :
    ∃ E : Derivation K R R, E x = 1 ∧ ∀ z ∈ s, E z = 0 := by
  obtain ⟨v,hv⟩ := h.exists_left_inv
  exact ⟨v • D,by rw [Derivation.smul_apply,smul_eq_mul,hv],
    fun z hz => by rw [Derivation.smul_apply,hs z hz,smul_zero]⟩

omit [CharZero K] in
theorem detect_insert [DecidableEq R] {s : Finset R} (h : DetectsDirections K s)
    {x : R} (hx : x ∈ maximalIdeal R) (D : Derivation K R R)
    (hd : D x = 1) (hs : ∀ z ∈ s, D z = 0) : DetectsDirections K (insert x s) := by
  intro y hy hn
  let z := y - D y * x
  have hz : z ∈ maximalIdeal R := (maximalIdeal R).sub_mem hy ((maximalIdeal R).mul_mem_left _ hx)
  have hz' : z ∉ Ideal.span (s : Set R) ⊔ maximalIdeal R ^ 2 := by
    intro ht
    apply hn
    rw [Finset.coe_insert,Ideal.span_insert,sup_assoc]
    have hm : D y * x ∈ Ideal.span {x} := Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
    have H := Submodule.add_mem_sup hm ht
    rwa [show D y * x + z = y by unfold z; abel] at H
  obtain ⟨E,he,hes⟩ := h z hz hz'
  let G := E - (E x) • D
  have hG : IsUnit (G y) := by
    apply not_mem_maximalIdeal.mp
    intro hg
    have H : G y - x * E (D y) = 1 := by
      rw [← he]
      simp only [G,z,Derivation.sub_apply,Derivation.smul_apply,map_sub,Derivation.leibniz,smul_eq_mul]
      ring
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr
      (H ▸ (maximalIdeal R).sub_mem hg ((maximalIdeal R).mul_mem_right _ hx)))
  apply normalized_derivative K G hG
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · simp [G,hd]
  · simp [G,hes a ha,hs a ha]

variable [IsNoetherianRing R]

/-- A partial choice of parameters admitting transverse derivations
leaves room for a chain of primes of the complementary length. -/
theorem derivative_chain (n : ℕ) (s : Finset R)
    (hs : ∀ z ∈ s, z ∈ maximalIdeal R)
    (hn : s.card + n ≤ (maximalIdeal R).spanFinrank)
    (h : DetectsDirections K s) :
    ∃ P : PrimeSpectrum R, n ≤ Order.coheight P ∧ ∀ z ∈ s, z ∈ P.asIdeal := by
  classical
  induction n generalizing s with
  | zero => exact ⟨closedPoint R,zero_le _,hs⟩
  | succ n ih =>
    have H : ¬ maximalIdeal R ≤ Ideal.span (s : Set R) ⊔ maximalIdeal R ^ 2 := by
      intro hh
      rw [sq] at hh
      have he : maximalIdeal R = Ideal.span (s : Set R) := le_antisymm
        (Submodule.le_of_le_smul_of_le_jacobson_bot
          (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson ⊥) hh)
        (Ideal.span_le.mpr (fun z hz => hs z hz))
      have hc : (Ideal.span (s : Set R)).spanFinrank ≤ s.card := by
        simpa using Submodule.spanFinrank_span_le_ncard_of_finite (R := R) s.finite_toSet
      rw [← he] at hc
      omega
    obtain ⟨x,hx,hx'⟩ := SetLike.not_le_iff_exists.mp H
    obtain ⟨D,hd,hD⟩ := h x hx hx'
    have hm : ∀ z ∈ insert x s, z ∈ maximalIdeal R := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · exact hs z hz
    have hc : (insert x s).card + n ≤ (maximalIdeal R).spanFinrank := by
      have := Finset.card_insert_le x s
      omega
    obtain ⟨P,hP,hps⟩ := ih _ hm hc (detect_insert K h hx D hd hD)
    obtain ⟨Q,hQ,hqs⟩ := taylor_prime_step K (hps _ (Finset.mem_insert_self _ _)) D hd
    refine ⟨Q,?_,fun z hz => hqs z (hps z (Finset.mem_insert_of_mem hz)) (hD z hz)⟩
    rw [Nat.cast_succ]
    exact (add_le_add hP le_rfl).trans (Order.coheight_add_one_le hQ)

/-- The regularity criterion for local rings with projective
differentials in characteristic zero. -/
theorem regular_of_projective_differentials [Module.Projective R (KaehlerDifferential K R)] :
    ringKrullDim R = (maximalIdeal R).spanFinrank := by
  apply le_antisymm
  · exact dimension_le_spanFinrank R
  · have H : DetectsDirections K (∅ : Finset R) := by
      intro y hy hn
      obtain ⟨D,hD⟩ := derivative_unit K y hy (fun h => hn (Submodule.mem_sup_right h))
      exact normalized_derivative K D hD (by simp)
    obtain ⟨P,hP,_⟩ := derivative_chain K (maximalIdeal R).spanFinrank ∅
      (by simp) (by simp) H
    exact le_trans (by exact_mod_cast hP : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) ≤
      ↑(Order.coheight P)) (Order.coheight_le_krullDim P)

end OrbifoldMordell
