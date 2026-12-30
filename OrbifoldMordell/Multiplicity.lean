import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic

/-! Arithmetic of the degrees and component multiplicities in §2. -/
namespace OrbifoldMordell

/-- A nonnegative integral combination, listing a generator once per occurrence. -/
def DegreeSum (A : Finset ℕ) (e : ℕ) : Prop :=
  ∃ l : List ℕ, (∀ a ∈ l, a ∈ A) ∧ l.sum = e

private theorem le_list_sum {a : ℕ} {l : List ℕ} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | ha
    · simp
    · simp only [List.sum_cons]; exact (ih ha).trans (Nat.le_add_left _ _)

/-- Arithmetic step of Lemma 2.1, with the two geometric inputs visible. -/
theorem degree_min_and_divisors (A : Finset ℕ) (hA : A.Nonempty) (D : Set ℕ)
    (realized : ∀ a ∈ A, a ∈ D)
    (decompose : ∀ e ∈ D, 0 < e ∧ DegreeSum A e) :
    IsLeast D (A.min' hA) ∧ (∀ n, n ∣ A.gcd id ↔ ∀ e ∈ D, n ∣ e) := by
  constructor
  · refine ⟨realized _ (A.min'_mem hA), ?_⟩
    intro e he
    obtain ⟨hp, l, hl, rfl⟩ := decompose e he
    cases l with
    | nil => simp at hp
    | cons a l =>
      exact (A.min'_le a (hl _ List.mem_cons_self)).trans (le_list_sum List.mem_cons_self)
  · intro n
    rw [Finset.dvd_gcd_iff]
    constructor
    · intro h e he
      obtain ⟨_, l, hl, rfl⟩ := decompose e he
      exact List.dvd_sum (fun a ha => h a (hl a ha))
    · exact fun h a ha => h a (realized a ha)

/-- The extra step in Remark 2.3 that forces q itself to occur. -/
theorem component_of_degree_sum {A : Finset ℕ} {p q : ℕ}
    (hpq : ¬ p ∣ q) (hA : ∀ a ∈ A, 0 < a ∧ (p ∣ a ∨ q ∣ a))
    (h : DegreeSum A q) : q ∈ A := by
  classical
  obtain ⟨l, hl, hsum⟩ := h
  obtain ⟨a, ha, hp⟩ : ∃ a ∈ l, ¬p ∣ a := by
    by_contra! h
    exact hpq (hsum ▸ List.dvd_sum h)
  obtain ⟨hpos, hdiv⟩ := hA _ (hl _ ha)
  have heq := Nat.le_antisymm (hsum ▸ le_list_sum ha) (Nat.le_of_dvd hpos (hdiv.resolve_left hp))
  exact heq ▸ hl _ ha

/-- The arithmetic spectrum of d=pq. -/
theorem gcd_prime_product {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) :
    1 < e.gcd (p*q) ↔ p ∣ e ∨ q ∣ e := by
  have pos := Nat.gcd_pos_of_pos_right e (Nat.mul_pos hp.pos hq.pos)
  have h : e.Coprime (p*q) ↔ ¬p ∣ e ∧ ¬q ∣ e := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_comm (m := p) (n := e), Nat.coprime_comm (m := q) (n := e),
      hp.coprime_iff_not_dvd, hq.coprime_iff_not_dvd]
  change e.gcd (p*q) = 1 ↔ _ at h
  by_cases a : p ∣ e <;> by_cases b : q ∣ e <;> simp_all <;> omega

/-- At the marked points n(q−p) introduces no factor of pq. -/
theorem marked_order_spectrum {p q e n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hn : n.Coprime (p*q)) :
    1 < (e * (n * (q-p))).gcd (p*q) ↔ p ∣ e ∨ q ∣ e := by
  have hcop := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hdiffp := (Nat.coprime_sub_self_right hpq.le).mpr hcop
  have hdiffq := (Nat.coprime_self_sub_left hpq.le).mpr hcop
  have hnp := (Nat.coprime_mul_iff_right.mp hn).1.symm
  have hnq := (Nat.coprime_mul_iff_right.mp hn).2.symm
  simp only [gcd_prime_product hp hq, hp.dvd_mul, hq.dvd_mul,
    hp.coprime_iff_not_dvd.mp hnp, hq.coprime_iff_not_dvd.mp hnq,
    hp.coprime_iff_not_dvd.mp hdiffp, hq.coprime_iff_not_dvd.mp hdiffq.symm, or_false]

theorem least_prime_degree {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    IsLeast {e : ℕ | 0 < e ∧ (p ∣ e ∨ q ∣ e)} p := by
  refine ⟨⟨hp, Or.inl dvd_rfl⟩, ?_⟩
  rintro e ⟨he, h | h⟩
  · exact Nat.le_of_dvd he h
  · exact hpq.trans (Nat.le_of_dvd he h)

/-- The primes needed in the proof of A can be chosen for any finite support. -/
theorem exists_pair_of_primes (M : Finset ℕ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ ∀ m ∈ M, m ≤ p := by
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (M.sup id)
  obtain ⟨q, hq, hq'⟩ := Nat.exists_infinite_primes (p+1)
  exact ⟨p, q, hp', hq', hq, fun _ hm => (Finset.le_sup (f := id) hm).trans hp⟩

/-- The arithmetic conclusion of Remark 2.3 once the two multisection
facts are available. The arguments A and realized refer to multiplicities,
and decompose is the independent geometric input for local degrees. -/
theorem prime_components_of_spectrum {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (A : Finset ℕ) (hA : A.Nonempty)
    (realized : ∀ a ∈ A, 0 < a ∧ (p ∣ a ∨ q ∣ a))
    (decompose : ∀ e, 0 < e → (p ∣ e ∨ q ∣ e) → DegreeSum A e) :
    A.min' hA = p ∧ q ∈ A ∧ A.gcd id = 1 := by
  let D := {e : ℕ | 0 < e ∧ (p ∣ e ∨ q ∣ e)}
  have H := degree_min_and_divisors A hA D realized
    (fun e he => ⟨he.1, decompose e he.1 he.2⟩)
  have eq := H.1.unique (least_prime_degree hp.pos hpq.le)
  have hcop := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hdvd := (H.2 (A.gcd id)).mp dvd_rfl
  have hpD : p ∈ D := ⟨hp.pos, Or.inl dvd_rfl⟩
  have hqD : q ∈ D := ⟨hq.pos, Or.inr dvd_rfl⟩
  have hqmem := component_of_degree_sum (hp.coprime_iff_not_dvd.mp hcop) realized
    (decompose q hq.pos (Or.inr dvd_rfl))
  exact ⟨eq, hqmem, Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd (hdvd _ hpD) (hdvd _ hqD))⟩

/-- There are arbitrarily large candidate pole bounds prime to d. -/
theorem exists_large_coprime (N d : ℕ) (hd : 0 < d) :
    ∃ n, N ≤ n ∧ n.Coprime d := by
  refine ⟨N*d+1, by nlinarith, ?_⟩
  simp [Nat.add_comm, Nat.coprime_add_mul_left_left]

end OrbifoldMordell
