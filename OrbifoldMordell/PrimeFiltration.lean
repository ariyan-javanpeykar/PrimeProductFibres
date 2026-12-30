import OrbifoldMordell.RegularSections

namespace OrbifoldMordell

universe u

section Lengths
variable {R : Type u} [CommRing R]

/-- Adjoining a single equation and taking the corresponding ideal
quotient split colength additively, including infinite lengths. -/
theorem colength_split (I : Ideal R) (a : R) :
    Order.coheight I = Order.coheight (I.colon (Ideal.span {a})) +
      Order.coheight (I ⊔ Ideal.span {a}) := by
  let P := I.colon (Ideal.span {a})
  let J := I ⊔ Ideal.span {a}
  let l := LinearMap.mulRight R a
  let f := P.mapQ I l (fun z hz => Ideal.mem_colon_singleton.mp hz)
  let g := I.mapQ J LinearMap.id (show I ≤ J from le_sup_left)
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero P).mpr
      (Ideal.mem_colon_singleton.mpr ((Submodule.Quotient.mk_eq_zero I).mp hx))
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk a,rfl⟩
  have he : Function.Exact f g := by
    intro x
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change (Submodule.Quotient.mk x : R ⧸ J) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hx
      obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hz
      refine ⟨Submodule.Quotient.mk b,?_⟩
      change (Ideal.Quotient.mk I) (b*a) = (Ideal.Quotient.mk I) (y+a*b)
      rw [mul_comm b,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hy,zero_add]
    · rintro ⟨z,hz⟩
      obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ z
      have hb : b*a-x ∈ I := Ideal.Quotient.eq.mp hz
      have H : b*a ∈ J := Submodule.mem_sup_right
        (Ideal.mem_span_singleton.mpr (dvd_mul_left _ _))
      simpa using J.sub_mem H ((show I ≤ J from le_sup_left) hb)
  simpa only [Module.length_quotient] using Module.length_eq_add_of_exact f g hi hg he

/-- Choose a nonzero cyclic submodule of R/I with prime annihilator
by maximizing the annihilator among elements outside I. -/
theorem prime_colon_witness [IsNoetherianRing R] (I : Ideal R) (hne : I ≠ ⊤) :
    ∃ a : R, a ∉ I ∧ (I.colon (Ideal.span {a})).IsPrime := by
  let S : Set (Ideal R) := {P | ∃ a ∉ I, I.colon (Ideal.span {a}) = P}
  have hs : S.Nonempty := ⟨_,1,fun h => hne ((Ideal.eq_top_iff_one _).mpr h),rfl⟩
  obtain ⟨P,⟨a,ha,rfl⟩,hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) S hs
  refine ⟨a,ha,?_,?_⟩
  · intro he
    have H := Ideal.mem_colon_singleton.mp ((Ideal.eq_top_iff_one _).mp he)
    exact ha (by simpa using H)
  intro x y hxy
  by_cases hy : y*a ∈ I
  · exact Or.inr (Ideal.mem_colon_singleton.mpr hy)
  left
  have H : I.colon (Ideal.span {a}) ≤ I.colon (Ideal.span {y*a}) := by
    intro b hb
    rw [Ideal.mem_colon_singleton,mul_left_comm]
    exact I.mul_mem_left y (Ideal.mem_colon_singleton.mp hb)
  have he := H.eq_or_lt.resolve_right (hmax _ ⟨y*a,hy,rfl⟩)
  rw [he,Ideal.mem_colon_singleton,← mul_assoc]
  exact Ideal.mem_colon_singleton.mp hxy

/-- A finite filtration by cyclic factors R/P. The list records
a prime for each successive factor, including repetitions. -/
inductive PrimeFiltration : Ideal R → List (Ideal R) → Prop
  | top : PrimeFiltration ⊤ []
  | step {I : Ideal R} (a : R) (hp : (I.colon (Ideal.span {a})).IsPrime)
      {ps : List (Ideal R)} (tail : PrimeFiltration (I ⊔ Ideal.span {a}) ps) :
      PrimeFiltration I (I.colon (Ideal.span {a}) :: ps)

theorem exists_primeFiltration [IsNoetherianRing R] (I : Ideal R) :
    ∃ ps, PrimeFiltration I ps := by
  induction I using (isNoetherian_iff.mp (inferInstance : IsNoetherian R R)).induction with
  | h I ih =>
    by_cases h : I = ⊤
    · exact ⟨[],h.symm ▸ PrimeFiltration.top⟩
    obtain ⟨a,ha,hp⟩ := prime_colon_witness I h
    have hlt : I < I ⊔ Ideal.span {a} := lt_iff_le_not_le.mpr
      ⟨le_sup_left,fun H => ha ((Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans H))⟩
    obtain ⟨ps,hs⟩ := ih _ hlt
    exact ⟨_,PrimeFiltration.step a hp hs⟩

theorem PrimeFiltration.mem {I : Ideal R} {ps : List (Ideal R)} (h : PrimeFiltration I ps)
    {P : Ideal R} (hP : P ∈ ps) : P.IsPrime ∧ I ≤ P := by
  induction h with
  | top => simp at hP
  | @step J a hp qs _ ih =>
    rcases List.mem_cons.mp hP with rfl | hP
    · exact ⟨hp,fun z hz => Ideal.mem_colon_singleton.mpr (J.mul_mem_right _ hz)⟩
    · exact ⟨(ih hP).1,le_sup_left.trans (ih hP).2⟩

end Lengths

section Localization
variable {R S : Type u} [CommRing R] [CommRing S]

/-- Compatibility needed for transporting a cyclic filtration. -/
def PreservesColons (f : R →+* S) : Prop :=
  ∀ (I : Ideal R) (a : R), (I.colon (Ideal.span {a})).map f =
    (I.map f).colon (Ideal.span {f a})

theorem localization_preservesColons (M : Submonoid R) (S : Type u) [CommRing S]
    [Algebra R S] [IsLocalization M S] : PreservesColons (algebraMap R S) := by
  intro I a
  let f := algebraMap R S
  have inj : Function.Injective (Ideal.comap f) :=
    Function.LeftInverse.injective (IsLocalization.map_comap M S)
  apply inj
  ext x
  unfold f
  rw [Ideal.mem_comap,Ideal.mem_comap,Ideal.mem_colon_singleton,← map_mul,
    IsLocalization.algebraMap_mem_map_algebraMap_iff M,
    IsLocalization.algebraMap_mem_map_algebraMap_iff M]
  simp only [Ideal.mem_colon_singleton,mul_assoc]

theorem colength_split_map (f : R →+* S) (hf : PreservesColons f)
    (I : Ideal R) (a : R) :
    Order.coheight (I.map f) = Order.coheight ((I.colon (Ideal.span {a})).map f) +
      Order.coheight ((I ⊔ Ideal.span {a}).map f) := by
  rw [hf I a,Ideal.map_sup,Ideal.map_span,Set.image_singleton]
  exact colength_split _ _

theorem PrimeFiltration.colength_map (f : R →+* S) (hf : PreservesColons f)
    {I : Ideal R} {ps : List (Ideal R)} (h : PrimeFiltration I ps) :
    Order.coheight (I.map f) = (ps.map (fun J => Order.coheight (J.map f))).sum := by
  induction h with
  | top => rw [Ideal.map_top,Order.coheight_top];rfl
  | @step J a hp qs _ ih =>
    rw [colength_split_map f hf J a,ih,List.map_cons,List.sum_cons]

/-- Length of the local ring after quotienting by the extension of I
at P. It may be infinite if the prime is not minimal. -/
noncomputable def colengthAt (P : Ideal R) [P.IsPrime] (I : Ideal R) : ℕ∞ :=
  Order.coheight (I.map (algebraMap R (Localization.AtPrime P)))

theorem colengthAt_anti (P : Ideal R) [P.IsPrime] : Antitone (colengthAt P) :=
  fun _ _ h => Order.coheight_anti (Ideal.map_mono h)

theorem colengthAt_zero {P I : Ideal R} [P.IsPrime] (h : ¬ I ≤ P) : colengthAt P I = 0 := by
  obtain ⟨x,hx,hx'⟩ := SetLike.not_le_iff_exists.mp h
  let S := Localization.AtPrime P
  have hu : IsUnit (algebraMap R S x) := IsLocalization.map_units S (⟨x,hx'⟩ : P.primeCompl)
  have he := (I.map (algebraMap R S)).eq_top_of_isUnit_mem (Ideal.mem_map_of_mem _ hx) hu
  unfold colengthAt
  rw [he,Order.coheight_top]

theorem colengthAt_self (P : Ideal R) [P.IsPrime] : colengthAt P P = 1 := by
  let S := Localization.AtPrime P
  unfold colengthAt
  rw [Localization.AtPrime.map_eq_maximalIdeal]
  have h := (IsLocalRing.maximalIdeal.isMaximal S).out
  apply le_antisymm
  · rw [← Nat.cast_one (R := ENat)]
    apply Order.coheight_le_coe_iff.mpr
    intro J hj
    rw [h.2 J hj,Order.coheight_top]
    simp
  · have H := Order.coheight_add_one_le (show IsLocalRing.maximalIdeal S < (⊤ : Ideal S) from
      lt_top_iff_ne_top.mpr h.1)
    rw [Order.coheight_top,zero_add] at H
    exact H

open scoped Classical in
/-- Each minimal prime occurs exactly as many times in a prime
filtration as the length of the localized quotient. -/
theorem PrimeFiltration.count_eq_colengthAt {I : Ideal R} {ps : List (Ideal R)}
    (h : PrimeFiltration I ps) (P : Ideal R) [P.IsPrime] (hp : P ∈ I.minimalPrimes) :
    colengthAt P I = ps.count P := by
  have H := h.colength_map _ (localization_preservesColons P.primeCompl (Localization.AtPrime P))
  change colengthAt P I = (ps.map (colengthAt P)).sum at H
  rw [H]
  have he : ∀ Q ∈ ps, colengthAt P Q = if Q = P then 1 else 0 := by
    intro Q hQ
    split_ifs with heq
    · subst Q
      exact colengthAt_self _
    · exact colengthAt_zero (fun hle => heq (le_antisymm hle (hp.2 (h.mem hQ) hle)))
  rw [List.map_congr_left he]
  clear he H h
  induction ps with
  | nil => simp
  | cons a ps ih =>
    rw [List.map_cons,List.sum_cons,ih,List.count_cons]
    by_cases h : a = P
    · simp [h,add_comm]
    · simp [h]

end Localization

open scoped Classical in
theorem finite_colengthAt_minimal {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I P : Ideal R) [P.IsPrime] (hp : P ∈ I.minimalPrimes) :
    colengthAt P I ≠ ⊤ := by
  obtain ⟨ps,hp'⟩ := exists_primeFiltration I
  rw [hp'.count_eq_colengthAt P hp]
  exact ENat.coe_ne_top _

/-- Identify the order-theoretic colength with the length of the
actual quotient over itself, using the correspondence of ideals. -/
theorem length_of_surjection {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) :
    Module.length S S = Order.coheight (RingHom.ker f) := by
  apply WithBot.coe_injective
  rw [Module.coe_length]
  change Order.krullDim (Ideal S) = _
  rw [Order.krullDim_eq_of_orderIso (Ideal.relIsoOfSurjective f hf)]
  change Order.krullDim (Set.Ici (Ideal.comap f ⊥)) = _
  rw [← RingHom.ker_eq_comap_bot, ← Order.coheight_eq_krullDim_Ici]

end OrbifoldMordell
