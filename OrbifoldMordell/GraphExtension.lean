import OrbifoldMordell.IntersectionGrowth

namespace OrbifoldMordell

universe u

section
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

theorem PreservesColons.comp {f : R →+* S} {g : S →+* T}
    (hf : PreservesColons f) (hg : PreservesColons g) : PreservesColons (g.comp f) := by
  intro I a
  rw [← Ideal.map_map, hf, hg, Ideal.map_map,RingHom.comp_apply]

/-- At a prime of S, assume every prime contained in its contraction
extends to a prime with the same contraction. -/
def ExtendsPrimesBelow (f : R →+* S) (P : Ideal S) : Prop :=
  ∀ Q : Ideal R, Q.IsPrime → Q ≤ P.comap f →
    (Q.map f).IsPrime ∧ (Q.map f).comap f = Q

theorem minimal_comap_of_extends {f : R →+* S} {I : Ideal R} {P : Ideal S}
    (h : ExtendsPrimesBelow f P) (hp : P ∈ (I.map f).minimalPrimes) :
    P.comap f ∈ I.minimalPrimes := by
  haveI := hp.1.1
  refine ⟨⟨Ideal.comap_isPrime _ _,Ideal.map_le_iff_le_comap.mp hp.1.2⟩,?_⟩
  rintro Q ⟨hq,hi⟩ hq'
  obtain ⟨hQ,he⟩ := h Q hq hq'
  have hle := hp.2 ⟨hQ,Ideal.map_mono hi⟩ (Ideal.map_le_iff_le_comap.mpr hq')
  exact (Ideal.comap_mono hle).trans he.le

/-- Under polynomial extension or localization, the length of the
generic local ring stays unchanged at a minimal prime above it. -/
theorem colengthAt_extension [IsNoetherianRing R] (f : R →+* S) (hf : PreservesColons f)
    (I : Ideal R) (P : Ideal S) [P.IsPrime] (h : ExtendsPrimesBelow f P)
    (hp : P ∈ (I.map f).minimalPrimes) :
    colengthAt P (I.map f) = colengthAt (P.comap f) I := by
  obtain ⟨ps,H⟩ := exists_primeFiltration I
  have hmin := minimal_comap_of_extends h hp
  have H' := H.colength_map _ (hf.comp (localization_preservesColons P.primeCompl
    (Localization.AtPrime P)))
  simp_rw [← Ideal.map_map] at H'
  have H'' := H.colength_map _ (localization_preservesColons (P.comap f).primeCompl
    (Localization.AtPrime (P.comap f)))
  change colengthAt P (I.map f) = (ps.map (fun Q => colengthAt P (Q.map f))).sum at H'
  change colengthAt (P.comap f) I = (ps.map (colengthAt (P.comap f))).sum at H''
  rw [H',H'']
  congr 1
  apply List.map_congr_left
  intro Q hQ
  by_cases hle : Q ≤ P.comap f
  · have hq := H.mem hQ
    have H₁ := le_antisymm hle (hmin.2 hq hle)
    have H₂ := le_antisymm (Ideal.map_le_iff_le_comap.mpr hle)
      (hp.2 ⟨(h _ hq.1 hle).1,Ideal.map_mono hq.2⟩ (Ideal.map_le_iff_le_comap.mpr hle))
    rw [H₂,H₁,colengthAt_self,colengthAt_self]
  · rw [colengthAt_zero (fun he => hle (Ideal.map_le_iff_le_comap.mp he)),colengthAt_zero hle]

theorem GenericLengthsIn.extend [IsNoetherianRing R] {I : Ideal R} {D : AddSubmonoid ℕ}
    (hD : GenericLengthsIn I D) (f : R →+* S) (hf : PreservesColons f)
    (h : ∀ P : Ideal S, P.IsPrime → ExtendsPrimesBelow f P) :
    GenericLengthsIn (I.map f) D := by
  intro P hp hP
  rw [colengthAt_extension f hf I P (h P hp) hP]
  exact hD _ (minimal_comap_of_extends (h P hp) hP)

theorem GenericLengthsIn.localize [IsNoetherianRing R] {I : Ideal R} {D : AddSubmonoid ℕ}
    (hD : GenericLengthsIn I D) (M : Submonoid R) (S : Type u) [CommRing S]
    [Algebra R S] [IsLocalization M S] : GenericLengthsIn (I.map (algebraMap R S)) D := by
  apply hD.extend _ (localization_preservesColons M S)
  intro P hp Q hq hle
  have hd := (IsLocalization.map_algebraMap_ne_top_iff_disjoint M S Q).mp
    (ne_top_of_le_ne_top hp.ne_top (Ideal.map_le_iff_le_comap.mpr hle))
  exact ⟨IsLocalization.isPrime_of_isPrime_disjoint M S Q hq hd,
    IsLocalization.comap_map_of_isPrime_disjoint M S Q hq hd⟩

open Polynomial

theorem comap_polynomial_extension (I : Ideal R) : (I.map C).comap C = I := by
  refine le_antisymm ?_ Ideal.le_comap_map
  intro x hx
  rw [Ideal.mem_comap,Ideal.mem_map_C_iff] at hx
  simpa using hx 0

theorem polynomial_preservesColons (R : Type u) [CommRing R] :
    PreservesColons (C : R →+* R[X]) := by
  intro I a
  ext p
  simp only [Ideal.mem_map_C_iff,Ideal.mem_colon_singleton,coeff_mul_C]

theorem GenericLengthsIn.polynomial [IsNoetherianRing R] {I : Ideal R} {D : AddSubmonoid ℕ}
    (hD : GenericLengthsIn I D) : GenericLengthsIn (I.map C) D := by
  apply hD.extend _ (polynomial_preservesColons R)
  exact fun _ _ Q hq _ => ⟨Ideal.isPrime_map_C_of_isPrime hq,comap_polynomial_extension Q⟩

end
end OrbifoldMordell
