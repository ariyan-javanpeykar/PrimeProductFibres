import OrbifoldMordell.ModelConsequences

universe u

namespace OrbifoldMordell

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- Among finitely many projective coordinates over the fraction
field of a valuation ring, some nonzero coordinate divides them all. -/
theorem valuation_normalize (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R]
    {L : Type u} [Field L] [Algebra R L] [IsFractionRing R L]
    {ι : Type} [Fintype ι] (x : ι → L) (i : ι) (hi : x i ≠ 0) :
    ∃ j : ι, x j ≠ 0 ∧ ∀ l, ∃ a : R, algebraMap R L a * x j = x l := by
  classical
  have H (s : Finset ι) : ∃ j : ι, x j ≠ 0 ∧ ∀ l ∈ s, ∃ a : R, algebraMap R L a * x j = x l := by
    induction s using Finset.induction_on with
    | empty => exact ⟨i,hi,by simp⟩
    | @insert l s _ ih =>
      obtain ⟨j,hj,h⟩ := ih
      rcases ValuationRing.isInteger_or_isInteger R (x l / x j) with ⟨a,ha⟩ | ⟨a,ha⟩
      · refine ⟨j,hj,?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨a,(eq_div_iff hj).mp ha⟩
        · exact h z hz
      · by_cases hl : x l = 0
        · refine ⟨j,hj,?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact ⟨0,by rw [hl,map_zero,zero_mul]⟩
          · exact h z hz
        · rw [inv_div,eq_div_iff hl] at ha
          refine ⟨l,hl,?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact ⟨1,by rw [map_one,one_mul]⟩
          obtain ⟨b,hb⟩ := h z hz
          exact ⟨b*a,by rw [map_mul,mul_assoc,ha,hb]⟩
  obtain ⟨j,hj,h⟩ := H Finset.univ
  exact ⟨j,hj,fun l => h l (Finset.mem_univ l)⟩

namespace ChartTest
open MvPolynomial
open scoped AlgebraicGeometry
variable {F : Type u} [Field F] {r : ℕ} {T : Scheme.{u}}

/-- Normalized homogeneous coordinates over a test scheme define a
map to the corresponding affine chart of projective space. -/
theorem projective_coord_exists (p : T ⟶ Spec (.of F)) (i : Fin (r+1))
    (x : Fin (r+1) → Γ(T,⊤)) (hi : x i = 1) :
    ∃ (f : T ⟶ projectiveSpace F r) (hf : InChart f i),
      f ≫ projectiveSpaceMap F r = p ∧ ∀ j, coord f i hf j = x j := by
  let a := (scalars p).hom
  let φ : MvPolynomial {j : Fin (r+1) // j ≠ i} F →+* Γ(T,⊤) := eval₂Hom a (fun j => x j.val)
  have hc (z : F) : φ (C z) = a z := eval₂Hom_C _ _ _
  have hv (j : {j : Fin (r+1) // j ≠ i}) : φ (X j) = x j.val := eval₂Hom_X' _ _ _
  let ψ := CommRingCat.ofHom (φ.comp (projectiveChartSections F i).toRingHom)
  obtain ⟨f,hf,H⟩ := chart_exists (affineOpen F i).2 ψ
  have he : readChart f i hf = φ := by
    apply RingHom.ext
    intro P
    obtain ⟨s,rfl⟩ := (projectiveChartSections F i).surjective P
    rw [readChart_apply,H]
    rfl
  refine ⟨f,hf,?_,?_⟩
  · have hs : scalars (f ≫ projectiveSpaceMap F r) = scalars p := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      have h := readChart_C f i hf c
      rw [he,hc] at h
      exact h.symm
    exact (scalars_recover _).symm.trans (by rw [hs,scalars_recover])
  · intro j
    by_cases h : j = i
    · subst j; rw [coord_self,hi]
    exact (readChart_X f i hf ⟨j,h⟩).symm.trans (by rw [he,hv])

theorem field_in_chart {L : Type u} [Field L] (f : Spec (.of L) ⟶ projectiveSpace F r) :
    ∃ i : Fin (r+1), InChart f i := by
  let x := f.base (IsLocalRing.closedPoint L)
  have hx : x ∈ ⨆ j : Fin (r+1), variableOpen F j := by
    rw [show (⨆ j : Fin (r+1), variableOpen F j) = ⊤ from projectiveChart_cover F _]
    trivial
  obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  refine ⟨j,?_⟩
  intro z _
  rw [Subsingleton.elim (α := PrimeSpectrum L) z (IsLocalRing.closedPoint L)]
  exact hj

/-- A field-valued point extends across any valuation ring compatible
with its map to the ground field. -/
theorem projective_lift {R L : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field L] [Algebra R L] [IsFractionRing R L]
    (f : Spec (.of L) ⟶ projectiveSpace F r) (p : Spec (.of R) ⟶ Spec (.of F))
    (he : f ≫ projectiveSpaceMap F r = Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ p) :
    ∃ g : Spec (.of R) ⟶ projectiveSpace F r,
      Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ g = f ∧ g ≫ projectiveSpaceMap F r = p := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap R L))
  let E := (Scheme.ΓSpecIso (.of L)).commRingCatIsoToRingEquiv
  let D := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  obtain ⟨i,hi⟩ := field_in_chart f
  let x := fun l => E (coord f i hi l)
  have hx : x i ≠ 0 := by simp [x,coord_self]
  obtain ⟨j,hj,h⟩ := valuation_normalize R x i hx
  have hj' : InChart f j := coord_inChart f i j hi
    (by simpa only [x,RingEquiv.symm_apply_apply] using (isUnit_iff_ne_zero.mpr hj).map E.symm)
  choose a ha using h
  have ha1 : a j = 1 := by
    apply IsFractionRing.injective R L
    rw [map_one]
    exact mul_right_cancel₀ hj ((ha j).trans (one_mul _).symm)
  have ha' (l) : algebraMap R L (a l) = E (coord f j hj' l) := by
    apply mul_right_cancel₀ hj
    rw [ha,mul_comm]
    unfold x
    rw [← map_mul,← coord_change]
  obtain ⟨g,hg,hp,hc⟩ := projective_coord_exists p j (fun l => D.symm (a l))
    (by change D.symm (a j) = 1;rw [ha1,map_one])
  have hg' : InChart (b ≫ g) j := fun z _ => hg (show b.base z ∈ (⊤ : (Spec (.of R)).Opens) from trivial)
  refine ⟨g,projective_chart_ext (b ≫ g) f j hg' hj' (by rw [Category.assoc,hp,he]) ?_,hp⟩
  intro l
  have H : coord (b ≫ g) j hg' l = b.appTop (coord g j hg l) := by
    rw [coord,coord,onChart_comp b g hg]
    rfl
  rw [H,hc]
  apply E.injective
  have hn (t : Γ(Spec (.of R),⊤)) : E (b.appTop t) = algebraMap R L (D t) := by
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R L)))) t
  rw [hn,D.apply_symm_apply,ha']

end ChartTest
end OrbifoldMordell
