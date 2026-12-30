import OrbifoldMordell.SmoothDVR
import OrbifoldMordell.ProjectiveDimension
import OrbifoldMordell.Obstruction
import OrbifoldMordell.BranchFamily
import OrbifoldMordell.FibreLengths

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry

open private OrbifoldMordell.nontrivial_of_curve_dim from OrbifoldMordell.Obstruction
open private OrbifoldMordell.stalk_noetherian from OrbifoldMordell.FibreLengths

section
variable {C : Scheme.{u}} [IsIntegral C]

/-- Every nonzero ideal in a closed stalk of an integral curve has
radical containing the maximal ideal. -/
theorem curve_radical (hd : topologicalKrullDim C = 1) (x : C)
    (w : C.presheaf.stalk x) (hw : w ≠ 0) :
    maximalIdeal (C.presheaf.stalk x) ≤ (Ideal.span {w}).radical := by
  let R := C.presheaf.stalk x
  haveI : IsDomain R := Function.Injective.isDomain (algebraMap R C.functionField)
    (IsFractionRing.injective R C.functionField)
  have H := dim_embedding_le (C.fromSpecStalk x).isEmbedding
  have hdim : Ring.KrullDimLE 1 R := by
    apply (Order.krullDimLE_iff 1 (PrimeSpectrum R)).mpr
    rw [Nat.cast_one,← hd]
    exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).symm.le.trans H
  rw [Ideal.radical_eq_sInf]
  apply le_sInf
  rintro I ⟨hi,hp⟩
  have hne : I ≠ ⊥ := fun h => hw (show w ∈ (⊥ : Ideal R) from
    h ▸ (Ideal.span_singleton_le_iff_mem I).mp hi)
  have he := (isMaximal_iff R).mp ((Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hdim) I hne hp)
  exact he.ge

/-- At a closed point the maximal ideal cannot be zero, since
the generic point of the curve is a different generalization. -/
theorem curve_maximal_ne_bot (hd : topologicalKrullDim C = 1) (x : C)
    (hx : IsClosed ({x} : Set C)) : maximalIdeal (C.presheaf.stalk x) ≠ ⊥ := by
  let R := C.presheaf.stalk x
  haveI := OrbifoldMordell.nontrivial_of_curve_dim C hd
  have H : genericPoint C ∈ Set.range (C.fromSpecStalk x).base := by
    rw [C.range_fromSpecStalk]
    exact genericPoint_specializes _
  obtain ⟨p,hp⟩ := H
  intro h
  have he : p = closedPoint R := by
    apply PrimeSpectrum.ext
    change p.asIdeal = maximalIdeal R
    exact le_antisymm (le_maximalIdeal p.isPrime.ne_top) (h.le.trans bot_le)
  rw [he,Scheme.fromSpecStalk_closedPoint] at hp
  have htop : ({x} : Set C) = Set.univ := by rw [← hx.closure_eq,hp,genericPoint_closure]
  obtain ⟨y,hy⟩ := exists_ne x
  exact hy (Set.mem_singleton_iff.mp (htop.symm ▸ Set.mem_univ y))

end

section
variable {K : Type u} [Field K] {C : Scheme.{u}} (π : C ⟶ Spec (.of K))

/-- A smooth scheme over a field has formally smooth stalks. Take
a standard smooth neighbourhood and localize at the chosen point. -/
theorem smooth_stalk_algebra [IsSmooth π] (x : C) :
    ∃ _ : Algebra K (C.presheaf.stalk x), Algebra.FormallySmooth K (C.presheaf.stalk x) := by
  obtain ⟨U,V,hx,e,h⟩ := IsSmooth.exists_isStandardSmooth (f := π) x
  have hu : U.val = ⊤ := by
    refine top_unique (fun z _ => ?_)
    rw [show z = π.base x from Subsingleton.elim (α := PrimeSpectrum K) _ _]
    exact e hx
  let E : K ≃+* Γ(Spec (.of K),U.val) :=
    (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv.trans
      (eqToIso (congrArg (fun W => (Spec (.of K)).presheaf.obj (Opposite.op W))
        hu.symm)).commRingCatIsoToRingEquiv
  let A := Γ(C,V.val)
  let R := C.presheaf.stalk x
  let f : K →+* A := (π.appLE U.val V.val e).hom.comp E.toRingHom
  let g : A →+* R := (C.presheaf.germ V.val x hx).hom
  letI : Algebra K A := f.toAlgebra
  letI : Algebra A R := g.toAlgebra
  letI : Algebra K R := (g.comp f).toAlgebra
  haveI : IsScalarTower K A R := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.IsStandardSmooth K A := (RingHom.isStandardSmooth_respectsIso.right _ E h).toAlgebra
  haveI := V.property.isLocalization_stalk ⟨x,hx⟩
  haveI : Algebra.FormallySmooth A R := Algebra.FormallySmooth.of_isLocalization
    (V.property.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
  exact ⟨inferInstance,Algebra.FormallySmooth.comp K A R⟩

/-- Uniformizers on the actual closed stalks of a smooth integral
proper curve in characteristic zero, without a rationality hypothesis
on the point. -/
theorem curve_uniformizer [CharZero K] [IsSmooth π] [IsProper π] [IsIntegral C]
    (hd : topologicalKrullDim C = 1) (x : C) (hx : IsClosed ({x} : Set C)) :
    ∃ w : C.presheaf.stalk x, w ≠ 0 ∧ maximalIdeal (C.presheaf.stalk x) = Ideal.span {w} := by
  obtain ⟨A,hA⟩ := smooth_stalk_algebra π x
  haveI := noetherian_over_field π
  haveI := OrbifoldMordell.stalk_noetherian C x
  exact curve_parameter_of_projective K (curve_maximal_ne_bot hd x hx)
    (fun w _ hw => curve_radical hd x w hw)

theorem marked_uniformizers [CharZero K] [IsSmooth π] [IsProper π] [IsIntegral C]
    (hd : topologicalKrullDim C = 1) (D : Boundary C) : HasUniformizers D :=
  fun i => curve_uniformizer π hd i.val.val i.val.property

end

/-- Under the curve hypotheses of Theorem B the sole extra input to
this construction of s and the generic hypersurface is the eventual
attainment of each pole bound. -/
theorem branchFamily_of_pole_bounds {K : Type u} [Field K] [NumberField K]
    {C : Scheme.{u}} [IsIntegral C] (π : C ⟶ Spec (.of K)) (D : Boundary C)
    {g p q : ℕ} (hC : CurveHypotheses π D g) (hp : p.Prime) (hq : q.Prime)
    (h : ∃ N : ℕ, ∀ n ≥ N, ∀ i : D.support,
      ∃ f ∈ boundedPoles π D (n+1), f ∉ poleBound π i.val.val n) :
    letI := functionScalars π
    ∀ B : ℕ, ∃ m ≥ B, 0 < m ∧ m.Coprime (p*q) ∧
      ∃ s : C.functionField, ExactZeros D m s ∧ s ∉ (algebraMap K C.functionField).range ∧
        let ρ := branchFamily p q s
        GeometricallyIntegral ρ ∧ IsSmooth ρ ∧ DegreeHypersurface ρ (p*q-1) (p*q) ∧
          IsotrivialGeneric (K := K) ρ := by
  obtain ⟨hproper,hsmooth,_,hd,_,hg,hlog⟩ := hC
  exact exists_branchFamily_of_eventual_bounds π D hg hlog hp hq (marked_uniformizers π hd D) h

end OrbifoldMordell
