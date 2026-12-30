import OrbifoldMordell.MainStatements
import OrbifoldMordell.ResidueDegrees

namespace OrbifoldMordell
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

private theorem nontrivial_of_curve_dim (C : Scheme.{u}) (hd : topologicalKrullDim C = 1) :
    Nontrivial C := by
  classical
  by_contra! h
  haveI : Subsingleton C := not_nontrivial_iff_subsingleton.mp h
  haveI : Subsingleton (TopologicalSpace.IrreducibleCloseds C) := by
    constructor
    intro a b
    apply SetLike.ext
    intro x
    obtain ⟨y, hy⟩ := a.isIrreducible.nonempty
    obtain ⟨z, hz⟩ := b.isIrreducible.nonempty
    exact iff_of_true (Subsingleton.elim y x ▸ hy) (Subsingleton.elim z x ▸ hz)
  have hh : topologicalKrullDim C ≤ 0 := Order.krullDim_nonpos_of_subsingleton
  rw [hd] at hh
  exact (not_le_of_gt (show (0 : WithBot ℕ∞) < 1 from WithBot.coe_lt_coe.mpr (by decide : (0 : ℕ∞) < 1))) hh

/-- Finite projected images over *all* finite extensions rule out potential
density. The finite closed subset on C is allowed to vary with L. -/
theorem not_potentiallyDense_of_finiteImages {K : Type u} [Field K] [NumberField K]
    {C X : Scheme.{u}} [IrreducibleSpace C] (π : C ⟶ Spec (.of K)) [IsSeparated π]
    (hd : topologicalKrullDim C = 1) (f : X ⟶ C) [Surjective f] (hfin : finiteImages π f) :
    ¬ PotentiallyDense (f ≫ π) := by
  classical
  rintro ⟨L, _, _, _, hden⟩
  letI : NumberField L := NumberField.of_module_finite K L
  let b := Spec.map (CommRingCat.ofHom (algebraMap K L))
  haveI : IsProper b := finiteSpecProper
  haveI : Surjective b := ⟨fun y => ⟨IsLocalRing.closedPoint L,
    Subsingleton.elim (α := PrimeSpectrum K) _ y⟩⟩
  let p := pullback.fst (f ≫ π) b
  let q := pullback.snd (f ≫ π) b
  haveI : Surjective p := MorphismProperty.pullback_fst _ _ ‹Surjective b›
  let im := Set.range (fun P : {P : Spec (.of L) ⟶ X // P ≫ f ≫ π = b} => P.val ≫ f)
  let B : Set C := ⋃ s ∈ im, Set.range s.base
  have hB : IsClosed B := (hfin L).isClosed_biUnion (by
    rintro s ⟨P, rfl⟩
    haveI : IsProper ((P.val ≫ f) ≫ π) := by rw [Category.assoc, P.property]; infer_instance
    haveI := IsProper.of_comp_of_isSeparated (P.val ≫ f) π
    exact (P.val ≫ f).isClosedMap.isClosed_range)
  have hmiss : genericPoint C ∉ B := by
    haveI := nontrivial_of_curve_dim C hd
    rintro h
    obtain ⟨s, ⟨P, rfl⟩, v, hv⟩ := Set.mem_iUnion₂.mp h
    haveI : IsProper ((P.val ≫ f) ≫ π) := by rw [Category.assoc, P.property]; infer_instance
    haveI := IsProper.of_comp_of_isSeparated (P.val ≫ f) π
    have allC := closure_minimal (Set.singleton_subset_iff.mpr (show genericPoint C ∈ Set.range (P.val ≫ f).base from ⟨v,hv⟩))
      (P.val ≫ f).isClosedMap.isClosed_range
    rw [genericPoint_closure] at allC
    obtain ⟨c, hc⟩ := exists_ne (genericPoint C)
    obtain ⟨w, hw⟩ := allC (Set.mem_univ c)
    exact hc (hw.symm.trans ((congrArg (P.val ≫ f).base
      (Subsingleton.elim (α := PrimeSpectrum L) w v)).trans hv))
  apply hmiss
  have dens := (p ≫ f).denseRange.dense_image (p ≫ f).continuous hden
  apply closure_minimal _ hB (dens (genericPoint C))
  rintro _ ⟨_, ⟨P, rfl⟩, rfl⟩
  have hP : (P.val ≫ p) ≫ f ≫ π = b := by
    rw [Category.assoc, show p ≫ f ≫ π = q ≫ b from pullback.condition, ← Category.assoc, P.property,
      Category.id_comp]
  exact Set.mem_iUnion₂.mpr ⟨(P.val ≫ p) ≫ f, ⟨⟨P.val ≫ p, hP⟩, rfl⟩, _, rfl⟩

/-- A smooth projective weakly special source meeting the finite-image
criterion supplies a counterexample to Conjecture 1.1. -/
theorem refutesWSC_of_finiteImages {K : Type u} [Field K] [NumberField K]
    {C X : Scheme.{u}} [IrreducibleSpace C] (π : C ⟶ Spec (.of K)) [IsSeparated π]
    (hd : topologicalKrullDim C = 1) (f : X ⟶ C) [Surjective f]
    (hX : SmoothProjectiveVariety (f ≫ π)) (hs : WeaklySpecial (f ≫ π))
    (hf : finiteImages π f) : ¬WeaklySpecialConjecture.{u} :=
  fun wsc => not_potentiallyDense_of_finiteImages π hd f hf (wsc K X _ hX hs)

/-- The manuscript's last proof as an implication between the two full
statements. To get a proof of A from this one must still supply a proof of B. -/
theorem theoremB_implies_theoremA : TheoremB.{u} → TheoremA.{u} := by
  classical
  intro b h
  obtain ⟨K, _, _, C, _, π, D, g, hC, hom⟩ := h
  obtain ⟨p, q, hp, hq, hpq, hbound⟩ :=
    exists_pair_of_primes (Finset.univ.image D.mult)
  obtain ⟨X, f, hX, hs, _, _, hsurj, _, _, _, hf⟩ :=
    b K C π D g p q hC hp hq hpq (fun i => hbound _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  haveI : IsProper π := hC.1
  haveI : Surjective f := hsurj
  exact refutesWSC_of_finiteImages π hC.2.2.2.1 f hX hs (hf hom)

end OrbifoldMordell
