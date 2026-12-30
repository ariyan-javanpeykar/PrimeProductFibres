import OrbifoldMordell.RingDimension
import OrbifoldMordell.DiagonalScheme
import OrbifoldMordell.ChartDomain

/-! Krull dimension via irreducible closed subsets and restriction of chains
to the standard affine cover of the projective hypersurface. -/

namespace OrbifoldMordell

open Order Topology TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Passing from a subspace to the ambient space preserves strict inclusions
of irreducible closed subsets when one takes closures. -/
theorem dim_embedding_le {f : X → Y} (hf : IsEmbedding f) :
    topologicalKrullDim X ≤ topologicalKrullDim Y := by
  let F : IrreducibleCloseds X → IrreducibleCloseds Y := fun Z =>
    ⟨closure (f '' (Z : Set X)), (Z.isIrreducible.image f hf.continuous.continuousOn).closure,
      isClosed_closure⟩
  have H (Z : IrreducibleCloseds X) : f ⁻¹' (F Z : Set Y) = (Z : Set X) :=
    (hf.closure_eq_preimage_closure_image _).symm.trans Z.isClosed.closure_eq
  apply krullDim_le_of_strictMono F
  intro Z W h
  refine lt_of_le_of_ne (closure_mono (Set.image_mono h.le)) ?_
  intro e
  apply not_le_of_gt h
  have h' := Set.preimage_mono (f := f) (show (F W : Set Y) ⊆ F Z from e.ge)
  rw [H,H] at h'
  exact h'

/-- Each finite chain can be restricted to a single open neighbourhood of
a point of its smallest member. Its length is unchanged. -/
theorem dim_le_of_open_cover {ι : Type*} (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) {n : WithBot ℕ∞}
    (hd : ∀ i, topologicalKrullDim (U i) ≤ n) : topologicalKrullDim X ≤ n := by
  unfold topologicalKrullDim krullDim
  apply iSup_le
  intro p
  obtain ⟨x,hx⟩ := p.head.isIrreducible.nonempty
  obtain ⟨i,hi⟩ := hc x
  let f : U i → X := Subtype.val
  have hf : IsOpenEmbedding f := (ho i).isOpenEmbedding_subtypeVal
  have hmem (j : Fin (p.length+1)) : x ∈ p j := (p.monotone (Fin.zero_le j)) hx
  let g : Fin (p.length+1) → IrreducibleCloseds (U i) := fun j =>
    ⟨f ⁻¹' (p j : Set X), ⟨⟨⟨x,hi⟩,hmem j⟩,(p j).isIrreducible.2.preimage hf⟩,
      (p j).isClosed.preimage hf.continuous⟩
  have hg : StrictMono g := by
    intro a b hab
    have H := p.strictMono hab
    refine lt_of_le_of_ne (Set.preimage_mono (f := f) (show (p a : Set X) ⊆ p b from H.le)) ?_
    intro e
    apply not_le_of_gt H
    have hsub : ((p b : Set X) ∩ U i) ⊆ (p a : Set X) := by
      intro y hy
      exact (show (g b : Set (U i)) ⊆ g a from e.ge) (show (⟨y,hy.2⟩ : U i) ∈ g b from hy.1)
    exact (subset_closure_inter_of_isPreirreducible_of_isOpen (p b).isIrreducible.2
      (ho i) ⟨x,hmem b,hi⟩).trans (closure_minimal hsub (p a).isClosed)
  exact (LTSeries.length_le_krullDim (LTSeries.mk _ g hg)).trans (hd i)

end OrbifoldMordell

namespace OrbifoldMordell

open AlgebraicGeometry CategoryTheory MvPolynomial Topology
open scoped AlgebraicGeometry
universe u

variable {F : Type u} [Field F] [CharZero F] {V : Scheme.{u}}
    {π : V ⟶ Spec (.of F)} {r : ℕ} {t : F}

/-- The underlying Krull dimension of the projective scheme, computed on
the standard affine opens. This is separate from relative smooth dimension. -/
theorem diagonalHypersurface_dimension (hr : 2 ≤ r) (ht : t ≠ 0)
    (hπ : CutOutBy π r (r+1) (diagonalPolynomial _ t) (diagonalPolynomial_homogeneous ..)) :
    topologicalKrullDim V = (↑(r-1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨i,_,_,charts⟩ := diagonalHypersurfaceCharts π r t ht hπ
  let U := fun j : Fin (r+1) => i ⁻¹ᵁ variableOpen F j
  have H (j : Fin (r+1)) : topologicalKrullDim (U j) = (↑(r-1 : ℕ) : WithBot ℕ∞) := by
    obtain ⟨E,_⟩ := charts j
    let c := fun k : {i : Fin (r+1) // i ≠ j} => t^k.val.val / t^j.val
    have hc : ∀ k, c k ≠ 0 := fun _ => div_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ ht)
    have hcard : Fintype.card {k : Fin (r+1) // k ≠ j} = r := by
      rw [Fintype.card_subtype_compl (fun k : Fin (r+1) => k = j), Fintype.card_fin,
        Fintype.card_subtype_eq]
      omega
    haveI : Nontrivial {k : Fin (r+1) // k ≠ j} := Fintype.one_lt_card_iff_nontrivial.mp
      (hcard.symm ▸ hr)
    have hp := chartPolynomial_irreducible (Nat.succ_pos r) hc
    let A := MvPolynomial {k : Fin (r+1) // k ≠ j} F ⧸ Ideal.span {chartPolynomial (r+1) c}
    have hd : ringKrullDim A = (↑(r-1 : ℕ) : WithBot ℕ∞) :=
      dim_hypersurface (n := r-1) (hcard.trans (by omega)) _ hp.ne_zero hp.not_isUnit
    exact (IsHomeomorph.topologicalKrullDim_eq _ E.hom.homeomorph.isHomeomorph).symm.trans
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).trans hd)
  apply le_antisymm
  · apply dim_le_of_open_cover (fun j => (U j : Set V)) (fun j => (U j).isOpen) _ (fun j => (H j).le)
    intro x
    apply TopologicalSpace.Opens.mem_iSup.mp
    rw [show (⨆ j, U j) = ⊤ from i.preimage_iSup_eq_top (projectiveChart_cover F _)]
    trivial
  · exact (H 0).ge.trans (dim_embedding_le (U 0).isOpen.isOpenEmbedding_subtypeVal.isEmbedding)

theorem diagonalFamily_dimension (k : Type u) [Field k] [CharZero k] {r : ℕ} (hr : 2 ≤ r) :
    let V := zeroScheme (projectiveEquationIdeal (diagonalPolynomial (r+1) (RatFunc.X : RatFunc k))
      (diagonalPolynomial_homogeneous ..))
    topologicalKrullDim V = (↑(r-1 : ℕ) : WithBot ℕ∞) := by
  letI : CharZero (RatFunc k) := charZero_of_injective_algebraMap (algebraMap k (RatFunc k)).injective
  exact diagonalHypersurface_dimension (π := diagonalFamily k r) hr RatFunc.X_ne_zero
    (projectiveHypersurface_cutOutBy ..)

end OrbifoldMordell
