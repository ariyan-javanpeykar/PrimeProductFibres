import OrbifoldMordell.FibreTransport

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

variable {M S T : Scheme.{u}}

private theorem flat_generalizing (f : M ⟶ S) [Flat f] : GeneralizingMap f.base := by
  letI := HasRingHomProperty.of_isLocalAtSource_of_isLocalAtTarget.{u}
    (topologically GeneralizingMap)
  show topologically GeneralizingMap f
  rw [HasRingHomProperty.iff_appLE (P := topologically GeneralizingMap)]
  intro U V e
  exact (HasRingHomProperty.appLE @Flat f ‹_› U V e).generalizingMap_comap

/-- Flatness makes the image of the geometric or ordinary generic
fibre dense in the total space. -/
theorem flat_dense_generic (f : M ⟶ S) [Flat f] (g : T ⟶ S) (t : T)
    (ht : ∀ s : S, g.base t ⤳ s) : DenseRange (pullback.fst f g).base := by
  intro x
  obtain ⟨y,hy,he⟩ := flat_generalizing f (ht (f.base x))
  apply hy.mem_closed isClosed_closure
  apply subset_closure
  rw [Scheme.Pullback.range_fst]
  exact ⟨t,he.symm⟩

theorem reduced_of_regular (h : RegularScheme M) : AlgebraicGeometry.IsReduced M := by
  haveI (x : M) : _root_.IsReduced (M.presheaf.stalk x) := by
    obtain ⟨hn,hr⟩ := h x
    haveI := regular_local_domain (M.presheaf.stalk x) hr
    infer_instance
  exact isReduced_of_isReduced_stalk M

/-- An irreducible generic fibre of a flat regular model over a
domain forces the whole model to be integral. -/
theorem integral_of_flat_regular {R F : Type u} [CommRing R] [IsDomain R] [Field F]
    (f : M ⟶ Spec (.of R)) [Flat f] (a : R →+* F) (ha : Function.Injective a)
    (hr : RegularScheme M)
    (hi : IrreducibleSpace ((pullback f (Spec.map (CommRingCat.ofHom a))) : Scheme.{u})) :
    IsIntegral M := by
  let g := Spec.map (CommRingCat.ofHom a)
  let t : PrimeSpectrum F := ⟨⊥,Ideal.bot_prime⟩
  have hd := flat_dense_generic f g t (by
    intro x
    apply (PrimeSpectrum.le_iff_specializes _ _).mp
    show Ideal.comap a ⊥ ≤ (x : PrimeSpectrum R).asIdeal
    intro z hz
    have he : a z = 0 := hz
    exact (show z = 0 from ha (he.trans (map_zero a).symm)) ▸ Ideal.zero_mem _)
  have he : IsIrreducible (Set.univ : Set (pullback f g : Scheme.{u})) := (irreducibleSpace_def _).mp hi
  have H := (he.image _ (pullback.fst f g).continuous.continuousOn).closure
  rw [Set.image_univ,hd.closure_range] at H
  haveI : IrreducibleSpace M := (irreducibleSpace_def _).mpr H
  haveI := reduced_of_regular hr
  exact isIntegral_of_irreducibleSpace_of_isReduced M


/-- The diagonal family stays integral over every extension of the
function field of characteristic zero. -/
theorem branchFamily_extension_integral {F E : Type u} [Field F] [Field E] [CharZero E]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {s : F} (hs : s ≠ 0) (h1 : s ≠ 1)
    (a : F →+* E) :
    IsIntegral (pullback (branchFamily p q s) (Spec.map (CommRingCat.ofHom a))) := by
  let t := branchParameter p q s
  have ht : a t ≠ 0 := (map_ne_zero a).mpr
    (mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ (sub_ne_zero.mpr h1)))
  let ρ := projectiveHypersurfaceMap (diagonalPolynomial (p*q-1+1) (a t))
    (diagonalPolynomial_homogeneous ..)
  obtain ⟨i,_⟩ := diagonal_baseChangeIso (π := branchFamily p q s) (ρ := ρ)
    (r := p*q-1) (t := t) a (projectiveHypersurface_cutOutBy ..) (projectiveHypersurface_cutOutBy ..)
  have hd : 2 ≤ p*q-1 := by
    have := Nat.mul_le_mul hp.two_le hq.two_le
    omega
  haveI := diagonalHypersurface_integral (π := ρ) hd ht (projectiveHypersurface_cutOutBy ..)
  exact integral_of_iso i.symm

end OrbifoldMordell
