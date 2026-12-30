import OrbifoldMordell.GeometricOrders

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

section
variable {X Y : Scheme.{u}}

/-- Any finite component length is preserved by a scheme isomorphism.
Finiteness of the stalk length suffices to recognize generic points. -/
theorem componentDegrees_iso_subset (i : X ≅ Y) : componentDegrees X ⊆ componentDegrees Y := by
  rintro n ⟨x,hx⟩
  let y := i.hom.base x.val
  let A := Y.presheaf.stalk y
  let B := X.presheaf.stalk x.val
  let e : A ≃+* B := (asIso (i.hom.stalkMap x.val)).commRingCatIsoToRingEquiv
  have he : Module.length B B = Module.length A A := by
    rw [length_of_surjection e.toRingHom e.surjective,
      length_of_surjection (RingHom.id A) Function.surjective_id]
    congr 1
    ext z
    exact show e z = 0 ↔ z = 0 from map_eq_zero_iff e e.injective
  have h : Module.length A A = n := he.symm.trans hx
  exact ⟨⟨y,genericPoint_of_finite_stalk _ (h ▸ ENat.coe_ne_top n)⟩,h⟩

theorem componentDegrees_iso (i : X ≅ Y) : componentDegrees X = componentDegrees Y :=
  Set.Subset.antisymm (componentDegrees_iso_subset i) (componentDegrees_iso_subset i.symm)

end

section
variable {X C B D T : Scheme.{u}}

/-- Compare the two iterated pullbacks coming from a commutative
square on the base, as schemes over the top left vertex. -/
theorem iterated_fibre_iso (f : X ⟶ C) (b : B ⟶ C) (d : D ⟶ C) (u : T ⟶ B) (v : T ⟶ D)
    (h : u ≫ b = v ≫ d) :
    ∃ i : pullback (pullback.snd f b) u ≅ pullback (pullback.snd f d) v,
      i.hom ≫ pullback.snd (pullback.snd f d) v = pullback.snd (pullback.snd f b) u := by
  have H (a a' : T ⟶ C) (he : a = a') :
      ∃ i : pullback f a ≅ pullback f a', i.hom ≫ pullback.snd f a' = pullback.snd f a := by
    subst a'
    exact ⟨Iso.refl _,Category.id_comp _⟩
  obtain ⟨i,hi⟩ := H _ _ h
  let j := pullbackLeftPullbackSndIso f d v
  have hj : j.inv ≫ pullback.snd (pullback.snd f d) v = pullback.snd f (v ≫ d) := by
    rw [← pullbackLeftPullbackSndIso_hom_snd f d v]
    exact Iso.inv_hom_id_assoc j _
  refine ⟨pullbackLeftPullbackSndIso f b u ≪≫ i ≪≫ j.symm,?_⟩
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,hj,hi,pullbackLeftPullbackSndIso_hom_snd]

/-- Pullback preserves an isomorphism over the common base. -/
theorem pullback_over_iso (f : X ⟶ C) (g : B ⟶ C) (u : T ⟶ C) (i : X ≅ B)
    (hi : i.hom ≫ g = f) :
    ∃ j : pullback f u ≅ pullback g u, j.hom ≫ pullback.snd g u = pullback.snd f u := by
  let a := pullback.map f u g u i.hom (𝟙 _) (𝟙 _) (by simp [hi]) (by simp)
  exact ⟨asIso a,by simp [a]⟩

end
end OrbifoldMordell
