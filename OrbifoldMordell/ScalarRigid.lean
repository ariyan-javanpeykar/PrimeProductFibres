import OrbifoldMordell.UnramifiedLength

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [Algebra.IsSeparable K L]

/-- Two lifts of the same embedding of a separable extension agree
if they agree on the base field. -/
theorem separable_rigid {T : Type u} [CommRing T] (I : Ideal T) (hi : I ^ 2 = ⊥)
    (a b : L →+* T) (he : a.comp (algebraMap K L) = b.comp (algebraMap K L))
    (h : ∀ z, a z - b z ∈ I) : a = b := by
  letI : Algebra K T := (a.comp (algebraMap K L)).toAlgebra
  let u : L →ₐ[K] T := ⟨a, fun _ => rfl⟩
  let v : L →ₐ[K] T := ⟨b, fun x => DFunLike.congr_fun he.symm x⟩
  haveI := Algebra.FormallyUnramified.of_isSeparable K L
  have huv : u = v := by
    apply Algebra.FormallyUnramified.comp_injective I hi
    ext1 z
    exact Ideal.Quotient.eq.mpr (h z)
  exact congrArg AlgHom.toRingHom huv

/-- Two test maps centred on the same stalk agree over its image
whenever the corresponding ring maps agree on the downstairs stalk. -/
theorem stalk_test_eq {Y X : Scheme.{u}} (p : Y ⟶ X) (y : Y)
    {T : Type u} [CommRing T] (a b : Y.presheaf.stalk y →+* T)
    (he : a.comp (p.stalkMap y).hom = b.comp (p.stalkMap y).hom) :
    Spec.map (CommRingCat.ofHom a) ≫ Y.fromSpecStalk y ≫ p =
      Spec.map (CommRingCat.ofHom b) ≫ Y.fromSpecStalk y ≫ p := by
  rw [← Scheme.Spec_map_stalkMap_fromSpecStalk,← Category.assoc,← Category.assoc,
    ← Spec.map_comp,← Spec.map_comp]
  exact congrArg (fun h => Spec.map h ≫ X.fromSpecStalk (p.base y)) (CommRingCat.hom_ext he)

/-- Scalar extension along any separable field extension, including
an algebraic closure in characteristic zero, has rigid stalk fibres. -/
theorem scalar_fibre_rigid {V : Scheme.{u}} (ρ : V ⟶ Spec (.of K)) :
    let b := Spec.map (CommRingCat.ofHom (algebraMap K L))
    let Y := pullback ρ b
    ∀ y : Y, FibreRigid ((pullback.fst ρ b).stalkMap y).hom := by
  intro b Y y T _ I hi a c he _ hd
  let p := pullback.fst ρ b
  let q := pullback.snd ρ b
  let j := Y.fromSpecStalk y
  let l := Spec.preimage (j ≫ q)
  have hl : Spec.map l = j ≫ q := Spec.map_preimage _
  have hx := stalk_test_eq p y a c he
  have hbase : (a.comp l.hom).comp (algebraMap K L) =
      (c.comp l.hom).comp (algebraMap K L) := by
    have H := congrArg (fun z => z ≫ ρ) hx
    dsimp only at H
    rw [Category.assoc,Category.assoc,Category.assoc _ _ ρ,Category.assoc _ _ ρ] at H
    have hp : p ≫ ρ = q ≫ b := pullback.condition
    rw [hp,← Category.assoc j,← hl] at H
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective
      (show Spec.map ((CommRingCat.ofHom (algebraMap K L) ≫ l) ≫ CommRingCat.ofHom a) =
        Spec.map ((CommRingCat.ofHom (algebraMap K L) ≫ l) ≫ CommRingCat.ofHom c) from by
          simp only [Spec.map_comp];exact H))
  have hl' := separable_rigid I hi _ _ hbase (fun z => hd (l.hom z))
  refine congrArg CommRingCat.Hom.hom (show CommRingCat.ofHom a = CommRingCat.ofHom c from ?_)
  apply Spec.map_injective
  apply (cancel_mono j).mp
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc]; exact hx
  · rw [Category.assoc,Category.assoc,← hl,← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext hl')

end OrbifoldMordell
