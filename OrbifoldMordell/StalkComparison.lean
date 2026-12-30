import OrbifoldMordell.DivisorLength
import OrbifoldMordell.ModelDisks
import Mathlib.AlgebraicGeometry.FunctionField

namespace OrbifoldMordell

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u

variable {k : Type u} [Field k] {M : Scheme.{u}} (π : M ⟶ Spec (.of (PowerSeries k)))

/-- The stalk comparison for the fibre. A local prime dividing
t should give a generic point of the scheme-theoretic special fibre.
The quotient map is stated without assuming any length identity. -/
def ComponentStalkQuotients : Prop :=
  let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
  ∀ (x : M) (p : M.presheaf.stalk x), Prime p → p ∣ fibreParameter π x →
    ∀ (I : Ideal (M.presheaf.stalk x)) [I.IsPrime], I = Ideal.span {p} →
      ∃ (i : genericPoints Y) (q : Localization.AtPrime I →+* Y.presheaf.stalk i.val),
        Function.Surjective q ∧ RingHom.ker q =
          Ideal.span {algebraMap (M.presheaf.stalk x) (Localization.AtPrime I) (fibreParameter π x)}

private theorem flat_local_injective {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R]
    [IsLocalRing S] (f : R →+* S) [IsLocalHom f] (hf : f.Flat) : Function.Injective f := by
  letI : Algebra R S := f.toAlgebra
  haveI : Module.Flat R S := hf
  haveI : IsLocalHom (algebraMap R S) := (inferInstance : IsLocalHom f)
  haveI : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have H := Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) (⊥ : Ideal R)
  rw [Ideal.map_bot, ← RingHom.ker_eq_comap_bot] at H
  exact (RingHom.injective_iff_ker_eq_bot _).mpr H

/-- Flatness prevents the germ of the parameter from vanishing, even
at points on the special fibre. The stalk maps are faithfully flat. -/
theorem fibreParameter_ne_zero [Flat π] (x : M) : fibreParameter π x ≠ 0 := by
  let R := CommRingCat.of (PowerSeries k)
  let Y := Spec R
  let F := (Scheme.ΓSpecIso R).inv
  let G := Y.presheaf.germ ⊤ (π.base x) trivial
  have hF := (ConcreteCategory.bijective_of_isIso F).1
  have hG : Function.Injective G := germ_injective_of_isIntegral Y (U := ⊤) (π.base x) trivial
  have hπ := flat_local_injective (π.stalkMap x).hom (Flat.stalkMap π x)
  have H : Function.Injective (F ≫ G ≫ π.stalkMap x).hom :=
    hπ.comp (hG.comp hF)
  have he : G ≫ π.stalkMap x = π.appTop ≫ M.presheaf.germ ⊤ x trivial :=
    Scheme.stalkMap_germ π ⊤ x trivial
  rw [he] at H
  exact (map_ne_zero_iff _ H).mpr PowerSeries.X_ne_zero

/-- Each stalk is a unique factorization domain. This is the usual
factoriality input for a regular local ring. -/
def FactorialStalks (X : Scheme.{u}) : Prop :=
  ∀ x : X, ∃ _ : IsDomain (X.presheaf.stalk x), Nonempty (UniqueFactorizationMonoid (X.presheaf.stalk x))

/-- Local factoriality and the geometric identification of generic
stalks of the special fibre imply the factorization needed for the disk calculation. -/
theorem fibreFactorization_of_quotients [Flat π]
    (hreg : RegularScheme M)
    (hfac : FactorialStalks M)
    (hquot : ComponentStalkQuotients π) : FibreFactorization π := by
  let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
  intro x
  haveI : IsNoetherianRing (M.presheaf.stalk x) := (hreg x).1
  obtain ⟨hd,⟨huf⟩⟩ := hfac x
  exact fibre_product_of_quotient_stalks (fun i : genericPoints Y => Y.presheaf.stalk i.val)
    (fibreParameter_ne_zero π x) (hquot x)

/-- The factorization assumption in the first reduction follows from the
two structural inputs below. Realization is still a separate input. -/
theorem localIndex_of_stalk_quotients (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (geometry : ∀ (M : Scheme.{u}) (π : M ⟶ Spec (.of (PowerSeries k))),
      let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
      let ρ := pullback.snd π η
      AlgebraicGeometry.IsIntegral M → RegularScheme M → IsProper π → Flat π →
        GeometricallyIntegral ρ → IsSmooth ρ →
          FactorialStalks M ∧ ComponentStalkQuotients π ∧ ComponentRealization π) :
    LocalIndexStatement k := by
  apply localIndex_reduction
  intro M π η ρ hi hreg hp hflat hg hs
  obtain ⟨hfac,hq,hr⟩ := geometry M π hi hreg hp hflat hg hs
  exact ⟨fibreFactorization_of_quotients π hreg hfac hq, hr⟩

end OrbifoldMordell
