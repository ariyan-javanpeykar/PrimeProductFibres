import OrbifoldMordell.ChartPoints
import Mathlib.RingTheory.Algebraic.Basic

namespace OrbifoldMordell
universe u

/-- Substitution t ↦ 1/t on the entire rational function field, fixing k. -/
noncomputable def reciprocalParameter (k : Type u) [Field k] : RatFunc k →ₐ[k] RatFunc k := by
  let φ : Polynomial k →ₐ[k] RatFunc k := Polynomial.aeval (RatFunc.X⁻¹ : RatFunc k)
  have ht : Transcendental k (RatFunc.X : RatFunc k) := by
    rw [← RatFunc.algebraMap_X]
    exact (transcendental_algebraMap_iff (IsFractionRing.injective _ _)).mpr (Polynomial.transcendental_X k)
  have hinj : Function.Injective φ := transcendental_iff_injective.mp (fun ha => ht (IsAlgebraic.inv_iff.mp ha))
  exact RatFunc.liftAlgHom φ (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj)

@[simp] theorem reciprocalParameter_X (k : Type u) [Field k] :
    reciprocalParameter k RatFunc.X = (RatFunc.X : RatFunc k)⁻¹ := by
  simp [reciprocalParameter, RatFunc.liftAlgHom_apply, RatFunc.num_X, RatFunc.denom_X]

/-- At infinity the original coordinate t maps to u⁻ᵉ. -/
noncomputable def ramifiedInfinityMap (k : Type u) [Field k] {e : ℕ} (he : 0 < e) :
    RatFunc k →+* LaurentSeries k := (ramifiedRationalMap k he).comp (reciprocalParameter k).toRingHom

theorem ramifiedInfinityMap_X (k : Type u) [Field k] {e : ℕ} (he : 0 < e) :
    ramifiedInfinityMap k he RatFunc.X = (ramifiedParameter k e)⁻¹ := by
  simp [ramifiedInfinityMap, ramifiedRationalMap, RatFunc.coe_X, ramify_single, ramifiedParameter]

end OrbifoldMordell
