import OrbifoldMordell.ChartMorphisms
import Mathlib.AlgebraicGeometry.Gluing

/-! Functorial charts on the base changes of diagonal hypersurfaces.
The normalized substitutions glue and are inverse as scheme morphisms. -/

namespace OrbifoldMordell.ChartTest

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u

variable {E F : Type u} [Field E] [Field F] {V Y T S : Scheme.{u}} {r : ℕ}

/-- The standard charts of a diagonal hypersurface, expressed by their
functors of points. All test schemes and their regular functions are allowed. -/
structure Atlas (π : Y ⟶ Spec (.of E)) (r : ℕ) (t : E) where
  U : Fin (r+1) → Y.Opens
  cover : (⨆ i, U i) = ⊤
  Rep : {T : Scheme.{u}} → (T ⟶ Y) → Fin (r+1) → (Fin (r+1) → Γ(T,⊤)) → Prop
  charts : ∀ i, ∃ x, Rep (U i).ι i x
  inside : ∀ {T} {f : T ⟶ Y} {i x}, Rep f i x → ⊤ ≤ f ⁻¹ᵁ U i
  pull : ∀ {T S} {f : T ⟶ Y} {i x}, Rep f i x → ∀ g : S ⟶ T, Rep (g ≫ f) i (fun k => g.appTop (x k))
  normalized : ∀ {T} {f : T ⟶ Y} {i x}, Rep f i x → x i = 1
  satisfies : ∀ {T} {f : T ⟶ Y} {i x}, Rep f i x → equation (scalars (f ≫ π) t) x = 0
  transition : ∀ {T} {f : T ⟶ Y} {i j x y}, Rep f i x → Rep f j y → ∀ k, x k = x j * y k
  determines : ∀ {T} {f g : T ⟶ Y} {i j x y}, Rep f i x → Rep g j y →
    f ≫ π = g ≫ π → IsUnit (x j) → (∀ k, x k = x j * y k) → f = g
  realize : ∀ {T} (a : T ⟶ Spec (.of E)) (i : Fin (r+1)) (x : Fin (r+1) → Γ(T,⊤)),
    x i = 1 → equation (scalars a t) x = 0 → ∃ f : T ⟶ Y, f ≫ π = a ∧ Rep f i x

variable {π : V ⟶ Spec (.of F)} {t : F}

private def fractionTuple (f : T ⟶ projectiveSpace F r) (i : Fin (r+1))
    (x : Fin (r+1) → Γ(T,⊤)) := ∃ h : InChart f i, coord f i h = x

private theorem fractionTuple_pull {f : T ⟶ projectiveSpace F r} {i x}
    (h : fractionTuple f i x) (g : S ⟶ T) :
    fractionTuple (g ≫ f) i (fun k => g.appTop (x k)) := by
  obtain ⟨hi,rfl⟩ := h
  refine ⟨fun y _ => hi (show g.base y ∈ (⊤ : T.Opens) from trivial),?_⟩
  funext k
  rw [coord, onChart_comp]
  rfl

private theorem fractionTuple_ext {f g : T ⟶ projectiveSpace F r} {i j x y}
    (hx : fractionTuple f i x) (hy : fractionTuple g j y)
    (hb : f ≫ projectiveSpaceMap F r = g ≫ projectiveSpaceMap F r)
    (hu : IsUnit (x j)) (he : ∀ k, x k = x j * y k) : f = g := by
  obtain ⟨hi,rfl⟩ := hx
  obtain ⟨hj,rfl⟩ := hy
  have hf := coord_inChart f i j hi hu
  apply projective_chart_ext f g j hf hj hb
  intro k
  exact hu.mul_right_inj.mp ((coord_change f i j hi hf k).symm.trans (he k))

/-- The diagonal equation and its charts after an arbitrary field embedding.
The source is the categorical pullback appearing in the paper. -/
noncomputable def baseChangeAtlas (D : Presentation π r t) (a : F →+* E) :
    Atlas (pullback.snd π (Spec.map (CommRingCat.ofHom a))) r (a t) := by
  let b := Spec.map (CommRingCat.ofHom a)
  let p := pullback.fst π b
  let q := pullback.snd π b
  let l := p ≫ D.emb
  have hb {T : Scheme.{u}} (f : T ⟶ pullback π b) : (f ≫ p) ≫ π = (f ≫ q) ≫ b := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  refine {
    U := fun i => l ⁻¹ᵁ variableOpen F i
    cover := l.preimage_iSup_eq_top (projectiveChart_cover F _)
    Rep := fun f => fractionTuple (f ≫ l)
    charts := ?_
    inside := ?_
    pull := ?_
    normalized := ?_
    satisfies := ?_
    transition := ?_
    determines := ?_
    realize := ?_ }
  · intro i
    let U := l ⁻¹ᵁ variableOpen F i
    have hu : InChart (U.ι ≫ l) i := U.ι_preimage_self.ge
    exact ⟨_,hu,rfl⟩
  · rintro T f i x ⟨hi,_⟩
    exact hi
  · intro T S f i x hx g
    rw [Category.assoc]
    exact fractionTuple_pull hx g
  · rintro T f i x ⟨hi,rfl⟩
    exact coord_self _ _ _
  · intro T f i x hx
    change fractionTuple (f ≫ p ≫ D.emb) i x at hx
    rw [← Category.assoc] at hx
    obtain ⟨hi,rfl⟩ := hx
    have H := coord_equation D (f ≫ p) i hi
    rw [hb, scalars_spec] at H
    exact H
  · rintro T f i j x y ⟨hi,rfl⟩ ⟨hj,rfl⟩
    exact coord_change _ _ _ hi hj
  · intro T f g i j x y hx hy he hu hxy
    apply pullback.hom_ext
    · apply (cancel_mono D.emb).mp
      rw [Category.assoc, Category.assoc]
      apply fractionTuple_ext hx hy _ hu hxy
      change (f ≫ p ≫ D.emb) ≫ _ = (g ≫ p ≫ D.emb) ≫ _
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, D.over,
        pullback.condition, ← Category.assoc, ← Category.assoc g, he]
    · exact he
  · intro T c i x hi hx
    have H : equation (scalars (c ≫ b) t) x = 0 := by
      rw [scalars_spec]
      exact hx
    obtain ⟨f,hf,hπ,hc⟩ := coord_exists D (c ≫ b) i x hi H
    refine ⟨pullback.lift f c hπ, pullback.lift_snd _ _ _,?_⟩
    change fractionTuple (pullback.lift f c hπ ≫ pullback.fst π b ≫ D.emb) i x
    rw [pullback.lift_fst_assoc]
    exact ⟨hf,funext hc⟩

end OrbifoldMordell.ChartTest

namespace OrbifoldMordell.ChartTest

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u

variable {E R : Type u} [Field E] [CommRing R] {d : ℕ}

/-- The diagonal substitution, normalized on the i-th standard chart.
Only elements of the ground field are divided. -/
noncomputable def scale (a : E →+* R) (i : Fin d) (s : E) (x : Fin d → R) :
    Fin d → R := fun k => a (s^k.val / s^i.val) * x k

theorem scale_self (a : E →+* R) (i : Fin d) {s : E} (hs : s ≠ 0)
    {x : Fin d → R} (hi : x i = 1) : scale a i s x i = 1 := by
  simp [scale, hi, div_self (pow_ne_zero i.val hs)]

theorem scale_equation (a : E →+* R) (i : Fin d) (s t : E) (x : Fin d → R)
    (hx : equation (a (t*s^d)) x = 0) : equation (a t) (scale a i s x) = 0 := by
  suffices equation (a t) (scale a i s x) =
      a ((s^i.val)^d)⁻¹ * equation (a (t*s^d)) x by rw [this, hx, mul_zero]
  unfold equation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have e : t^k.val * (s^k.val / s^i.val)^d = ((s^i.val)^d)⁻¹ * (t*s^d)^k.val := by
    rw [div_pow, mul_pow, ← pow_mul, Nat.mul_comm k.val d, pow_mul, div_eq_mul_inv]
    ring
  unfold scale
  rw [mul_pow, ← mul_assoc, ← mul_assoc, ← map_pow, ← map_pow, ← map_pow,
    ← map_mul, ← map_mul, e]

theorem scale_change (a : E →+* R) {i j : Fin d} {s : E} (hs : s ≠ 0)
    {x y : Fin d → R} (h : ∀ k, x k = x j * y k) (k : Fin d) :
    scale a i s x k = scale a i s x j * scale a j s y k := by
  have e : s^k.val / s^i.val = (s^j.val / s^i.val) * (s^k.val / s^j.val) := by
    field_simp
    ring
  unfold scale
  rw [e, map_mul, h k]
  ring

theorem scale_unit (a : E →+* R) (i : Fin d) {s : E} (hs : s ≠ 0)
    {x : Fin d → R} {j : Fin d} (h : IsUnit (x j)) : IsUnit (scale a i s x j) :=
  ((isUnit_iff_ne_zero.mpr (div_ne_zero (pow_ne_zero j.val hs)
    (pow_ne_zero i.val hs))).map a).mul h

theorem scale_inv (a : E →+* R) (i : Fin d) {s : E} (hs : s ≠ 0)
    (x : Fin d → R) : scale a i s⁻¹ (scale a i s x) = x := by
  funext k
  have e : ((s⁻¹)^k.val / (s⁻¹)^i.val) * (s^k.val / s^i.val) = 1 := by
    rw [inv_pow, inv_pow]
    field_simp
  unfold scale
  rw [← mul_assoc, ← map_mul, e, map_one, one_mul]

theorem scale_pull {T S : Scheme.{u}} (g : S ⟶ T) (f : T ⟶ Spec (.of E))
    (i : Fin d) (s : E) (x : Fin d → Γ(T,⊤)) :
    (fun k => g.appTop (scale (scalars f).hom i s x k)) =
    scale (scalars (g ≫ f)).hom i s (fun k => g.appTop (x k)) := by
  funext k
  rw [scalars_comp, scale, map_mul]
  rfl

end OrbifoldMordell.ChartTest

namespace OrbifoldMordell.ChartTest

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u

variable {E : Type u} [Field E] {Y Z T S : Scheme.{u}} {r : ℕ}
    {π : Y ⟶ Spec (.of E)} {ρ : Z ⟶ Spec (.of E)} {t v s : E}

namespace Atlas

variable (A : Atlas π r t) (B : Atlas ρ r v)

/-- Apply the diagonal substitution to tuples and retain the base morphism. -/
def Transforms (s : E) (f : Y ⟶ Z) : Prop :=
  f ≫ ρ = π ∧ ∀ {T : Scheme.{u}} {g : T ⟶ Y} {i x}, A.Rep g i x →
    B.Rep (g ≫ f) i (scale (scalars (g ≫ π)).hom i s x)

private theorem localMap (h : t = v * s^(r+1)) (hs : s ≠ 0)
    {g : T ⟶ Y} {i x} (hx : A.Rep g i x) :
    ∃ f : T ⟶ Z, f ≫ ρ = g ≫ π ∧
      B.Rep f i (scale (scalars (g ≫ π)).hom i s x) := by
  apply B.realize
  · exact scale_self _ _ hs (A.normalized hx)
  · apply scale_equation
    rw [← h]
    exact A.satisfies hx

private theorem compatible (hs : s ≠ 0) {g g' : T ⟶ Y} {i j x y}
    (hx : A.Rep g i x) (hy : A.Rep g' j y) (e : g = g')
    {f f' : T ⟶ Z} (hf : f ≫ ρ = g ≫ π) (hf' : f' ≫ ρ = g' ≫ π)
    (hu : B.Rep f i (scale (scalars (g ≫ π)).hom i s x))
    (hw : B.Rep f' j (scale (scalars (g' ≫ π)).hom j s y)) : f = f' := by
  subst g'
  have H := A.transition hx hy
  have H' := isUnit_of_mul_eq_one _ _ ((H i).symm.trans (A.normalized hx))
  exact B.determines hu hw (hf.trans hf'.symm) (scale_unit _ i hs H') (scale_change _ hs H)

private theorem uniqueTuple {g : T ⟶ Y} {i x y} (hx : A.Rep g i x) (hy : A.Rep g i y) :
    x = y := by
  funext k
  rw [A.transition hx hy k, A.normalized hx, one_mul]

private theorem restrictScale {g : T ⟶ Y} {i x} {f : T ⟶ Z}
    (hf : B.Rep f i (scale (scalars (g ≫ π)).hom i s x)) (a : S ⟶ T) :
    B.Rep (a ≫ f) i (scale (scalars ((a ≫ g) ≫ π)).hom i s (fun k => a.appTop (x k))) := by
  rw [Category.assoc, ← scale_pull]
  exact B.pull hf a

private theorem factor {g : T ⟶ Y} {i x} (hx : A.Rep g i x) :
    ∃ a : T ⟶ (A.U i).toScheme, a ≫ (A.U i).ι = g := by
  have H : Set.range g.base ⊆ Set.range (A.U i).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    exact A.inside hx (show z ∈ (⊤ : T.Opens) from trivial)
  exact ⟨IsOpenImmersion.lift _ g H, IsOpenImmersion.lift_fac ..⟩

private noncomputable def coverU (A : Atlas π r t) : Scheme.OpenCover.{u,u} Y :=
  Y.openCoverOfISupEqTop (fun i : ULift.{u} (Fin (r+1)) => A.U i.down) (by
    apply top_unique
    rw [← A.cover]
    exact iSup_le (fun i => le_iSup (fun j : ULift.{u} (Fin (r+1)) => A.U j.down) ⟨i⟩))

private theorem extCover (f g : Y ⟶ Z)
    (h : ∀ i, (A.U i).ι ≫ f = (A.U i).ι ≫ g) : f = g := by
  apply A.coverU.hom_ext
  intro i
  exact h (ULift.down i)

private theorem glueCover (f : ∀ i, (A.U i).toScheme ⟶ Z)
    (h : ∀ i j, pullback.fst (A.U i).ι (A.U j).ι ≫ f i =
        pullback.snd (A.U i).ι (A.U j).ι ≫ f j) :
    ∃ F : Y ⟶ Z, ∀ i, (A.U i).ι ≫ F = f i := by
  let m : ∀ i, A.coverU.obj i ⟶ Z := fun i => f (ULift.down i)
  have hc : ∀ i j, pullback.fst (A.coverU.map i) (A.coverU.map j) ≫ m i =
      pullback.snd (A.coverU.map i) (A.coverU.map j) ≫ m j :=
    fun i j => h (ULift.down i) (ULift.down j)
  exact ⟨A.coverU.glueMorphisms m hc,fun i => A.coverU.ι_glueMorphisms m hc (ULift.up i)⟩

/-- The maps on the standard opens agree over their pairwise fibre products.
The resulting map acts by the same formula on every test scheme. -/
theorem glueScale (h : t = v * s^(r+1)) (hs : s ≠ 0) :
    ∃ f : Y ⟶ Z, A.Transforms B s f := by
  choose x hx using A.charts
  choose f hf hu using fun i => A.localMap B h hs (hx i)
  have compat (i j : Fin (r+1)) :
      pullback.fst (A.U i).ι (A.U j).ι ≫ f i =
        pullback.snd (A.U i).ι (A.U j).ι ≫ f j := by
    let a := pullback.fst (A.U i).ι (A.U j).ι
    let b := pullback.snd (A.U i).ι (A.U j).ι
    refine A.compatible B hs (A.pull (hx i) a) (A.pull (hx j) b)
      pullback.condition ?_ ?_ (B.restrictScale (hu i) a) (B.restrictScale (hu j) b)
    · rw [Category.assoc, hf, Category.assoc]
    · rw [Category.assoc, hf, Category.assoc]
  obtain ⟨F,H⟩ := A.glueCover f compat
  refine ⟨F,?_,?_⟩
  · apply A.extCover
    intro i
    change (A.U i).ι ≫ F ≫ ρ = (A.U i).ι ≫ π
    rw [← Category.assoc, H, hf]
  · intro T g i y hy
    obtain ⟨a,rfl⟩ := A.factor hy
    have e := A.uniqueTuple hy (A.pull (hx i) a)
    rw [e, Category.assoc a (A.U i).ι F, H]
    exact B.restrictScale (hu i) a

private theorem composite {f : Y ⟶ Z} {g : Z ⟶ Y} (hs : s ≠ 0)
    (hf : A.Transforms B s f) (hg : B.Transforms A s⁻¹ g) : f ≫ g = 𝟙 Y := by
  apply A.extCover
  intro i
  change (A.U i).ι ≫ f ≫ g = (A.U i).ι ≫ 𝟙 Y
  rw [Category.comp_id, ← Category.assoc]
  obtain ⟨x,hx⟩ := A.charts i
  have H := hg.2 (hf.2 hx)
  rw [Category.assoc _ f ρ, hf.1, scale_inv _ _ hs] at H
  refine A.determines H hx ?_ ?_ ?_
  · rw [Category.assoc, hg.1, Category.assoc, hf.1]
  · rw [A.normalized hx]
    exact isUnit_one
  · intro k
    rw [A.normalized hx, one_mul]

include A B in
/-- Diagonal scaling by s gives an isomorphism over the common base field. -/
theorem scaleIso (h : t = v * s^(r+1)) (hs : s ≠ 0) :
    ∃ e : Y ≅ Z, e.hom ≫ ρ = π := by
  obtain ⟨f,hf⟩ := A.glueScale B h hs
  have h' : v = t * (s⁻¹)^(r+1) := by
    rw [h, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs), mul_one]
  obtain ⟨g,hg⟩ := B.glueScale A h' (inv_ne_zero hs)
  have he : A.Transforms B (s⁻¹)⁻¹ f := by rw [inv_inv]; exact hf
  exact ⟨⟨f,g,A.composite B hs hf hg,B.composite A (inv_ne_zero hs) hg he⟩,hf.1⟩

end Atlas
end OrbifoldMordell.ChartTest
