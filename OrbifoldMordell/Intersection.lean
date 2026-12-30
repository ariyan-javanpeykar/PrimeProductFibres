import OrbifoldMordell.GraphDisk
import OrbifoldMordell.ModelBounds

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

/-- All finite sums with repetition, including the empty sum. -/
def degreeSums (A : Finset ℕ) : AddSubmonoid ℕ where
  carrier := {n | DegreeSum A n}
  zero_mem' := ⟨[],by simp, rfl⟩
  add_mem' := by
    rintro a b ⟨l,hl,rfl⟩ ⟨m,hm,rfl⟩
    refine ⟨l ++ m,?_,List.sum_append⟩
    intro x hx
    exact (List.mem_append.mp hx).elim (hl x) (hm x)

section
variable {k : Type u} [Field k] {M : Scheme.{u}} (π : M ⟶ Spec (.of (PowerSeries k)))

/-- Minimal primes over the germ of t recover actual component
lengths of the scheme-theoretic special fibre. -/
theorem fibre_generic_lengths (x : M) [IsNoetherianRing (M.presheaf.stalk x)]
    (A : Finset ℕ) (hA : ∀ m ∈ componentDegrees
      (pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))), m ∈ A) :
    GenericLengthsIn (Ideal.span {fibreParameter π x}) (degreeSums A) := by
  intro P hp hP
  let I := Ideal.span {fibreParameter π x}
  have hf := finite_colengthAt_minimal I P hP
  obtain ⟨y,q,hs,hq⟩ := specialFibre_quotient_at_prime π x P
    ((Ideal.span_singleton_le_iff_mem _).mp hP.1.2)
  let Y := pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))
  have he : Module.length (Y.presheaf.stalk y) (Y.presheaf.stalk y) = colengthAt P I := by
    rw [length_of_surjection q hs,hq,colengthAt]
    unfold I
    rw [Ideal.map_span,Set.image_singleton]
  have hy := genericPoint_of_finite_stalk y (he ▸ hf : Module.length (Y.presheaf.stalk y)
    (Y.presheaf.stalk y) ≠ ⊤)
  have hm := hA (colengthAt P I).toNat ⟨⟨y,hy⟩,he.trans (ENat.coe_toNat hf).symm⟩
  exact ⟨[(colengthAt P I).toNat],by simpa only [List.mem_singleton,forall_eq] using hm,
    List.sum_singleton⟩

/-- On the lifted disk the residue map at its centre is surjective,
since all constants on the base map to the same constants. -/
theorem disk_residue_surjective {e : ℕ} (he : 0 < e)
    (α : Spec (.of (PowerSeries k)) ⟶ M)
    (hα : α ≫ π = Spec.map (CommRingCat.ofHom (ramifyDisk k he))) :
    ∀ c : k, ∃ z, PowerSeries.constantCoeff k ((Scheme.stalkClosedPointTo α).hom z) = c := by
  let R := CommRingCat.of (PowerSeries k)
  have hg : M.presheaf.germ ⊤ _ trivial ≫ Scheme.stalkClosedPointTo α =
      α.appTop ≫ (Scheme.ΓSpecIso R).hom := by
    simpa using Scheme.germ_stalkClosedPointTo α ⊤ trivial
  have H : (Scheme.ΓSpecIso R).inv ≫ π.appTop ≫ M.presheaf.germ ⊤ _ trivial ≫
        Scheme.stalkClosedPointTo α = CommRingCat.ofHom (ramifyDisk k he) := by
    rw [hg, ← Category.assoc π.appTop]
    change (Scheme.ΓSpecIso R).inv ≫ (α ≫ π).appTop ≫ _ = _
    rw [hα, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  intro c
  have hh := congrArg (fun f : R ⟶ R => f.hom (PowerSeries.C k c)) H
  exact ⟨_,(congrArg (PowerSeries.constantCoeff k) (hh.trans (ramifyDisk_C he c))).trans
    (PowerSeries.constantCoeff_C c)⟩

/-- The multisection direction of Lemma 2.1. This proof uses only
properness and regularity, and directly computes a sum of the actual
scheme-theoretic multiplicities without assuming local factoriality. -/
theorem degreeSum_of_regular [IsProper π] (hreg : RegularScheme M)
    (A : Finset ℕ) (hA : ∀ m ∈ componentDegrees
      (pullback π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff k)))), m ∈ A) :
    let η := Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ k))
    ∀ e ∈ localDegrees (pullback.snd π η), DegreeSum A e := by
  intro η e he
  obtain ⟨α,hα⟩ := (localDegree_iff_diskPoint π he.choose).mp he
  let x := α.base (IsLocalRing.closedPoint (PowerSeries k))
  haveI := (hreg x).1
  exact degree_of_regular_disk (hreg x).2 (Scheme.stalkClosedPointTo α).hom
    (disk_residue_surjective π he.choose α hα) (fibreParameter_on_disk π he.choose α hα)
    (fibre_generic_lengths π x A hA)

end
end OrbifoldMordell
