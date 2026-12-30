import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.Tactic

namespace OrbifoldMordell

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u
variable {L : Type u} [Field L] {X C : Scheme.{u}}

/-- Sections after base change to L are the L-rational points. -/
abbrev RationalSection {X : Scheme.{u}} (π : X ⟶ Spec (.of L)) :=
  {s : Spec (.of L) ⟶ X // s ≫ π = 𝟙 _}

/-- Underlying point of the scheme determined by a rational section. -/
noncomputable def sectionPoint {π : X ⟶ Spec (.of L)} (P : RationalSection π) : X :=
  P.val.base (IsLocalRing.closedPoint L)

/-- A rational section over a field has closed image, even though the
underlying space of a curve generally has nonclosed points. -/
theorem sectionPoint_closed {π : X ⟶ Spec (.of L)} (P : RationalSection π) :
    IsClosed ({sectionPoint P} : Set X) := by
  haveI : Subsingleton (Spec (CommRingCat.of L)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum L))
  haveI := isClosedImmersion_of_comp_eq_id π P.val P.property
  have hr : Set.range P.val.base = {sectionPoint P} := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact congrArg P.val.base (Subsingleton.elim _ _)
    · rintro rfl
      exact ⟨_, rfl⟩
  rw [← hr]
  exact P.val.isClosedEmbedding.isClosed_range

def projectSection (f : X ⟶ C) (π : C ⟶ Spec (.of L)) (P : RationalSection (f ≫ π)) :
    RationalSection π := ⟨P.val ≫ f, by simpa [Category.assoc] using P.property⟩

/-- The last density step of A over a single field L. For a dominant morphism
to a nontrivial irreducible scheme, a finite image on L-points precludes
Zariski density of the L-points of the total space. -/
theorem not_dense_of_finite_projected_sections [IrreducibleSpace C] [Nontrivial C]
    (f : X ⟶ C) [IsDominant f] (π : C ⟶ Spec (.of L))
    (hf : (Set.range (projectSection f π)).Finite) :
    ¬ Dense (Set.range (sectionPoint (π := f ≫ π))) := by
  classical
  let B : Set C := ⋃ P ∈ Set.range (projectSection f π), {sectionPoint P}
  have hB : IsClosed B := hf.isClosed_biUnion (fun P _ => sectionPoint_closed P)
  have misses : genericPoint C ∉ B := by
    intro hg
    obtain ⟨P, _, hP⟩ := Set.mem_iUnion₂.mp hg
    have hc : IsClosed ({genericPoint C} : Set C) := by
      rw [Set.mem_singleton_iff.mp hP]
      exact sectionPoint_closed P
    have hall := (genericPoint_closure C).symm.trans hc.closure_eq
    obtain ⟨c, hc'⟩ := exists_ne (genericPoint C)
    exact hc' (show c ∈ ({genericPoint C} : Set C) from hall ▸ Set.mem_univ c)
  intro dense
  have him := f.denseRange.dense_image f.base.hom.continuous dense
  apply misses
  apply closure_minimal _ hB (him (genericPoint C))
  rintro _ ⟨_, ⟨P, rfl⟩, rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨projectSection f π P, Set.mem_range_self _, rfl⟩

end OrbifoldMordell
