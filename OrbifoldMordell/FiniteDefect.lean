import OrbifoldMordell.CurveLocal

namespace OrbifoldMordell

section
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- The image of U in E/V is finite dimensional. We use this to
keep track of finitely many principal parts of rational functions. -/
def FiniteDefect (U V : Submodule K E) : Prop := (U.map V.mkQ).FG

variable {U V W : Submodule K E}

theorem fg_down {U V : Submodule K E} (h : U ≤ V) (hf : V.FG) : U.FG := by
  haveI := isNoetherian_of_fg_of_noetherian _ hf
  haveI := isNoetherian_of_le h
  exact Module.Finite.iff_fg.mp inferInstance

theorem FiniteDefect.of_le_sup (h : U ≤ V ⊔ W) (hw : W.FG) : FiniteDefect U V := by
  apply fg_down _ (hw.map V.mkQ)
  rw [Submodule.map_le_iff_le_comap,Submodule.comap_map_eq,Submodule.ker_mkQ,sup_comm]
  exact h

theorem FiniteDefect.of_le (h : U ≤ V) : FiniteDefect U V :=
  .of_le_sup (h.trans le_sup_left) Submodule.fg_bot

theorem FiniteDefect.mono_left (h : FiniteDefect V W) (hu : U ≤ V) : FiniteDefect U W :=
  fg_down (Submodule.map_mono hu) h

/-- Finitely many representatives may be chosen inside U itself. -/
theorem FiniteDefect.representatives (h : FiniteDefect U V) :
    ∃ T : Submodule K E, T.FG ∧ T ≤ U ∧ U ≤ V ⊔ T := by
  obtain ⟨n,f,hf⟩ := Submodule.fg_iff_exists_fin_generating_family.mp h
  have H (i : Fin n) : ∃ v ∈ U, V.mkQ v = f i := by
    have H' : f i ∈ U.map V.mkQ := hf ▸ Submodule.subset_span (Set.mem_range_self i)
    exact H'
  choose g hg he using H
  refine ⟨Submodule.span K (Set.range g),Submodule.fg_span (Set.finite_range _),
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hg),?_⟩
  have heq : (Submodule.span K (Set.range g)).map V.mkQ = U.map V.mkQ := by
    rw [Submodule.map_span,← Set.range_comp,show V.mkQ ∘ g = f from funext he,hf]
  have hle := Submodule.map_le_iff_le_comap.mp heq.ge
  rwa [Submodule.comap_map_eq,Submodule.ker_mkQ,sup_comm] at hle

theorem FiniteDefect.trans (h : FiniteDefect U V) (h' : FiniteDefect V W) : FiniteDefect U W := by
  obtain ⟨A,ha,_,hle⟩ := h.representatives
  obtain ⟨B,hb,_,hle'⟩ := h'.representatives
  apply FiniteDefect.of_le_sup _ (hb.sup ha)
  rw [← sup_assoc]
  exact hle.trans (sup_le_sup_right hle' _)

theorem FiniteDefect.restrict (h : FiniteDefect U V) : FiniteDefect U (U ⊓ V) := by
  obtain ⟨A,ha,hA,hle⟩ := h.representatives
  apply FiniteDefect.of_le_sup _ ha
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (hle hx)
  exact Submodule.mem_sup.mpr ⟨y,⟨by simpa using U.sub_mem hx (hA hz),hy⟩,z,hz,rfl⟩

theorem FiniteDefect.mono_right (h : FiniteDefect U V) (hw : V ≤ W) : FiniteDefect U W :=
  h.trans (.of_le hw)

theorem FiniteDefect.inf (h : FiniteDefect U V) (h' : FiniteDefect U W) :
    FiniteDefect U (V ⊓ W) :=
  h.restrict.trans (((h'.mono_left inf_le_left).restrict).mono_right
    (inf_le_inf_right _ inf_le_right))

theorem FiniteDefect.sup (h : FiniteDefect V U) (h' : FiniteDefect W U) :
    FiniteDefect (V ⊔ W) U := by
  unfold FiniteDefect
  rw [Submodule.map_sup]
  exact Submodule.FG.sup h h'

theorem FiniteDefect.biInf {ι : Type*} (s : Finset ι) (V : ι → Submodule K E)
    (h : ∀ i ∈ s, FiniteDefect U (V i)) : FiniteDefect U (⨅ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (FiniteDefect.of_le (show U ≤ ⊤ from le_top))
  | insert i s _ ih =>
    rw [← Finset.inf_eq_iInf,Finset.inf_insert,Finset.inf_eq_iInf]
    exact (h i (Finset.mem_insert_self _ _)).inf (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Once a filtration has filled the finite-dimensional image in E/V,
each further jump in U can be realized by an element lying in V. -/
theorem FiniteDefect.eventual_jumps (h : FiniteDefect U V) (L : ℕ → Submodule K E)
    (hl : Monotone L)
    (hjump : ∃ M : ℕ, ∀ n ≥ M, ∃ f ∈ U, f ∈ L (n+1) ∧ f ∉ L n) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ f ∈ V, f ∈ L (n+1) ∧ f ∉ L n := by
  let W := U.map V.mkQ
  haveI : IsNoetherian K W := isNoetherian_of_fg_of_noetherian W h
  let A : ℕ →o Submodule K W :=
    { toFun := fun n => ((U ⊓ L n).map V.mkQ).comap W.subtype
      monotone' := fun _ _ he => Submodule.comap_mono (Submodule.map_mono (inf_le_inf_left _ (hl he))) }
  obtain ⟨B,hB⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian K W) A
  obtain ⟨M,hM⟩ := hjump
  refine ⟨max M B,fun n hn => ?_⟩
  obtain ⟨f,hf,hf',hf''⟩ := hM n (le_of_max_le_left hn)
  let a : W := ⟨V.mkQ f,⟨f,hf,rfl⟩⟩
  have ha : a ∈ A (n+1) := show V.mkQ f ∈ (U ⊓ L (n+1)).map V.mkQ from
    ⟨f,⟨hf,hf'⟩,rfl⟩
  have hbn := le_of_max_le_right hn
  rw [← hB _ (by omega),hB n hbn] at ha
  obtain ⟨g,hg,he⟩ := (show V.mkQ f ∈ (U ⊓ L n).map V.mkQ from ha)
  refine ⟨f-g,?_,(L _).sub_mem hf' (hl (Nat.le_succ n) hg.2),fun hfg => ?_⟩
  · rw [← Submodule.ker_mkQ V,LinearMap.mem_ker,map_sub,he,sub_self]
  · exact hf'' (by simpa using (L n).add_mem hfg hg.2)

end
end OrbifoldMordell
