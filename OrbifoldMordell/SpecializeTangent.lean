import OrbifoldMordell.ParameterTangent

namespace OrbifoldMordell

universe u

section Specialize
variable {k A L : Type u} [Field k] [CommRing A] [Field L]

/-- At first order only the constant term and linear coefficient from
the power series base contribute. Thus finitely many elements of the
residue field suffice for all values and derivatives on an affine chart. -/
theorem finite_tangent_values (f : PowerSeries k →+* A) (hf : f.FiniteType)
    (v : A →+* L) (D : TangentAt v) (ht : v (f PowerSeries.X) = 0)
    (hc : ∀ a : k, D.d (f (PowerSeries.C k a)) = 0) :
    letI := (v.comp (f.comp (PowerSeries.C k))).toAlgebra
    ∃ B : Subalgebra k L, B.FG ∧ ∀ x : A, v x ∈ B ∧ D.d x ∈ B := by
  letI := (v.comp (f.comp (PowerSeries.C k))).toAlgebra
  letI := f.toAlgebra
  haveI : Algebra.FiniteType (PowerSeries k) A := hf
  obtain ⟨s,hs,he⟩ := Subalgebra.fg_def.mp
    (Algebra.FiniteType.out (R := PowerSeries k) (A := A))
  let T := insert (D.d (f PowerSeries.X)) (v '' s ∪ D.d '' s)
  let B := Algebra.adjoin k T
  have hxt : D.d (f PowerSeries.X) ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
  have heq (r : PowerSeries k) : ∃ y, r = PowerSeries.C k (PowerSeries.constantCoeff k r)
      + PowerSeries.X * y := by
    obtain ⟨y,hy⟩ := PowerSeries.X_dvd_iff.mpr (show PowerSeries.constantCoeff k
      (r - PowerSeries.C k (PowerSeries.constantCoeff k r)) = 0 by
        rw [map_sub,PowerSeries.constantCoeff_C,sub_self])
    exact ⟨y,sub_eq_iff_eq_add'.mp hy⟩
  have hv (r : PowerSeries k) : v (f r) = algebraMap k L (PowerSeries.constantCoeff k r) := by
    obtain ⟨y,hy⟩ := heq r
    conv_lhs => rw [hy,map_add,map_add,map_mul,map_mul,ht,zero_mul,add_zero]
    rfl
  refine ⟨B,Subalgebra.fg_def.mpr ⟨T,((hs.image v).union (hs.image D.d)).insert _,rfl⟩,?_⟩
  intro a
  have h : a ∈ Algebra.adjoin (PowerSeries k) s := by rw [he]; trivial
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    exact ⟨Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Or.inl ⟨x,hx,rfl⟩)),
      Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Or.inr ⟨x,hx,rfl⟩))⟩
  | algebraMap r =>
    change v (f r) ∈ B ∧ D.d (f r) ∈ B
    refine ⟨by rw [hv]; exact B.algebraMap_mem _,?_⟩
    obtain ⟨y,hy⟩ := heq r
    rw [hy,map_add,D.add,hc,map_mul,D.mul,ht,zero_mul,zero_add,zero_add,hv]
    exact B.mul_mem hxt (B.algebraMap_mem _)
  | add x y _ _ hx hy =>
    rw [map_add,D.add]
    exact ⟨B.add_mem hx.1 hy.1,B.add_mem hx.2 hy.2⟩
  | mul x y _ _ hx hy =>
    rw [map_mul,D.mul]
    exact ⟨B.mul_mem hx.1 hy.1,B.add_mem (B.mul_mem hx.1 hy.2) (B.mul_mem hx.2 hy.1)⟩

private theorem k_specialization [IsAlgClosed k] (B : Type u) [CommRing B]
    [Nontrivial B] [Algebra k B] [Algebra.FiniteType k B] :
    Nonempty (B →ₐ[k] k) := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal B
  letI := Ideal.Quotient.field I
  haveI : FiniteDimensional k (B ⧸ I) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ I)
  exact ⟨(IsAlgClosed.lift : (B ⧸ I) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k I)⟩

/-- The derivative of a function vanishes on the square of the kernel.
If w has derivative one at a zero, its class stays nonzero after localizing. -/
theorem TangentAt.detect_parameter {v : A →+* L} (D : TangentAt v) {w : A}
    (hw : v w = 0) (hd : D.d w = 1) (a : A)
    (h : a*w ∈ (RingHom.ker v)^2) : v a = 0 := by
  have H : D.d (a*w) = 0 := by
    rw [sq] at h
    refine Submodule.smul_induction_on (p := fun y => D.d y = 0) h ?_ ?_
    · intro r hr b hb
      rw [smul_eq_mul,D.mul,RingHom.mem_ker.mp hr,RingHom.mem_ker.mp hb,zero_mul,mul_zero,add_zero]
    · intro x y hx hy
      rw [D.add,hx,hy,add_zero]
  rwa [D.mul,hw,hd,mul_one,mul_zero,add_zero] at H

/-- Specialize an arbitrary residue field and a first-order vector
simultaneously. The resulting k-point still detects the parameter w. -/
theorem specialize_tangent [IsAlgClosed k]
    (f : PowerSeries k →+* A) (hf : f.FiniteType)
    (v : A →+* L) (D : TangentAt v) (ht : v (f PowerSeries.X) = 0)
    (hc : ∀ a : k, D.d (f (PowerSeries.C k a)) = 0)
    (w : A) (hw : v w = 0) (hd : D.d w = 1) :
    ∃ g : A →+* k, g.comp f = PowerSeries.constantCoeff k ∧ g w = 0 ∧
      (∀ a, a*w ∈ (RingHom.ker g)^2 → g a = 0) := by
  letI := (v.comp (f.comp (PowerSeries.C k))).toAlgebra
  obtain ⟨B,hB,H⟩ := finite_tangent_values f hf v D ht hc
  haveI := B.fg_iff_finiteType.mp hB
  obtain ⟨e⟩ := k_specialization (k := k) B
  let v' := v.codRestrict B (fun a => (H a).1)
  let d' (a) : B := ⟨D.d a,(H a).2⟩
  let g := e.toRingHom.comp v'
  have hg (a) : g a = e (v' a) := rfl
  have ha (a b) : d' (a+b) = d' a + d' b := Subtype.ext (D.add a b)
  have hp (a b) : d' (a*b) = v' a * d' b + d' a * v' b := Subtype.ext (D.mul a b)
  let E : TangentAt g :=
    { d := fun a => e (d' a)
      add := fun a b => by rw [ha,map_add]
      mul := fun a b => by rw [hp,map_add,map_mul,map_mul,hg,hg] }
  have hw' : g w = 0 := by rw [hg,show v' w = 0 from Subtype.ext hw,map_zero]
  have hd' : E.d w = 1 := by
    change e (d' w) = 1
    rw [show d' w = 1 from Subtype.ext hd,map_one]
  refine ⟨g,?_,hw',E.detect_parameter hw' hd'⟩
  apply RingHom.ext
  intro r
  have hv : v (f r) = algebraMap k L (PowerSeries.constantCoeff k r) := by
    obtain ⟨y,hy⟩ := PowerSeries.X_dvd_iff.mpr (show PowerSeries.constantCoeff k
      (r - PowerSeries.C k (PowerSeries.constantCoeff k r)) = 0 by
        rw [map_sub,PowerSeries.constantCoeff_C,sub_self])
    conv_lhs => rw [sub_eq_iff_eq_add'.mp hy,map_add,map_add,map_mul,map_mul,ht,zero_mul,add_zero]
    rfl
  rw [RingHom.comp_apply,hg,show v' (f r) = algebraMap k B (PowerSeries.constantCoeff k r)
    from Subtype.ext hv,e.commutes]
  rfl

end Specialize

end OrbifoldMordell
