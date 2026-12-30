import OrbifoldMordell.GlobalFibres

namespace OrbifoldMordell

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Classical

variable {K : Type u} [Field K] {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of K))

include π in
omit [IsIntegral C] in
theorem residue_charZero [CharZero K] (x : C) : CharZero (C.residueField x) := by
  let a : K →+* C.residueField x := (Spec.preimage (C.fromSpecResidueField x ≫ π)).hom
  letI : Algebra K (C.residueField x) := a.toAlgebra
  exact charZero_of_injective_algebraMap (algebraMap K (C.residueField x)).injective

/-- The arithmetic and geometric generic fibres in (2.3) use one
parameter s on C. At each closed place the embedding into Laurent
series comes from a disk over an algebraic closure of its residue field. -/
theorem exists_branchFamily_with_local_data [NumberField K]
    (D : Boundary C) {g p q : ℕ} (hC : CurveHypotheses π D g)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    letI := functionScalars π
    ∀ B : ℕ, ∃ m ≥ B, 0 < m ∧ m.Coprime (p*q) ∧
      ∃ s : C.functionField, ExactZeros D m s ∧ s ∉ (algebraMap K C.functionField).range ∧
        let ρ := branchFamily p q s
        GeometricallyIntegral ρ ∧ IsSmooth ρ ∧ DegreeHypersurface ρ (p*q-1) (p*q) ∧
          IsotrivialGeneric (K := K) ρ ∧
          ∀ x : ClosedPlace C,
            let κ := C.residueField x.val
            ∃ A : CurveExpansion π x (algebraMap κ (AlgebraicClosure κ)),
              let ψ := pullback.snd ρ (Spec.map (CommRingCat.ofHom A.fieldMap))
              (x ∈ D.support → localDegrees ψ = {e : ℕ | 0 < e ∧ (p ∣ e ∨ q ∣ e)} ∧
                IsLeast (localDegrees ψ) p ∧ p ∈ closedDegrees ψ ∧ q ∈ closedDegrees ψ) ∧
              (x ∉ D.support → IsLeast (localDegrees ψ) 1 ∧ 1 ∈ closedDegrees ψ) ∧
              ∀ n : ℕ, (∀ j ∈ closedDegrees ψ, n ∣ j) → n ∣ 1 := by
  letI := functionScalars π
  intro B
  obtain ⟨m,hB,hm,hc,s,hs,hn,hi,hsm,hdeg,hiso⟩ := exists_branchFamily π D hC hp hq B
  refine ⟨m,hB,hm,hc,s,hs,hn,hi,hsm,hdeg,hiso,?_⟩
  have h1 : s ≠ 1 := fun e => hn ⟨1,(map_one _).trans e.symm⟩
  obtain ⟨hpr,hsm',_,hd,_⟩ := hC
  intro x κ
  haveI : CharZero κ := residue_charZero π x.val
  obtain ⟨A⟩ := curve_expansion π hd x (algebraMap κ (AlgebraicClosure κ))
  refine ⟨A,?_⟩
  by_cases hx : x ∈ D.support
  · obtain ⟨he,hmin,hp',hq',hg⟩ := branchFamily_marked hp hq hpq hs.1 h1 A.fieldMap hm hc
      (A.marked_order hs hx)
    exact ⟨fun _ => ⟨he,hmin,hp',hq'⟩,fun h => (h hx).elim,hg⟩
  · have H := branchFamily_away hp hq hpq hs.1 h1 A.fieldMap (A.away_order hd hs hx)
    exact ⟨fun h => (hx h).elim,fun _ => H,fun _ h => h 1 H.2⟩

end OrbifoldMordell
