module

public import SFLean.Full.Operators.Fix.Reuse.OPW064.PairAlgebra
public import Mathlib.Analysis.InnerProductSpace.Completion

@[expose] public section

noncomputable section
set_option autoImplicit false
open Filter Set
open scoped BigOperators Topology ComplexConjugate
open SFLean.Full.Operators

namespace SFLean.Full.Operators.Fix.Reuse.OPW064

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype ι]

theorem parseval_on_complete_closure [CompleteSpace H]
    (e : ℕ → H) (ho : Orthonormal ℂ e) (v : H)
    (hv : v ∈ (Submodule.span ℂ (range e)).topologicalClosure) :
    HasSum (fun i => ‖inner ℂ (e i) v‖ ^ 2) (‖v‖ ^ 2) := by
  let K := (Submodule.span ℂ (range e)).topologicalClosure
  let e' : ℕ → K := fun i =>
    ⟨e i, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self i))⟩
  have ho' : Orthonormal ℂ e' := by
    rw [orthonormal_iff_ite]
    intro i j
    exact orthonormal_iff_ite.mp ho i j
  have ht : (Submodule.span ℂ (range e'))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro w hw
    have hz : ∀ i, inner ℂ (e i) (w : H) = 0 := fun i =>
      (Submodule.mem_orthogonal _ _).mp hw (e' i)
        (Submodule.subset_span (mem_range_self i))
    have hs : Submodule.span ℂ (range e) ≤ (innerSL ℂ (w : H)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact inner_eq_zero_symm.mpr (hz i)
    have hK : K ≤ (innerSL ℂ (w : H)).ker :=
      (Submodule.span ℂ (range e)).topologicalClosure_minimal hs
        (innerSL ℂ (w : H)).isClosed_ker
    have hw0 : inner ℂ (w : H) (w : H) = 0 := hK w.property
    change w = 0
    exact Subtype.ext (inner_self_eq_zero.mp hw0)
  let B := HilbertBasis.mkOfOrthogonalEqBot ho' ht
  let v' : K := ⟨v, hv⟩
  have h := Complex.hasSum_re (B.hasSum_inner_mul_inner v' v')
  have he : ∀ i, (inner ℂ v' (B i) * inner ℂ (B i) v').re =
      ‖inner ℂ (e i) v‖ ^ 2 := by
    intro i
    rw [show B i = e' i from congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot ho' ht) i]
    change (inner ℂ v (e i) * inner ℂ (e i) v).re = _
    rw [← inner_conj_symm v (e i), mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hend : (inner ℂ v' v').re = ‖v‖ ^ 2 := by
    change (inner ℂ v v).re = _
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  simpa only [he, hend] using h

theorem parseval_on_closure (e : ℕ → H) (ho : Orthonormal ℂ e) (v : H)
    (hv : v ∈ (Submodule.span ℂ (range e)).topologicalClosure) :
    HasSum (fun i => ‖inner ℂ (e i) v‖ ^ 2) (‖v‖ ^ 2) := by
  let f : H →ₗᵢ[ℂ] UniformSpace.Completion H := UniformSpace.Completion.toComplₗᵢ
  have hv' : f v ∈
      (Submodule.span ℂ (range (fun i => f (e i)))).topologicalClosure := by
    have h := (Submodule.span ℂ (range e)).topologicalClosure_map f.toContinuousLinearMap
      (Submodule.mem_map.mpr ⟨v, hv, rfl⟩)
    simpa [Submodule.map_span, ← range_comp'] using h
  have h := parseval_on_complete_closure (fun i => f (e i))
    (ho.comp_linearIsometry f) (f v) hv'
  simpa only [f.inner_map_map, f.norm_map] using h

theorem eigenfamily_lower_on_tail (Q : Submodule ℂ (FormJet H ι))
    {q : FormJet H ι → ℝ} {b : FormJet H ι → FormJet H ι → ℂ}
    (hb : FormPairLaws (Q : Set _) b q) (u : ℕ → Q) (a : ℕ → ℝ)
    (ho : Orthonormal ℂ (fun i => scalar (u i : FormJet H ι)))
    (hc : ∀ v : Q, scalar (v : FormJet H ι) ∈
      (Submodule.span ℂ (range (fun i => scalar (u i : FormJet H ι)))).topologicalClosure)
    (hm : Monotone a)
    (he : ∀ i (v : Q), b v (u i) =
      (a i : ℂ) * inner ℂ (scalar (v : FormJet H ι)) (scalar (u i : FormJet H ι)))
    (c : ℝ) (hl : ∀ v : Q, 0 ≤ q v + c * ‖scalar (v : FormJet H ι)‖ ^ 2)
    (k : ℕ) (v : Q)
    (hv : ∀ i < k, inner ℂ (scalar (u i : FormJet H ι)) (scalar (v : FormJet H ι)) = 0) :
    a k * ‖scalar (v : FormJet H ι)‖ ^ 2 ≤ q v := by
  let mass : ℕ → ℝ := fun n =>
    ∑ i : Fin n, ‖inner ℂ (scalar (u i : FormJet H ι)) (scalar (v : FormJet H ι))‖ ^ 2
  have hmass : Tendsto mass atTop (𝓝 (‖scalar (v : FormJet H ι)‖ ^ 2)) := by
    have h := (parseval_on_closure _ ho _ (hc v)).tendsto_sum_nat
    convert h using 1
    funext n
    exact Fin.sum_univ_eq_sum_range
      (fun i => ‖inner ℂ (scalar (u i : FormJet H ι)) (scalar (v : FormJet H ι))‖ ^ 2) n
  have hbound (n : ℕ) : (a k + c) * mass n ≤
      q v + c * ‖scalar (v : FormJet H ι)‖ ^ 2 := by
    let e : Fin n → Q := fun i => u i
    have ho' : Orthonormal ℂ (fun i => scalar (e i : FormJet H ι)) :=
      ho.comp Fin.val Fin.val_injective
    have he' : ∀ i (w : Q), b w (e i) =
        (a i : ℂ) * inner ℂ (scalar (w : FormJet H ι)) (scalar (e i : FormJet H ι)) :=
      fun i w => he i w
    have hp := hl (v - ∑ i, inner ℂ (scalar (e i : FormJet H ι))
      (scalar (v : FormJet H ι)) • e i)
    have hqproj := projection_remainder Q hb e (fun i => a i) ho' he' v
    have hsproj := scalar_projection_remainder Q e ho' v
    simp only [Submodule.coe_sub] at hp hsproj
    rw [hqproj, hsproj] at hp
    have hs : (a k + c) * mass n ≤
        ∑ i : Fin n, (a i + c) *
          ‖inner ℂ (scalar (e i : FormJet H ι)) (scalar (v : FormJet H ι))‖ ^ 2 := by
      dsimp only [mass]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : (i : ℕ) < k
      · simp only [e, hv i hi, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
      · exact mul_le_mul_of_nonneg_right (add_le_add (hm (Nat.le_of_not_gt hi)) le_rfl)
          (sq_nonneg _)
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    dsimp only [mass, e] at hp hs ⊢
    nlinarith
  have hlimit := hmass.const_mul (a k + c)
  have h := le_of_tendsto hlimit (Filter.Eventually.of_forall hbound)
  nlinarith

end SFLean.Full.Operators.Fix.Reuse.OPW064
