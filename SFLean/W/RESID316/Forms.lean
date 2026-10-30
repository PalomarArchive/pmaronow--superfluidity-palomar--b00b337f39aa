module

public import SFLean.W.THW007.Core
public import SFLean.W.THW005.FormDomain
public import SFLean.Full.Operators.FormAssembly
public import SFLean.Full.Operators.Fix.Reuse.OPW064.PairAlgebra

@[expose] public section

noncomputable section
open Set
open scoped BigOperators

namespace SFLean.Full.W.RESID316
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007

theorem parseval_on_span_closure {H κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v : κ → H)
    (hv : Orthonormal ℂ v) (u : H)
    (hu : u ∈ (Submodule.span ℂ (range v)).topologicalClosure) :
    HasSum (fun k => ‖inner ℂ (v k) u‖ ^ 2) (‖u‖ ^ 2) := by
  let K := (Submodule.span ℂ (range v)).topologicalClosure
  let w : κ → K := fun k =>
    ⟨v k, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self k))⟩
  have hw : Orthonormal ℂ w := by
    classical
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp hv
  have ht : (Submodule.span ℂ (range w))ᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro z hz
    have hi (k : κ) : inner ℂ (v k) (z : H) = 0 :=
      (Submodule.mem_orthogonal _ _).mp hz (w k)
        (Submodule.subset_span (mem_range_self k))
    have hs : Submodule.span ℂ (range v) ≤ (innerSL ℂ (z : H)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact inner_eq_zero_symm.mpr (hi k)
    have hK : K ≤ (innerSL ℂ (z : H)).ker :=
      (Submodule.span ℂ (range v)).topologicalClosure_minimal hs
        (innerSL ℂ (z : H)).isClosed_ker
    exact Subtype.ext (inner_self_eq_zero.mp (hK z.property))
  let B := HilbertBasis.mkOfOrthogonalEqBot hw ht
  let u' : K := ⟨u, hu⟩
  have h := Complex.hasSum_re (B.hasSum_inner_mul_inner u' u')
  have he (k : κ) : (inner ℂ u' (B k) * inner ℂ (B k) u').re =
      ‖inner ℂ (v k) u‖ ^ 2 := by
    rw [show B k = w k from congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hw ht) k]
    change (inner ℂ u (v k) * inner ℂ (v k) u).re = _
    rw [← inner_conj_symm u (v k), mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simpa only [he, show (inner ℂ u' u').re = ‖u‖ ^ 2 from
    (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm] using h

theorem finite_weak_energy {g : Geometry} {j : ℕ} {O : Set Point} {κ : Type*}
    (a : ℝ) (ha : 0 ≤ a) (v : κ → Jet g j) (E : κ → ℝ)
    (hv : Orthonormal ℂ (fun k => (v k).1))
    (hd : ∀ k, v k ∈ formDomain g (-1) j O false)
    (he : ∀ k, ∀ u ∈ formDomain g (-1) j O false,
      (a : ℂ) * (∑ p, inner ℂ (u.2 p) ((v k).2 p)) =
        (E k : ℂ) * inner ℂ u.1 (v k).1)
    (u : Jet g j) (hu : u ∈ formDomain g (-1) j O false) (s : Finset κ) :
    ∑ k ∈ s, E k * ‖inner ℂ (v k).1 u.1‖ ^ 2 ≤ a * kinetic u := by
  classical
  let Q := (SFLean.Full.W.THW005.domainSubmodule g (-1) j O false).comap
    (jetEquiv g j).toLinearMap
  let q := fun w : HilbertJet g j => a * SFLean.Full.Operators.kinetic w
  let b := fun w z : HilbertJet g j =>
    (a : ℂ) * SFLean.Full.Operators.kineticPair w z
  have hb : SFLean.Full.Operators.FormPairLaws (Q : Set _) b q := by
    have h := SFLean.Full.Operators.kineticPairLaws (Q : Set (HilbertJet g j))
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w hw
      dsimp [b, q]
      rw [h.1 w hw, Complex.ofReal_mul]
    · intro w hw z hz
      dsimp [b]
      rw [h.2.1 w hw z hz]
      simp
    · intro w hw z hz y hy
      dsimp [b]
      rw [h.2.2.1 w hw z hz y hy, mul_add]
    · intro c w hw z hz
      dsimp [b]
      rw [h.2.2.2 c w hw z hz]
      ring
  let e : s → Q := fun k =>
    ⟨(jetEquiv g j).symm (v k), by
      change jetEquiv g j ((jetEquiv g j).symm (v k)) ∈ formDomain g (-1) j O false
      simpa using hd k⟩
  let u' : Q := ⟨(jetEquiv g j).symm u, by
    change jetEquiv g j ((jetEquiv g j).symm u) ∈ formDomain g (-1) j O false
    simpa using hu⟩
  have hscalar (k : s) : SFLean.Full.Operators.scalar (e k : HilbertJet g j) =
      (v k).1 := congrArg Prod.fst ((jetEquiv g j).apply_symm_apply (v k))
  have hscalaru : SFLean.Full.Operators.scalar (u' : HilbertJet g j) = u.1 :=
    congrArg Prod.fst ((jetEquiv g j).apply_symm_apply u)
  have ho : Orthonormal ℂ (fun k => SFLean.Full.Operators.scalar
      (e k : HilbertJet g j)) := by
    simpa only [hscalar, Function.comp_def] using
      hv.comp (fun k : s => k.val) Subtype.val_injective
  have hweak (k : s) (w : Q) : b w (e k) = (E k : ℂ) *
      inner ℂ (SFLean.Full.Operators.scalar (w : HilbertJet g j))
        (SFLean.Full.Operators.scalar (e k : HilbertJet g j)) := by
    have h := he k (jetEquiv g j w) w.property
    change (a : ℂ) * (∑ p, inner ℂ ((jetEquiv g j w).2 p)
      ((jetEquiv g j ((jetEquiv g j).symm (v k))).2 p)) = _
    rw [(jetEquiv g j).apply_symm_apply]
    exact h
  have hr := SFLean.Full.Operators.Fix.Reuse.OPW064.projection_remainder Q hb e
    (fun k => E k) ho hweak u'
  have hn : 0 ≤ q (u' - ∑ k, inner ℂ
      (SFLean.Full.Operators.scalar (e k : HilbertJet g j))
      (SFLean.Full.Operators.scalar (u' : HilbertJet g j)) • e k) :=
    mul_nonneg ha (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [hr] at hn
  have hqu : q u' = a * kinetic u := by
    change a * kinetic (jetEquiv g j ((jetEquiv g j).symm u)) = _
    rw [(jetEquiv g j).apply_symm_apply]
  rw [hqu] at hn
  have hh := sub_nonneg.mp hn
  simp only [hscalar, hscalaru] at hh
  rw [Finset.sum_coe_sort s (fun k => E k * ‖inner ℂ (v k).1 u.1‖ ^ 2)] at hh
  exact hh

end SFLean.Full.W.RESID316
