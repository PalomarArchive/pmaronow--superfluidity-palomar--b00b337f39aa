module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal Topology

namespace SFLean.Full.Contrib.CC01.HalfTrace

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem carrier_basis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Submodule ℂ H) [CompleteSpace S]
    (v : ℕ → H) (hv : Orthonormal ℂ v)
    (hs : (Submodule.span ℂ (Set.range v)).topologicalClosure = S) :
    ∃ e : HilbertBasis ℕ ℂ S, ∀ j, (e j : H) = v j := by
  let w : ℕ → S := fun j => ⟨v j, hs ▸
    (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, rfl⟩))⟩
  have hw : Orthonormal ℂ w := hv.codRestrict S _
  have hz : (Submodule.span ℂ (Set.range w))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hx' : (x : H) ∈ (Submodule.span ℂ (Set.range v))ᗮ := by
      apply (Submodule.mem_orthogonal' _ _).mpr
      have hle : Submodule.span ℂ (Set.range v) ≤ (innerSL ℂ (x : H)).ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        exact (Submodule.mem_orthogonal' _ _).mp hx (w j)
          (Submodule.subset_span ⟨j, rfl⟩)
      exact fun y hy => hle hy
    rw [← Submodule.orthogonal_closure, hs] at hx'
    have h0 : (x : H) = 0 := inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal _ _).mp hx' x x.property)
    simpa only [Submodule.mem_bot] using (Subtype.ext h0 : x = 0)
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot hw hz,
    fun j => by simp [HilbertBasis.coe_mkOfOrthogonalEqBot, w]⟩

theorem integral_sq_norm (f : α → ℂ) (hf : MemLp f 2 μ) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) =
      ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
    hf.aestronglyMeasurable
  simpa only [NNReal.coe_two, ENNReal.coe_two, ENNReal.rpow_two,
    ← Lp.enorm_toLp hf, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h.symm

theorem basis_parseval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) (v : H) :
    ENNReal.ofReal (‖v‖ ^ 2) = ∑' j, ENNReal.ofReal (‖inner ℂ v (e j)‖ ^ 2) := by
  have h : HasSum (fun j => ‖inner ℂ (e j) v‖ ^ 2) (‖v‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, HilbertBasis.repr_apply_apply,
      Real.rpow_two, e.repr.norm_map] using
      lp.hasSum_norm (p := 2) (by norm_num) (e.repr v)
  calc
    _ = ∑' j, ENNReal.ofReal (‖inner ℂ (e j) v‖ ^ 2) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg ‖inner ℂ (e j) v‖)
        h.summable, h.tsum_eq]
    _ = _ := tsum_congr fun j => by rw [norm_inner_symm]

/-- Rowwise Parseval followed by Tonelli, with an explicit countable coefficient law. -/
def KernelTraceStatement (μ : Measure α) [SFinite μ] : Prop :=
  ∀ (S : Submodule ℂ (Lp ℂ 2 μ)) (e : HilbertBasis ℕ ℂ S)
    (k : α → α → ℂ) (w : ℕ → ℂ)
    (hr : ∀ x, MemLp (k x) 2 μ),
    (∀ x, (hr x).toLp (k x) ∈ S) →
    (∀ j, ∀ᵐ x ∂μ,
      inner ℂ ((hr x).toLp (k x)) (e j : Lp ℂ 2 μ) =
        w j * (e j : Lp ℂ 2 μ) x) →
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖k x y‖ ^ 2) ∂μ ∂μ) =
      ∑' j, ENNReal.ofReal (‖w j‖ ^ 2)

theorem kernelTrace [SFinite μ] : KernelTraceStatement μ := by
  intro S e k w hr hS hc
  have hrow (x : α) :
      (∫⁻ y, ENNReal.ofReal (‖k x y‖ ^ 2) ∂μ) =
        ∑' j, ENNReal.ofReal
          (‖inner ℂ ((hr x).toLp (k x)) (e j : Lp ℂ 2 μ)‖ ^ 2) := by
    rw [integral_sq_norm _ (hr x)]
    exact basis_parseval e ⟨(hr x).toLp (k x), hS x⟩
  have he (j : ℕ) :
      (∫⁻ x, ENNReal.ofReal (‖w j * (e j : Lp ℂ 2 μ) x‖ ^ 2) ∂μ) =
        ENNReal.ofReal (‖w j‖ ^ 2) := by
    simp_rw [norm_mul, mul_pow,
      ENNReal.ofReal_mul (sq_nonneg ‖w j‖)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      integral_sq_norm _ (Lp.memLp _)]
    have hn : ‖(Lp.memLp (e j : Lp ℂ 2 μ)).toLp (e j : Lp ℂ 2 μ)‖ = 1 := by
      rw [Lp.toLp_coeFn]
      exact e.orthonormal.norm_eq_one j
    rw [hn]
    simp
  calc
    _ = ∫⁻ x, ∑' j, ENNReal.ofReal (‖w j * (e j : Lp ℂ 2 μ) x‖ ^ 2) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_all_iff.mpr hc] with x hx
      rw [hrow]
      exact tsum_congr fun j => by rw [hx j]
    _ = ∑' j, ∫⁻ x, ENNReal.ofReal (‖w j * (e j : Lp ℂ 2 μ) x‖ ^ 2) ∂μ :=
      lintegral_tsum fun j =>
        (((Lp.aestronglyMeasurable (e j : Lp ℂ 2 μ)).const_mul (w j)).norm.pow 2).aemeasurable.ennreal_ofReal
    _ = _ := tsum_congr he

end SFLean.Full.Contrib.CC01.HalfTrace
