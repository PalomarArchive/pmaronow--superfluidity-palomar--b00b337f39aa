module

public import SFLean.Full.Operators.Foundation

@[expose] public section

/-! Bounded multiplication and closed support conditions in L². -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.OPW016

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem boundedMulMem (c : α → ℂ) (hc : AEStronglyMeasurable c μ)
    (B : ℝ) (hb : ∀ x, ‖c x‖ ≤ B) (f : Lp ℂ 2 μ) :
    MemLp (fun x => c x * f x) 2 μ :=
  (Lp.memLp f).of_le_mul (hc.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))

def boundedMul (c : α → ℂ) (hc : AEStronglyMeasurable c μ)
    (B : ℝ) (hb : ∀ x, ‖c x‖ ≤ B) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (boundedMulMem c hc B hb f).toLp _
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (boundedMulMem c hc B hb (f + g)),
          MemLp.coeFn_toLp (boundedMulMem c hc B hb f),
          MemLp.coeFn_toLp (boundedMulMem c hc B hb g),
          Lp.coeFn_add f g,
          Lp.coeFn_add ((boundedMulMem c hc B hb f).toLp _)
            ((boundedMulMem c hc B hb g).toLp _)] with x h₁ h₂ h₃ h₄ h₅
        simp only [h₁, h₅, h₄, Pi.add_apply, h₂, h₃, mul_add]
      map_smul' := by
        intro z f
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (boundedMulMem c hc B hb (z • f)),
          MemLp.coeFn_toLp (boundedMulMem c hc B hb f),
          Lp.coeFn_smul z f,
          Lp.coeFn_smul z ((boundedMulMem c hc B hb f).toLp _)] with x h₁ h₂ h₃ h₄
        simp only [RingHom.id_apply, h₁, h₄, h₃, Pi.smul_apply, h₂, smul_eq_mul]
        ring }
    B (fun f => by
      change ‖(boundedMulMem c hc B hb f).toLp _‖ ≤ B * ‖f‖
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [MemLp.coeFn_toLp (boundedMulMem c hc B hb f)] with x hx
      rw [hx, norm_mul]
      exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))

theorem boundedMul_coe (c : α → ℂ) (hc : AEStronglyMeasurable c μ)
    (B : ℝ) (hb : ∀ x, ‖c x‖ ≤ B) (f : Lp ℂ 2 μ) :
    boundedMul c hc B hb f =ᵐ[μ] fun x => c x * f x :=
  MemLp.coeFn_toLp (boundedMulMem c hc B hb f)

theorem isClosed_ae_zero (s : Set α) (hs : MeasurableSet s) :
    IsClosed {f : Lp ℂ 2 μ | ∀ᵐ x ∂μ, x ∈ s → f x = 0} := by
  let R : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 (μ.restrict s) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by simpa using Measure.restrict_le_self)
  have he (f : Lp ℂ 2 μ) :
      R f = 0 ↔ ∀ᵐ x ∂μ, x ∈ s → f x = 0 := by
    rw [← ae_restrict_iff' hs]
    have hR : R f =ᵐ[μ.restrict s] f :=
      Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
        (by simpa using Measure.restrict_le_self) f
    constructor
    · intro h
      filter_upwards [hR, Lp.ext_iff.1 h, Lp.coeFn_zero ℂ 2 (μ.restrict s)]
        with x hx hz hz'
      exact hx.symm.trans (hz.trans hz')
    · intro h
      apply Lp.ext
      filter_upwards [hR, h, Lp.coeFn_zero ℂ 2 (μ.restrict s)] with x hx hz hz'
      exact hx.trans (hz.trans hz'.symm)
  have : {f : Lp ℂ 2 μ | ∀ᵐ x ∂μ, x ∈ s → f x = 0} = {f | R f = 0} := by
    ext f
    exact (he f).symm
  rw [this]
  exact isClosed_eq R.continuous continuous_const

end SFLean.Full.W.OPW016
