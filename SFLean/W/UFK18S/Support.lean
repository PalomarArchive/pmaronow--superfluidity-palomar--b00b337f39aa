module

public import SFLean.W.UFK18S.KernelFacts
public import SFLean.W.UFK18S.KernelAction
public import SFLean.Full.Contrib.UFK18S.Residuals
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK18S

open Contrib.BHYP

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)

omit [Fintype ι] [DecidableEq ι] in
theorem periodicBridge_start (κ : ι → ℝ) (t : Defs.Paths.Duration)
    (x : Periodic ι L) (Y : Euclidean ι) (noise : ι → Defs.Paths.Noise) :
    periodicProject ι L (fun i => bridgePoint ι κ t
      (WithLp.toLp 2 (periodicRepresentative ι L x)) Y noise Defs.Paths.zeroTime i) = x := by
  have hzero (ω : Defs.Paths.Noise) : Defs.Paths.bridge ω Defs.Paths.zeroTime = 0 := by
    have hw := (Defs.Paths.OAIBridge.gaussian_series.2.2 ω).1
    change Defs.Paths.wienerPath ω Defs.Paths.zeroTime -
      Defs.Paths.wienerPath ω Defs.Paths.oneTime * 0 = 0
    simpa only [mul_zero, sub_zero] using hw
  funext i
  change ((periodicRepresentative ι L x i +
    0 * (Y i - periodicRepresentative ι L x i) +
    Real.sqrt (2 * κ i * t.val) * Defs.Paths.bridge (noise i) Defs.Paths.zeroTime : ℝ) :
      AddCircle L.val) = x i
  rw [hzero]
  simp only [zero_mul, mul_zero, add_zero]
  exact AddCircle.coe_equivIco (hp := ⟨L.property⟩) (p := L.val) (a := 0) (y := x i)

omit [DecidableEq ι] in
theorem periodicKernel_zero_off_left (κ : ι → ℝ) (G : Set (Periodic ι L))
    (V : Periodic ι L → ℝ) (t : Defs.Paths.Duration) (x y : Periodic ι L)
    (hx : x ∉ G) : periodicKernel ι L κ G V t x y = 0 := by
  have hw (k : ι → ℤ) (noise : ι → Defs.Paths.Noise) :
      pathWeight G V t (fun s => periodicProject ι L (fun i => bridgePoint ι κ t
        (WithLp.toLp 2 (periodicRepresentative ι L x))
        (WithLp.toLp 2 (fun i => periodicRepresentative ι L y i + L.val*(k i : ℝ)))
        noise s i)) = 0 := by
    apply ite_eq_right
    intro h
    have he := h Defs.Paths.zeroTime
    exact hx (by simpa only [periodicBridge_start] using he)
  have hm : periodicMass ι L κ G V t x y = 0 := by
    simp only [periodicMass, hw, integral_zero, mul_zero, ENNReal.ofReal_zero, tsum_zero]
  simp [periodicKernel, hm]

theorem periodicKernel_product_integrable (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V : Periodic ι L → ℝ) (hV : Measurable V)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |V x| ≤ M)
    (s t : Defs.Paths.Duration) (x z : Periodic ι L) :
    Integrable (fun y => periodicKernel ι L κ G V s x y *
      periodicKernel ι L κ G V t y z) (periodicLaw ι L) := by
  let := HFKA06.periodicLaw_finite ι L
  obtain ⟨C, _, hb⟩ := periodicKernel_uniform_bound ι L κ hκ G hG V hV M hM hbound s
  obtain ⟨D, _, hd⟩ := periodicKernel_uniform_bound ι L κ hκ G hG V hV M hM hbound t
  exact kernel_product_slice_integrable (periodicLaw ι L)
    (measurable_periodicKernel ι L κ hκ G hG V hV M hM hbound s)
    (measurable_periodicKernel ι L κ hκ G hG V hV M hM hbound t) hb hd x z

theorem periodic_kernelRow_mem_carrier
    (hdensity : Contrib.UFK18S.PeriodicSupportedCarrierStatement)
    (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V : Periodic ι L → ℝ) (t : Defs.Paths.Duration) (f : PeriodicL2 ι L)
    (hf : MemLp (kernelRow (periodicLaw ι L) (periodicKernel ι L κ G V t) f)
      2 (periodicLaw ι L)) :
    hf.toLp (kernelRow (periodicLaw ι L) (periodicKernel ι L κ G V t) f) ∈
      Operators.physicalSpace (periodicFormDomain ι L G) := by
  apply hdensity ι L G hG
  filter_upwards [hf.coeFn_toLp] with x hx
  intro hnot
  rw [hx]
  simp [kernelRow, periodicKernel_zero_off_left ι L κ G V t x _ hnot]

end SFLean.Full.W.UFK18S
