module

public import SFLean.W.UFK22O.PairingBound
public import SFLean.W.UFK22O.MomentPairing
public import SFLean.W.UFK16S.LocalDuhamel
public import SFLean.W.UFK16S.MomentReduction
public import SFLean.Full.Contrib.UFK.PeriodicFieldLeaves

@[expose] public section

/-! The periodic first ordered insertion. The quadratic Taylor remainder of the literal
kernels and the moment identity give the strong local comparison at time zero; the
generic semigroup argument of UFK16S then integrates it to the normalized Duhamel
identity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK22O
open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

theorem periodicField_localDefect (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ z, |V z| ≤ M) (P₀ P : ℝ → UFK07S.Space ι L G →L[ℂ] UFK07S.Space ι L G)
    (hp₀ : Contrib.HFKA05.KernelPairingStatement (periodicLaw ι L)
      (periodicFormDomain ι L G) (periodicKernel ι L κ G (fun _ => 0)) P₀)
    (he₀ : Contrib.HFKA05.HeatEvolutionStatement P₀ 0)
    (hp : Contrib.HFKA05.KernelPairingStatement (periodicLaw ι L)
      (periodicFormDomain ι L G) (periodicKernel ι L κ G V) P)
    (g : UFK07S.Space ι L G) :
    Tendsto (fun t : ℝ => t⁻¹ • (P₀ t g - P t g)) (𝓝[>] 0)
      (𝓝 (HFKA05.compressedPotential (periodicLaw ι L) V hV M hb
        (periodicFormDomain ι L G) g)) := by
  let μ := periodicLaw ι L
  let B := HFKA05.compressedPotential (periodicLaw ι L) V hV M hb (periodicFormDomain ι L G)
  let A : ℝ → UFK07S.Space ι L G := fun t =>
    ∫ s, HFKA05.duhamelAverage P₀ P₀ B g t s ∂Fix2.OP.timeLaw
  apply UFK16S.local_limit_of_quadratic_error (fun t => P₀ t g - P t g) A (B g) (M^2 * ‖g‖)
    (UFK16S.duhamelAverage_integral_tendsto he₀ he₀ le_rfl B g)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, M*t ≤ 1 := by
    have hlim : Tendsto (fun t : ℝ => M*t) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using
        ((by fun_prop : Continuous (fun t : ℝ => M*t)).continuousAt
          (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact (hlim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))).mono
      fun _ hh => hh.le
  filter_upwards [self_mem_nhdsWithin, hsmall] with t ht hMt
  have ht' : 0 < t := ht
  have hi := UFK.duhamelAverage_integrable he₀ he₀ B g t ht'
  have hv : ‖P₀ t g - P t g - t • A t‖ ≤ (M*t)^2 * ‖g‖ := by
    apply UFK16S.norm_le_of_inner_bound _ _ (by positivity)
    intro f
    have h₀ := hp₀ t ht' g f
    have h₁ := hp t ht' g f
    have h₂ := momentKernel_pairing κ hκ G hG V hV M hM hb P₀ hp₀ he₀ f g t ht'
    let R : Periodic ι L → Periodic ι L → ℂ := fun x y =>
      periodicKernel ι L κ G (fun _ => 0) ⟨t, ht'⟩ x y - periodicKernel ι L κ G V ⟨t, ht'⟩ x y -
        (momentKernel ι L κ G V ⟨t, ht'⟩ x y : ℂ)
    have hRm : Measurable (Function.uncurry R) := by
      have h0m := HFKA06.measurable_periodicKernel_zero ι L κ hκ G hG ⟨t, ht'⟩
      have hVm := UFK18S.measurable_periodicKernel ι L κ hκ G hG V hV M hM hb ⟨t, ht'⟩
      have hMm : Measurable (fun z : Periodic ι L × Periodic ι L =>
          (momentKernel ι L κ G V ⟨t, ht'⟩ z.1 z.2 : ℂ)) :=
        Complex.measurable_ofReal.comp (measurable_momentKernel κ G hG V hV ⟨t, ht'⟩)
      exact (h0m.sub hVm).sub hMm
    have hRb : ∀ x y, ‖R x y‖ ≤
        (M*t)^2 * (periodicMass ι L κ G (fun _ => 0) ⟨t, ht'⟩ x y).toReal :=
      fun x y => remainder_norm_le κ hκ G hG V hV M hM hb ⟨t, ht'⟩ hMt x y
    have h₃ := dominated_pairing_le κ hκ G hG P₀ hp₀ he₀ t ht' R hRm _ (sq_nonneg _) hRb f g
    have hrem : (∫ z, kernelPair μ R (g : PeriodicL2 ι L) (f : PeriodicL2 ι L) z
        ∂(μ.prod μ)) = inner ℂ f (P₀ t g) - inner ℂ f (P t g) -
          (t : ℂ) * inner ℂ f (A t) := by
      have heq : kernelPair μ R (g : PeriodicL2 ι L) (f : PeriodicL2 ι L) = fun z =>
          kernelPair μ (periodicKernel ι L κ G (fun _ => 0) ⟨t, ht'⟩)
            (g : PeriodicL2 ι L) (f : PeriodicL2 ι L) z -
          kernelPair μ (periodicKernel ι L κ G V ⟨t, ht'⟩)
            (g : PeriodicL2 ι L) (f : PeriodicL2 ι L) z -
          kernelPair μ (fun x y => (momentKernel ι L κ G V ⟨t, ht'⟩ x y : ℂ))
            (g : PeriodicL2 ι L) (f : PeriodicL2 ι L) z := by
        funext z
        simp only [kernelPair, R]
        ring
      rw [heq, integral_sub (f := fun z =>
          kernelPair μ (periodicKernel ι L κ G (fun _ => 0) ⟨t, ht'⟩)
            (g : PeriodicL2 ι L) (f : PeriodicL2 ι L) z -
          kernelPair μ (periodicKernel ι L κ G V ⟨t, ht'⟩)
            (g : PeriodicL2 ι L) (f : PeriodicL2 ι L) z) (h₀.1.sub h₁.1) h₂.1,
        integral_sub h₀.1 h₁.1, ← h₀.2, ← h₁.2, h₂.2, integral_inner hi f]
    have his : inner ℂ f (t • A t) = (t : ℂ) * inner ℂ f (A t) := by
      change (innerSL ℂ f) (t • A t) = _
      rw [ContinuousLinearMap.map_smul_of_tower]
      rfl
    have heq : inner ℂ f (P₀ t g - P t g - t • A t) =
        ∫ z, kernelPair μ R (g : PeriodicL2 ι L) (f : PeriodicL2 ι L) z ∂(μ.prod μ) := by
      rw [hrem, inner_sub_right, inner_sub_right, his]
    rw [heq]
    calc _ ≤ (M*t)^2 * ‖f‖ * ‖g‖ := h₃.2
      _ = _ := by ring
  convert hv using 1
  ring

theorem PeriodicFieldInsertionStatement_holds :
    SFLean.Full.Contrib.UFK.PeriodicFieldInsertionStatement := by
  intro ι _ _ L κ hκ G hG V hV M hM hbound P₀ P hp₀ he₀ hp he B g t ht
  exact UFK16S.duhamel_normalized_of_local he₀ he B
    (periodicField_localDefect κ hκ G hG V hV M hM hbound P₀ P hp₀ he₀ hp) g t ht

end SFLean.Full.W.UFK22O
