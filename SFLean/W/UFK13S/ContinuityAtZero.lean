module

public import SFLean.W.UFK13S.OperatorComparison

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK13S

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA05
open SFLean.Full.W.HFKA02

theorem euclideanField_estimates
    (ι : Type) [Fintype ι] [DecidableEq ι] (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) (hG : IsOpen G) (hzero : Contrib.HFKA.euclideanZeroEnergy ι κ G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ x, |V x| ≤ M)
    (P : ℝ → Space ι G →L[ℂ] Space ι G)
    (hpair : KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G)
      (euclideanKernel ι κ G V) P)
    (hnegative : ∀ t, t ≤ 0 → P t = 1) :
    (∀ g, Tendsto (fun t : ℝ => P (max 0 t) g) (𝓝 0) (𝓝 g)) ∧
      (∀ t, 0 ≤ t → ∀ g, ‖P t g‖ ≤ Real.exp (M * t) * ‖g‖) := by
  rcases hzero with ⟨P₀, hpair₀, hid₀, _, hcont₀, _, hnorm₀, _, _⟩
  have hcontract₀ : ∀ t, 0 ≤ t → ∀ g, ‖P₀ t g‖ ≤ ‖g‖ := by
    intro t ht g
    simpa only [zero_mul, Real.exp_zero, one_mul] using hnorm₀ t ht g
  have hclose := EuclideanFieldOperatorComparisonStatementV3_holds
    ι κ hκ G hG V hV M hM hbound P₀ P hpair₀ hpair hid₀ hcontract₀ hnegative
  have hdiff (t : ℝ) (ht : 0 ≤ t) (g : Space ι G) :
      ‖(P t - P₀ t) g‖ ≤ (Real.exp (M * t) - 1) * ‖g‖ := by
    calc
      _ ≤ ‖P t - P₀ t‖ * ‖g‖ := (P t - P₀ t).le_opNorm g
      _ ≤ (Real.exp (M * t) - 1) * ‖g‖ :=
        mul_le_mul_of_nonneg_right (hclose t ht) (norm_nonneg _)
  constructor
  · intro g
    have hnear : Tendsto (fun t : ℝ => (P (max 0 t) - P₀ (max 0 t)) g)
        (𝓝 0) (𝓝 0) := by
      have hscalar : Tendsto (fun t : ℝ =>
          (Real.exp (M * max 0 t) - 1) * ‖g‖) (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ => (Real.exp (M * max 0 t) - 1) * ‖g‖) := by
          fun_prop
        simpa using hc.tendsto 0
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun t => hdiff (max 0 t) (le_max_left 0 t) g) hscalar
    have hbase : Tendsto (fun t : ℝ => P₀ (max 0 t) g) (𝓝 0) (𝓝 g) := by
      simpa only [max_self, hid₀, one_apply_eq_self] using
        (hcont₀ g).continuousAt.tendsto (x := 0)
    have heq : ∀ t : ℝ, P (max 0 t) g =
        P₀ (max 0 t) g + (P (max 0 t) - P₀ (max 0 t)) g := by
      intro t
      simp only [sub_apply]
      abel
    simpa only [add_zero] using
      (hbase.add hnear).congr' (Eventually.of_forall fun t => (heq t).symm)
  · intro t ht g
    have heq : P t g = P₀ t g + (P t - P₀ t) g := by
      simp only [sub_apply]
      abel
    calc
      ‖P t g‖ = ‖P₀ t g + (P t - P₀ t) g‖ := congrArg norm heq
      _ ≤ ‖P₀ t g‖ + ‖(P t - P₀ t) g‖ := norm_add_le _ _
      _ ≤ ‖g‖ + (Real.exp (M * t) - 1) * ‖g‖ :=
        add_le_add (hcontract₀ t ht g) (hdiff t ht g)
      _ = Real.exp (M * t) * ‖g‖ := by ring

end SFLean.Full.W.UFK13S
