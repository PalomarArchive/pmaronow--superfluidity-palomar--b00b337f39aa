module

public import SFLean.W.HFKA05.EnergyTransfer
public import SFLean.W.HFKA05.Forms
public import SFLean.W.HFKA.Weights

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA05

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA05

section Evolution

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def constantShift (c : ℝ) (P : ℝ → H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  (Real.exp (-c*t) : ℂ) • P t

theorem constantShift_evolution {P : ℝ → H →L[ℂ] H} (hP : HeatEvolutionStatement P 0)
    (c M : ℝ) (hcM : -c ≤ M) : HeatEvolutionStatement (constantShift c P) M := by
  rcases hP with ⟨hid, hsg, hcont, hsa, hb⟩
  refine ⟨by simp [constantShift, hid], ?_, ?_, ?_, ?_⟩
  · intro s t hs ht
    apply ContinuousLinearMap.ext
    intro f
    simp only [constantShift, smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_smul]
    rw [hsg s t hs ht]
    simp only [ContinuousLinearMap.comp_apply]
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    rw [show -c*(s+t) = -c*t + -c*s by ring]
  · intro g
    have hg := hcont g
    change Continuous (fun t : ℝ => (Real.exp (-c * max 0 t) : ℂ) • P (max 0 t) g)
    exact (by fun_prop : Continuous (fun t : ℝ => (Real.exp (-c * max 0 t) : ℂ))).smul hg
  · intro t ht
    exact IsSelfAdjoint.smul
      (isSelfAdjoint_iff.mpr (Complex.conj_ofReal _)) (hsa t ht)
  · intro t ht g
    change ‖(Real.exp (-c*t) : ℂ) • P t g‖ ≤ Real.exp (M*t) * ‖g‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hb' : ‖P t g‖ ≤ ‖g‖ := by simpa using hb t ht g
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcM ht)) hb'
      (norm_nonneg _) (Real.exp_nonneg _)

theorem constantShift_firstVariation {P : ℝ → H →L[ℂ] H}
    (hP : HeatEvolutionStatement P 0) (c : ℝ) (g : H) :
    Tendsto (fun t : ℝ => t⁻¹ *
      ((inner ℂ g (P t g)).re - (inner ℂ g (constantShift c P t g)).re))
      (𝓝[>] 0) (𝓝 (c * ‖g‖^2)) := by
  convert (one_sub_exp_quotient_tendsto c).mul (pairing_tendsto_zero hP g) using 1
  ext t
  simp only [constantShift, smul_apply, inner_smul_right, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

end Evolution

section Kernel

variable {X : Type} [MeasurableSpace X] {ι : Type}
    (μ : Measure X) (D : Set (Operators.FormJet (Lp ℂ 2 μ) ι))

theorem kernelPairing_unique {K : Defs.Paths.Duration → X → X → ℂ}
    {P Q : ℝ → Operators.physicalSpace D →L[ℂ] Operators.physicalSpace D}
    (hP : KernelPairingStatement μ D K P) (hQ : KernelPairingStatement μ D K Q)
    (t : ℝ) (ht : 0 < t) : P t = Q t := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  exact (hP t ht f g).2.trans (hQ t ht f g).2.symm

theorem constantShift_pairing {K₀ K : Defs.Paths.Duration → X → X → ℂ}
    {P : ℝ → Operators.physicalSpace D →L[ℂ] Operators.physicalSpace D}
    (hP : KernelPairingStatement μ D K₀ P) (c : ℝ)
    (hK : ∀ t x y, K t x y = (Real.exp (-c*t.val) : ℂ) * K₀ t x y) :
    KernelPairingStatement μ D K (constantShift c P) := by
  intro t ht f g
  have heq : kernelPair μ (K ⟨t, ht⟩) f g =
      fun z => (Real.exp (-c*t) : ℂ) * kernelPair μ (K₀ ⟨t, ht⟩) f g z := by
    ext z
    simp only [kernelPair, hK]
    ring
  rw [heq]
  refine ⟨(hP t ht f g).1.const_mul _, ?_⟩
  rw [integral_const_mul, ← (hP t ht f g).2]
  simp only [constantShift, smul_apply, inner_smul_right]

theorem kernelEnergy_constShift
    (q₀ : Operators.FormJet (Lp ℂ 2 μ) ι → ℝ)
    (K₀ K : Defs.Paths.Duration → X → X → ℂ) (c M : ℝ) (hcM : -c ≤ M)
    (hzero : KernelEnergyStatement μ D q₀ K₀ 0)
    (hK : ∀ t x y, K t x y = (Real.exp (-c*t.val) : ℂ) * K₀ t x y) :
    KernelEnergyStatement μ D (fun u => q₀ u + c * ‖Operators.scalar u‖^2) K M := by
  have hzero' := hzero
  obtain ⟨P₀, hpair₀, hid₀, hsg₀, hcont₀, hsa₀, hb₀, _⟩ := hzero
  have hP₀ : HeatEvolutionStatement P₀ 0 := ⟨hid₀, hsg₀, hcont₀, hsa₀, hb₀⟩
  apply kernelEnergy_of_firstVariation μ D q₀ K₀ K M (fun f => c * ‖f‖^2) hzero'
    (constantShift c P₀) (constantShift_pairing μ D hpair₀ c hK)
    (constantShift_evolution hP₀ c M hcM)
  intro Q hQ _ g
  have hlim := constantShift_firstVariation hP₀ c g
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [kernelPairing_unique μ D hQ hpair₀ t ht]

end Kernel

theorem euclideanKernel_const (ι : Type) [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (G : Set (Euclidean ι)) (c : ℝ) (t : Defs.Paths.Duration)
    (x y : Euclidean ι) :
    euclideanKernel ι κ G (fun _ => c) t x y =
      (Real.exp (-c*t.val) : ℂ) * euclideanKernel ι κ G (fun _ => 0) t x y := by
  have hw : ∀ noise, pathWeight G (fun _ => c) t (bridgePoint ι κ t x y noise) =
      Real.exp (-c*t.val) * pathWeight G (fun _ => 0) t (bridgePoint ι κ t x y noise) := by
    intro noise
    simpa only [zero_add, neg_mul, mul_comm t.val c] using
      SFLean.Full.W.HFKA.pathWeight_add_const G (fun _ => 0) c t
        (bridgePoint ι κ t x y noise) (by simp)
  simp only [euclideanKernel, hw, integral_const_mul]
  push_cast
  ring

/-- Complete bounded-constant subcase of the assigned leaf; no analytic
residual beyond the leaf's own zero-potential premise occurs here. -/
theorem euclideanPotentialPerturbation_constant (ι : Type) [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (G : Set (Euclidean ι))
    (hzero : SFLean.Full.Contrib.HFKA.euclideanZeroEnergy ι κ G)
    (c M : ℝ) (hcM : |c| ≤ M) :
    KernelEnergyStatement (euclideanLaw ι) (euclideanFormDomain ι G)
      (scalarForm (euclideanLaw ι) κ (fun _ => c))
      (euclideanKernel ι κ G (fun _ => c)) M := by
  have ht := kernelEnergy_constShift (euclideanLaw ι) (euclideanFormDomain ι G)
    (scalarForm (euclideanLaw ι) κ (fun _ => 0))
    (euclideanKernel ι κ G (fun _ => 0)) (euclideanKernel ι κ G (fun _ => c)) c M
    ((neg_le_abs c).trans hcM) hzero (euclideanKernel_const ι κ G c)
  convert ht using 1
  funext u
  simp only [scalarForm, integral_const_mul, SFLean.Full.W.OPW030.integral_norm_sq,
    zero_mul, integral_zero, add_zero]

end SFLean.Full.W.HFKA05
