module

public import SFLean.W.MGX042.Coefficients

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate

namespace SFLean.Full.W.MGX042
open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Magnetic

section L2
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem toL2_eq {f : α → ℂ} (hf : MemLp f 2 μ) :
    toL2 μ f = hf.toLp f := dif_pos hf

theorem toL2_coe {f : α → ℂ} (hf : MemLp f 2 μ) :
    toL2 μ f =ᵐ[μ] f := by rw [toL2_eq hf]; exact hf.coeFn_toLp

theorem toL2_add {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    toL2 μ (f + g) = toL2 μ f + toL2 μ g := by
  rw [toL2_eq (hf.add hg), toL2_eq hf, toL2_eq hg, MemLp.toLp_add]

theorem toL2_neg {f : α → ℂ} (hf : MemLp f 2 μ) :
    toL2 μ (-f) = -toL2 μ f := by
  rw [toL2_eq hf.neg, toL2_eq hf, MemLp.toLp_neg]

theorem toL2_const_mul {f : α → ℂ} (hf : MemLp f 2 μ) (z : ℂ) :
    toL2 μ (fun X => z * f X) = z • toL2 μ f := by
  rw [toL2_eq (hf.const_mul z), toL2_eq hf]
  exact MemLp.toLp_const_smul z hf

theorem toL2_sum {ι : Type*} [Fintype ι] (f : ι → α → ℂ)
    (hf : ∀ i, MemLp (f i) 2 μ) :
    toL2 μ (∑ i, f i) = ∑ i, toL2 μ (f i) := by
  classical
  have hsum (s : Finset ι) : toL2 μ (∑ i ∈ s, f i) = ∑ i ∈ s, toL2 μ (f i) := by
    induction s using Finset.induction_on with
    | empty => simp [toL2_eq (MemLp.zero : MemLp (0 : α → ℂ) 2 μ)]
    | @insert a s ha hs =>
      have hmem : MemLp (∑ i ∈ s, f i) 2 μ := by
        convert memLp_finset_sum s (fun i _ => hf i) using 1
        funext X
        simp only [Finset.sum_apply]
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        toL2_add (hf a) hmem, hs]
  exact hsum Finset.univ

theorem multiplier_toL2 (c : α → ℂ) (hc : MemLp c ∞ μ)
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    OAI.L2Multiplier.clm c hc (toL2 μ f) = toL2 μ (c * f) := by
  apply Lp.ext
  filter_upwards [OAI.L2Multiplier.coe_clm c hc (toL2 μ f), toL2_coe hf,
    toL2_coe (hc.mul hf)] with X h₁ h₂ h₃
  dsimp only [Pi.mul_apply] at h₃
  rw [h₁, h₂, h₃]

end L2

theorem weighted_weak_derivative (p : Problem) (u : Jet p) (hu : u ∈ formDomain p)
    (c : State p → ℝ) (hc : Measurable (fun X => (c X : ℂ)))
    (B : ℝ) (hB : ∀ X, ‖(c X : ℂ)‖ ≤ B)
    (hct : MemLp (fun X => (c X : ℂ)) ∞ (torusLaw p.N p.M))
    (d : Direction p.N)
    (hline : ∀ X t, c (OAI.HardSphere.coordinateLine X d t) = c X)
    {f : State p → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift p.N => f (project p.N p.M Y))) :
    inner ℂ (OAI.L2Multiplier.clm _ hct (toL2 (torusLaw p.N p.M) f)) (gradient u d) +
      inner ℂ (OAI.L2Multiplier.clm _ hct
        (toL2 (torusLaw p.N p.M) (torusDerivative p.N p.M f d))) (scalar u) = 0 := by
  let C := OAI.L2Multiplier.clm _ hct
  let F := toL2 (torusLaw p.N p.M) f
  let D := toL2 (torusLaw p.N p.M) (torusDerivative p.N p.M f d)
  have hscalar : Continuous (fun v : Jet p => scalar v) := PiLp.continuous_apply 2 _ none
  have hgrad : Continuous (fun v : Jet p => gradient v d) := PiLp.continuous_apply 2 _ (some d)
  have hclosed : IsClosed {v : Jet p | inner ℂ (C F) (gradient v d) +
      inner ℂ (C D) (scalar v) = 0} :=
    isClosed_eq ((continuous_const.inner hgrad).add (continuous_const.inner hscalar)) continuous_const
  apply closure_minimal ?_ hclosed hu
  rintro _ ⟨g, hg, _, _, hgm, hgd, rfl⟩
  have h₁ : inner ℂ (C F) ((hgd d).toLp (torusDerivative p.N p.M g d)) =
      ∫ X, (c X : ℂ) * star (f X) * torusDerivative p.N p.M g d X ∂torusLaw p.N p.M := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [OAI.L2Multiplier.coe_clm _ hct F, toL2_coe (smooth_memLp hf),
      (hgd d).coeFn_toLp] with X h₁ h₂ h₃
    change inner ℂ (C F X) ((hgd d).toLp _ X) = _
    rw [h₁, h₂, h₃]
    simp only [RCLike.inner_apply, Complex.star_def, map_mul, Complex.conj_ofReal]
    ring
  have h₂ : inner ℂ (C D) (hgm.toLp g) =
      ∫ X, (c X : ℂ) * star (torusDerivative p.N p.M f d X) * g X ∂torusLaw p.N p.M := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [OAI.L2Multiplier.coe_clm _ hct D,
      toL2_coe (smooth_memLp (torus_partial_smooth hf d)), hgm.coeFn_toLp] with X h₁ h₂ h₃
    change inner ℂ (C D X) (hgm.toLp g X) = _
    rw [h₁, h₂, h₃]
    simp only [RCLike.inner_apply, Complex.star_def, map_mul, Complex.conj_ofReal]
    ring
  change inner ℂ (C F) ((hgd d).toLp _) + inner ℂ (C D) (hgm.toLp g) = 0
  rw [h₁, h₂]
  exact weighted_smooth_ibp _ hc B hB d (fun X t => congrArg Complex.ofReal (hline X t)) hf hg

theorem coefficient_weak_derivative (p : Problem) (u : Jet p) (hu : u ∈ formDomain p)
    {f : State p → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift p.N => f (project p.N p.M Y))) (d : Direction p.N) :
    inner ℂ (coefficientMul p d (toL2 (torusLaw p.N p.M) f)) (gradient u d) =
      -inner ℂ (coefficientMul p d
        (toL2 (torusLaw p.N p.M) (torusDerivative p.N p.M f d))) (scalar u) := by
  obtain ⟨B, hB⟩ := coefficient_bounded p d
  exact eq_neg_of_add_eq_zero_left (weighted_weak_derivative p u hu
    (fun X => coefficient p X d) (coefficient_measurable p d) B hB
      (coefficient_top p d) d (coefficient_line p d) hf)

theorem weak_derivative (p : Problem) (u : Jet p) (hu : u ∈ formDomain p)
    {f : State p → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift p.N => f (project p.N p.M Y))) (d : Direction p.N) :
    inner ℂ (toL2 (torusLaw p.N p.M) f) (gradient u d) =
      -inner ℂ (toL2 (torusLaw p.N p.M) (torusDerivative p.N p.M f d)) (scalar u) := by
  have hone (v : Hilbert p) :
      OAI.L2Multiplier.clm (fun _ : State p => (1 : ℂ)) (memLp_top_const 1) v = v := by
    apply Lp.ext
    filter_upwards [OAI.L2Multiplier.coe_clm (fun _ : State p => (1 : ℂ))
      (memLp_top_const 1) v] with X hX
    simpa only [one_mul] using hX
  have h := weighted_weak_derivative p u hu (fun _ => 1) measurable_const 1
    (fun _ => by simp) (memLp_top_const 1) d (fun _ _ => rfl) hf
  simp only [Complex.ofReal_one, hone] at h
  exact eq_neg_of_add_eq_zero_left h

end SFLean.Full.W.MGX042
