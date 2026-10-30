module

public import SFLean.Full.Contrib.CC01.CFK.BufferedEnergy
public import SFLean.W.CC01.CFK.AfterGenerator
public import SFLean.W.CC01.CFK.BufferedScalar
public import SFLean.W.CC01.CFK.CoreEnergyBound

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.CC01.CFK

open SFLean.Full.Contrib.CC01.CFK
attribute [local instance] formComplete

theorem containerSmoothJets_mono {N : ℕ} {U V : Set R3} {a b : ℝ}
    (h : containerAllowed N U a ⊆ containerAllowed N V b) :
    containerSmoothJets N U a ⊆ containerSmoothJets N V b := by
  rintro _ ⟨f, hf, hc, hs, hi, hfm, hdfm, rfl⟩
  exact ⟨f, hf, hc, hs.trans h, hi, hfm, hdfm, rfl⟩

theorem containerDomain_mono {N : ℕ} {U V : Set R3} {a b : ℝ}
    (h : containerAllowed N U a ⊆ containerAllowed N V b) :
    containerFormDomain N U a ⊆ containerFormDomain N V b :=
  closure_mono (containerSmoothJets_mono h)

theorem containerDomain_subset_free (N : ℕ) (U : Set R3) (a : ℝ) :
    containerFormDomain N U a ⊆ containerFormDomain N Set.univ (-1) := by
  apply containerDomain_mono
  intro X _
  exact ⟨fun _ => mem_univ _, fun i j _ => by
    linarith [show (0 : ℝ) ≤ dist (position X i) (position X j) from dist_nonneg]⟩

/-- The graph-compactness step after the geometric support transfer. -/
theorem lift_of_buffered_approximants {N : ℕ} {U : Set R3} {a : ℝ}
    (hU : IsOpen U) (g : containerSpace N U a) (B : ℝ)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (u : ContainerJet N),
      u ∈ containerFormDomain N Set.univ (-1) ∧
      (∀ᵐ X ∂ambientLaw N, X ∉ containerBuffer N U a m → scalar u X = 0) ∧
      ‖u‖ ≤ B ∧ ‖scalar u - (g : ContainerL2 N)‖ < ε) :
    ∃ u : formSubmodule N U a, ‖u‖ ≤ B ∧ formEmbedding N U a u = g := by
  choose m w hw hz hb he using fun n => happrox (generatorTime n) (generatorTime_pos n)
  have hwd (n : ℕ) : w n ∈ containerFormDomain N U a :=
    containerDomain_of_compact_support hU (containerBuffer_compact N U a (m n))
      (containerBuffer_subset N U a (m n)) (containerBuffer_invariant N U a hU (m n))
      (hw n) (hz n)
  let v : ℕ → formSubmodule N U a := fun n => ⟨w n, by
    change w n ∈ (formSubmodule N U a : Set (ContainerJet N))
    rw [formSubmodule_eq]
    exact hwd n⟩
  let J : formSubmodule N U a →L[ℂ] ContainerL2 N :=
    (containerSpace N U a).subtypeL.comp (formEmbedding N U a)
  have hvb (n : ℕ) : ‖v n‖ ≤ B := hb n
  have hlim : Tendsto (fun n => J (v n)) atTop (𝓝 (g : ContainerL2 N)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => (he n).le) generatorTime_tendsto
  obtain ⟨u, hub, hu⟩ := OAI.HardSphere.exists_bounded_lift_of_tendsto J v hvb hlim
  exact ⟨u, hub, Subtype.ext hu⟩

/-- Every existing form lift has buffered smooth approximants with one graph bound. -/
theorem buffered_approximants_of_lift {N : ℕ} {U : Set R3} {a : ℝ}
    (hU : IsOpen U) (g : containerSpace N U a)
    (u : formSubmodule N U a) (hu : formEmbedding N U a u = g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (w : ContainerJet N),
      w ∈ containerFormDomain N Set.univ (-1) ∧
      (∀ᵐ X ∂ambientLaw N, X ∉ containerBuffer N U a m → scalar w X = 0) ∧
      ‖w‖ ≤ B ∧ ‖scalar w - (g : ContainerL2 N)‖ < ε := by
  refine ⟨‖u‖ + 1, by positivity, ?_⟩
  intro ε hε
  have hud : (u : ContainerJet N) ∈ closure (containerSmoothJets N U a) := by
    change (u : ContainerJet N) ∈ containerFormDomain N U a
    rw [← formSubmodule_eq]
    exact u.property
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.mp hud (min ε 1) (lt_min hε zero_lt_one)
  have hd' : ‖w - (u : ContainerJet N)‖ < min ε 1 := by
    simpa only [dist_eq_norm, norm_sub_rev] using hd
  have hwd := hw
  obtain ⟨f, hf, hc, hs, hi, hfm, hdfm, hj⟩ := hw
  obtain ⟨m, hm⟩ := (containerBuffer_compact_eventually hU hc hs).exists
  refine ⟨m, w, containerDomain_subset_free N U a (subset_closure hwd), ?_, ?_, ?_⟩
  · filter_upwards [hfm.coeFn_toLp] with X hX
    intro hn
    rw [hj]
    change hfm.toLp f X = 0
    rw [hX]
    exact image_eq_zero_of_notMem_tsupport (fun h => hn (hm h))
  · have hn := norm_le_norm_add_norm_sub (u : ContainerJet N) w
    rw [norm_sub_rev] at hn
    change ‖w‖ ≤ ‖(u : ContainerJet N)‖ + 1
    linarith [lt_of_lt_of_le hd' (min_le_right ε 1)]
  · have hscl : scalar (u : ContainerJet N) = (g : ContainerL2 N) :=
      congrArg Subtype.val hu
    have he : scalar w - (g : ContainerL2 N) = scalar (w - (u : ContainerJet N)) := by
      rw [← hscl]
      rfl
    rw [he]
    exact (PiLp.norm_apply_le (w - (u : ContainerJet N)) none).trans_lt
      (lt_of_lt_of_le hd' (min_le_left ε 1))

/-- Scalar approximation is unconditional; this statement has no uniform graph bound. -/
theorem exists_buffered_scalar_lift {N : ℕ} {U : Set R3} {a : ℝ}
    (hU : IsOpen U) (g : containerSpace N U a) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (w : ContainerJet N), w ∈ containerFormDomain N Set.univ (-1) ∧
      (∀ᵐ X ∂ambientLaw N, X ∉ containerBuffer N U a m → scalar w X = 0) ∧
      ‖scalar w - (g : ContainerL2 N)‖ < ε := by
  obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.mp (formEmbedding_dense N U a g)
    (ε / 2) (half_pos hε)
  obtain ⟨u, rfl⟩ := hq
  obtain ⟨B, _, hB⟩ := buffered_approximants_of_lift hU (formEmbedding N U a u) u rfl
  obtain ⟨m, w, hw, hz, _, he⟩ := hB (ε / 2) (half_pos hε)
  have hd' : ‖(formEmbedding N U a u : ContainerL2 N) - (g : ContainerL2 N)‖ < ε / 2 := by
    change ‖formEmbedding N U a u - g‖ < ε / 2
    rw [← dist_eq_norm, dist_comm]
    exact hd
  refine ⟨m, w, hw, hz, ?_⟩
  calc
    _ ≤ ‖scalar w - (formEmbedding N U a u : ContainerL2 N)‖ +
        ‖(formEmbedding N U a u : ContainerL2 N) - (g : ContainerL2 N)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add he hd'
    _ = ε := add_halves _

theorem exists_buffered_scalar_sequence {N : ℕ} {U : Set R3} {a : ℝ}
    (hU : IsOpen U) (g : containerSpace N U a) :
    ∃ (m : ℕ → ℕ) (w : ℕ → ContainerJet N),
      (∀ n, w n ∈ containerFormDomain N Set.univ (-1)) ∧
      (∀ n, ∀ᵐ X ∂ambientLaw N, X ∉ containerBuffer N U a (m n) → scalar (w n) X = 0) ∧
      Tendsto (fun n => scalar (w n)) atTop (𝓝 (g : ContainerL2 N)) := by
  choose m w hw hz he using fun n => exists_buffered_scalar_lift hU g
    (generatorTime n) (generatorTime_pos n)
  refine ⟨m, w, hw, hz, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => (he n).le) generatorTime_tendsto

theorem killedEnergyDomain_of_buffered_approximation
    (happrox : ContainerBufferedEnergyApproximationStatement) :
    ContainerKilledEnergyDomainStatement := by
  intro N hN U a hU hb ha hne g hg
  obtain ⟨B, _, hB⟩ := happrox N hN U a hU hb ha hne g hg
  obtain ⟨u, _, hu⟩ := lift_of_buffered_approximants hU g B hB
  exact ⟨u, hu⟩

theorem buffered_approximation_of_killedEnergyDomain
    (henergy : ContainerKilledEnergyDomainStatement) :
    ContainerBufferedEnergyApproximationStatement := by
  intro N hN U a hU hb ha hne g hg
  obtain ⟨u, hu⟩ := henergy N hN U a hU hb ha hne g hg
  exact buffered_approximants_of_lift hU g u hu

theorem killedEnergyDomain_iff_buffered_approximation :
    ContainerKilledEnergyDomainStatement ↔ ContainerBufferedEnergyApproximationStatement :=
  ⟨buffered_approximation_of_killedEnergyDomain, killedEnergyDomain_of_buffered_approximation⟩

theorem containerHeatKernel_of_buffered_approximation
    (happrox : ContainerBufferedEnergyApproximationStatement) :
    Fix2.OP.ContainerHeatKernelStatementV2 :=
  containerHeatKernel_of_killedEnergyDomain (killedEnergyDomain_of_buffered_approximation happrox)

theorem ncriChallenge_of_buffered_approximation
    (hModel : Contrib.CC01.NCRI.ModelFamilyStatement)
    (happrox : ContainerBufferedEnergyApproximationStatement)
    (hRotation : Fix2.OP.ContainerRotatingDiagonalTraceStatementV2) :
    Challenge.V2.NCRI.NCRIChallengeStatement :=
  ncriChallenge_of_killedEnergyDomain hModel (killedEnergyDomain_of_buffered_approximation happrox)
    hRotation

end SFLean.Full.W.CC01.CFK
