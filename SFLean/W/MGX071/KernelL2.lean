module

public import SFLean.Full.Magnetic.KernelNodes
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX071
open SFLean.Full.Magnetic SFLean.Full.Defs

theorem torusLaw_finite (N : ℕ) (M : Length) :
    IsFiniteMeasure (Operators.torusLaw N M) := by
  let : IsLocallyFiniteMeasure Operators.realLebesgue := by
    unfold Operators.realLebesgue
    infer_instance
  let : IsFiniteMeasure (Operators.realLebesgue.restrict (Ico 0 M.val)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono Ico_subset_Icc_self)
        isCompact_Icc.measure_lt_top⟩
  let : IsFiniteMeasure (Operators.circleLaw M) := by
    unfold Operators.circleLaw
    infer_instance
  unfold Operators.torusLaw
  infer_instance

theorem euclideanPaths_one (N : ℕ) (β : Duration) (X Y : Paths.Start N)
    (ω : Paths.Direction N → Paths.Noise) :
    Paths.euclideanPaths N β X Y ω Paths.oneTime = Y := by
  ext i c
  simp [Paths.euclideanPaths, Paths.bridge, Paths.timeMap, Paths.oneTime]

theorem euclideanBridge_one (N : ℕ) (β : Duration) (X Y : Paths.Start N) :
    ∀ᵐ x ∂Paths.euclideanBridge N β X Y, x Paths.oneTime = Y := by
  apply Measure.ae_smul_measure
  apply (ae_map_iff (Paths.measurable_euclideanPaths N β X Y).aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval Paths.oneTime)
      measurable_const)).mpr
  exact Eventually.of_forall (euclideanPaths_one N β X Y)

theorem project_representative (N : ℕ) (M : Length) (Y : Paths.Configuration N M) :
    Paths.projectConfiguration N M (Paths.representative N M Y) = Y := by
  ext i c
  exact (QuotientAddGroup.equivIcoMod M.property 0).left_inv (Y i c)

theorem kernel_zero_right (p : Problem) (β : Duration) (X Y : State p)
    (hY : Y ∉ p.domain) : kernel p β X Y = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [euclideanBridge_one p.N β (Paths.representative p.N p.M X)
    (Paths.representative p.N p.M Y)] with x hx
  have hout : x ∉ {x : Paths.ContainerPath p.N |
      ∀ s, Paths.projectConfiguration p.N p.M (x s) ∈ p.domain} := by
    intro hs
    apply hY
    simpa only [hx, project_representative] using hs Paths.oneTime
  exact indicator_of_notMem hout _

theorem N18KernelL2Statement_holds : SFLean.Full.Magnetic.N18KernelL2Statement := by
  classical
  intro hbound h1 hcell p hp β
  let μ := (Operators.torusLaw p.N p.M).restrict p.domain
  let := torusLaw_finite p.N p.M
  have hkernel := hbound h1 hcell p hp β
  let C := Real.exp (β.val * p.bound) *
    Real.rpow (4 * Real.pi * β.val) (-(3 * (p.N : ℝ)) / 2)
  have hC : 0 ≤ C :=
    mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
        β.property.le) _)
  have hleft : ∀ᵐ z ∂μ.prod μ, z.1 ∈ p.domain :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hp.2.1.measurableSet)
  have hterm (σ : Equiv.Perm (Fin p.N)) :
      MemLp (fun z : State p × State p => kernel p β z.1 (fun i => z.2 (σ i)))
        2 (μ.prod μ) := by
    have hm : Measurable (fun z : State p × State p => (z.1, fun i => z.2 (σ i))) := by
      fun_prop
    apply MemLp.of_bound (hkernel.1.comp hm).aestronglyMeasurable C
    filter_upwards [hleft] with z hz
    change ‖kernel p β z.1 (fun i => z.2 (σ i))‖ ≤ C
    by_cases hY : (fun i => z.2 (σ i)) ∈ p.domain
    · exact (hkernel.2 _ _ hz hY).2
    · rw [kernel_zero_right p β _ _ hY, norm_zero]
      exact hC
  have hsum := memLp_finsetSum Finset.univ (fun σ _ => hterm σ)
  simpa only [symKernel] using hsum.const_mul ((p.N.factorial : ℂ)⁻¹)

end SFLean.Full.W.MGX071
