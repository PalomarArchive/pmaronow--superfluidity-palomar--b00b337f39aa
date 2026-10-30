module

public import SFLean.Full.ThermalLocal.ContainerNodes
public import SFLean.Full.ThermalLocal.TrialFacts

@[expose] public section

/-! Useful-label transfer uses local endpoint uniqueness and monotonicity of strict avoidance. -/
noncomputable section
open MeasureTheory Set
namespace SFLean.Full.ThermalLocal
open SFLean.Full.Defs.Paths

theorem local_project_injective (L : Length) (hL : 50 < L.val) (c y z : Point)
    (hy : ‖y-c‖ ≤ 3) (hz : ‖z-c‖ ≤ 3) (he : projectPoint L y = projectPoint L z) : y = z := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  funext j
  have hyr : y j ∈ Ico (c j-4) (c j-4+L.val) := by
    have h : |y j-c j| ≤ 3 := (norm_le_pi_norm (y-c) j).trans hy
    exact ⟨by have := (abs_le.mp h).1; linarith,
      by have := (abs_le.mp h).2; linarith⟩
  have hzr : z j ∈ Ico (c j-4) (c j-4+L.val) := by
    have h : |z j-c j| ≤ 3 := (norm_le_pi_norm (z-c) j).trans hz
    exact ⟨by have := (abs_le.mp h).1; linarith,
      by have := (abs_le.mp h).2; linarith⟩
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hyr hzr).mp (congrFun he j)

theorem projection_distance_le (L : Length) (y z : Point) :
    torusDistance L (projectPoint L y) (projectPoint L z) ≤ ‖euclideanPoint (y-z)‖ := by
  have h := OAI.HardSphere.Groups.projection_square_distance L y z
  have hnorm : ‖euclideanPoint (y-z)‖^2 = OAI.HardSphere.GaussianPacking.square (y-z) := by
    rw [euclidean_norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    rfl
  have hpos : 0 ≤ torusDistance L (projectPoint L y) (projectPoint L z) := Real.sqrt_nonneg _
  change torusDistance L (projectPoint L y) (projectPoint L z)^2 ≤
    OAI.HardSphere.GaussianPacking.square (y-z) at h
  rw [←hnorm] at h
  exact (sq_le_sq₀ hpos (norm_nonneg _)).mp h

theorem success_subset_container {N : ℕ} (L : Length) (p : Parameters) (v : Fin 3 → ℤ)
    (x : ContainerPath N) (i : Fin N) :
    success L p (integerPoint v) (projectedPath N L x) i ⊆ containerSuccess p v x i := by
  intro f hf
  refine ⟨hf.1,?_⟩
  intro j hji s
  have havoid : radius p < torusDistance L (projectPoint L (f s)) ((projectedPath N L x) s j) := by
    by_contra hn
    exact hf.2 j hji ⟨s,le_of_not_gt hn⟩
  exact havoid.trans_le (projection_distance_le L (f s) (fun k => x s j k))

theorem container_useful_projection : ContainerUsefulProjectionStatement := by
  classical
  intro N K L p hp hL v w hc x hE i hi
  obtain ⟨hiE,hiU⟩ := Finset.mem_filter.mp hi
  have hiC : containerEligible p v i x := by
    rw [hE] at hiE
    exact (Finset.mem_filter.mp hiE).2
  obtain ⟨y,z,hep,hs⟩ := hiU
  have hstart : ‖(fun k => x zeroTime i k)-integerPoint v‖ ≤ 3 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 3)).mpr
    intro j
    have h := hiC.1 j
    change x zeroTime i j-(v j : ℝ) ∈ Ico (-1/2:ℝ) (1/2) at h
    change |x zeroTime i j-(v j : ℝ)| ≤ 3
    exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  have hend : ‖(fun k => x oneTime i k)-integerPoint v‖ ≤ 3 :=
    (pi_norm_le_euclidean _).trans hiC.2.1
  have hy : y = (fun k => x zeroTime i k) :=
    local_project_injective L hL (integerPoint v) y _
      ((pi_norm_le_euclidean _).trans ((target_cells (integerPoint v) 0).2.2 y hep.2.2.1))
      hstart hep.1
  have hz : z = (fun k => x oneTime i k) :=
    local_project_injective L hL (integerPoint v) z _
      ((pi_norm_le_euclidean _).trans hep.2.2.2) hend hep.2.1
  rw [hy,hz] at hs
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hiC⟩,?_⟩
  intro j
  apply (hs j).trans
  apply measure_mono
  intro u hu
  exact hu.trans (measure_mono (success_subset_container L p v x i))

end SFLean.Full.ThermalLocal
