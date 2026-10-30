module

public import SFLean.W.MGX122.CellBounds
public import SFLean.Full.Operators.Fix.Reuse.OPW008.ScalarInjective
public import SFLean.Full.Operators.Fix.Reuse.OPW043.MinmaxComparison

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology ENNReal BigOperators

namespace SFLean.Full.W.MGX122

open SFLean.Full.Operators SFLean.Full.W.OPW020

def coordinateScalar (N : ℕ) :
    ContainerJet N →L[ℂ] Lp ℂ 2 (standardLaw (Fin (coordinateCount N) → ℝ)) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (coordinateEquiv N) (coordinateEquiv_standard N)).toContinuousLinearMap.comp
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => ContainerL2 N) none)

def jetAverage (N : ℕ) (R : ℝ) (n : ℕ) (k : Fin (coordinateCount N) → Fin n) :
    ContainerJet N →L[ℂ] ℂ := (cellAverage R n k).comp (coordinateScalar N)

theorem smooth_jet_cell_bound {N : ℕ} (hN : 0 < N) {R a : ℝ} (hR : 0 < R)
    {n : ℕ} (hn : 0 < n) (u : ContainerJet N)
    (hu : u ∈ containerSmoothJets N (cube R) a) :
    ‖scalar u‖ ^ 2 ≤ (4 * R ^ 2 / (n : ℝ) ^ 2) * kinetic u +
      R ^ coordinateCount N * ∑ k : Fin (coordinateCount N) → Fin n,
        (2 / (n : ℝ)) ^ coordinateCount N * ‖jetAverage N R n k u‖ ^ 2 := by
  classical
  let : NeZero (coordinateCount N) := ⟨by simp [coordinateCount, Direction]; omega⟩
  obtain ⟨f, hfd, hfc, hfs, hsym, hf, hg, rfl⟩ := hu
  let F := fun x => f (coordinateEquiv N x)
  have hF : MemLp F 2 (standardLaw _) := hf.comp_measurePreserving (coordinateEquiv_standard N)
  have hFd : ContDiff ℝ ∞ F := hfd.comp (coordinateEquiv N).contDiff
  have hFs : support F ⊆ realScaledCube (coordinateCount N) 0 R := by
    intro x hx
    have hall := hfs (subset_tsupport _ hx)
    rw [realScaledCube_eq_closedBall _ _ hR, mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hR.le).mpr
    intro i
    have hi := hall.1 (coordinateIndex N i).1 (coordinateIndex N i).2
    change |coordinateEquiv N x (coordinateIndex N i)| < R at hi
    simpa only [coordinateEquiv_apply, Equiv.symm_apply_apply, Real.norm_eq_abs] using hi.le
  have hD (i : Fin (coordinateCount N)) : complexDerivative F i =
      fun x => ambientDerivative N f (coordinateIndex N i) (coordinateEquiv N x) :=
    funext (coordinate_complexDerivative N f hfd i)
  have hFg (i : Fin (coordinateCount N)) : MemLp (complexDerivative F i) 2 (standardLaw _) := by
    rw [hD]
    exact (hg (coordinateIndex N i)).comp_measurePreserving (coordinateEquiv_standard N)
  have hs : ‖hF.toLp F‖ = ‖hf.toLp f‖ :=
    Lp.norm_compMeasurePreserving (hf.toLp f) (coordinateEquiv_standard N)
  have hgs (i : Fin (coordinateCount N)) :
      ‖(hFg i).toLp (complexDerivative F i)‖ =
        ‖(hg (coordinateIndex N i)).toLp (ambientDerivative N f (coordinateIndex N i))‖ := by
    have heq : (hFg i).toLp (complexDerivative F i) =
        Lp.compMeasurePreserving (coordinateEquiv N) (coordinateEquiv_standard N)
          ((hg (coordinateIndex N i)).toLp (ambientDerivative N f (coordinateIndex N i))) :=
      MemLp.toLp_congr (hFg i)
        ((hg (coordinateIndex N i)).comp_measurePreserving (coordinateEquiv_standard N))
        (Eventually.of_forall (congrFun (hD i)))
    rw [heq]
    exact Lp.norm_compMeasurePreserving
      ((hg (coordinateIndex N i)).toLp (ambientDerivative N f (coordinateIndex N i)))
      (coordinateEquiv_standard N)
  have hb := complex_scaled_cell_bound hR hn F hFd hFs hF hFg
  simp_rw [hs, hgs] at hb
  rw [(coordinateIndex N).sum_comp
    (fun p => ‖(hg p).toLp (ambientDerivative N f p)‖ ^ 2)] at hb
  exact hb

theorem continuous_kinetic {N : ℕ} :
    Continuous (kinetic (H := ContainerL2 N) (ι := Direction N)) :=
  continuous_finsetSum _ (fun p _ =>
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => ContainerL2 N) (some p)).continuous.norm.pow 2)

theorem jet_cell_bound {N : ℕ} (hN : 0 < N) {R a : ℝ} (hR : 0 < R)
    {n : ℕ} (hn : 0 < n) (u : ContainerJet N)
    (hu : u ∈ containerFormDomain N (cube R) a) :
    ‖scalar u‖ ^ 2 ≤ (4 * R ^ 2 / (n : ℝ) ^ 2) * kinetic u +
      R ^ coordinateCount N * ∑ k : Fin (coordinateCount N) → Fin n,
        (2 / (n : ℝ)) ^ coordinateCount N * ‖jetAverage N R n k u‖ ^ 2 := by
  have hc : IsClosed {u : ContainerJet N | ‖scalar u‖ ^ 2 ≤
      (4 * R ^ 2 / (n : ℝ) ^ 2) * kinetic u +
      R ^ coordinateCount N * ∑ k : Fin (coordinateCount N) → Fin n,
        (2 / (n : ℝ)) ^ coordinateCount N * ‖jetAverage N R n k u‖ ^ 2} :=
    isClosed_le
      ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => ContainerL2 N) none).continuous.norm.pow 2)
      ((continuous_kinetic.const_mul _).add ((continuous_finsetSum _
        (fun k _ => ((jetAverage N R n k).continuous.norm.pow 2).const_mul _)).const_mul _))
  exact closure_minimal (fun v hv => smooth_jet_cell_bound hN hR hn v hv) hc hu

theorem minmax_cube_power_bound {N : ℕ} (hN : 0 < N) {R : ℝ} (hR : 0 < R)
    (a : ℝ) {n : ℕ} (hn : 0 < n) :
    (((n : ℝ) ^ 2 / (4 * R ^ 2) : ℝ) : EReal) ≤
      minmax scalar (containerFormDomain N (cube R) a) kinetic (n ^ coordinateCount N) := by
  classical
  let e : Fin (n ^ coordinateCount N) ≃ (Fin (coordinateCount N) → Fin n) :=
    (finCongr (by simp)).trans (Fintype.equivFin _).symm
  let F : ContainerJet N →ₗ[ℂ] (Fin (n ^ coordinateCount N) → ℂ) :=
    LinearMap.pi (fun i => (jetAverage N R n (e i)).toLinearMap)
  let s : ContainerJet N →ₗ[ℂ] ContainerL2 N :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => ContainerL2 N) none).toLinearMap
  apply Fix.Reuse.OPW043.minmax_ge_of_finite_coordinates s _ kinetic _ _ F
    (Fix.Reuse.OPW008.ContainerScalarInjectiveStatement_holds N (cube R) a)
  intro u hu hz
  have havg (k : Fin (coordinateCount N) → Fin n) : jetAverage N R n k u = 0 := by
    have hh := congrFun hz (e.symm k)
    simpa [F] using hh
  have hb := jet_cell_bound hN hR hn u hu
  simp only [havg, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
    Finset.sum_const_zero, add_zero] at hb
  have hR2 : 0 < 4 * R ^ 2 := by positivity
  have hn2 : 0 < (n : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hn) 2
  change (n : ℝ) ^ 2 / (4 * R ^ 2) * ‖scalar u‖ ^ 2 ≤ kinetic u
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hR2).mpr
  have hh := (le_div_iff₀ hn2).mp (show ‖scalar u‖ ^ 2 ≤
      (4 * R ^ 2 * kinetic u) / (n : ℝ) ^ 2 by simpa only [div_mul_eq_mul_div] using hb)
  nlinarith

end SFLean.Full.W.MGX122
