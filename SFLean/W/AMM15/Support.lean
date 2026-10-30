module

public import SFLean.Full.Contrib.AMM.KernelLeaves
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM15
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

theorem cutoff_project_eq (L : Length) (A : Finset Site) (n : ℕ) (x y : R3)
    (h : project L x = project L y) :
    cutoff (.torus L) A n x = cutoff (.torus L) A n y := by
  simp only [cutoff, distanceTo, distance, h]

theorem cutoff_lift (L : Length) (A : Finset Site) (n : ℕ) (z : R3) (k : Sector 1) :
    cutoff (.torus L) A n (liftedEndpoint 1 L (fun _ => z) k 0) =
      cutoff (.torus L) A n z := by
  apply cutoff_project_eq
  ext c
  simp [project, liftedEndpoint, integerVector, mul_comm L.val]

theorem euclidean_endpoints (u : ℝ) (X Y : Start 1) :
    ∀ᵐ w ∂euclideanBridge 1 (duration u) X Y,
      w zeroTime = X ∧ w oneTime = Y :=
  Measure.ae_smul_measure (OAIBridge.euclidean_endpoint 1 (duration u) X Y).2 _

theorem freeBridge_cutoff_endpoints (g : Geometry) (u : ℝ) (A : Finset Site)
    (n : ℕ) (y z : R3) :
    ∀ᵐ w ∂freeBridge g 1 u (fun _ => y) (fun _ => z),
      cutoff g A n (particle w 0 zeroTime) = cutoff g A n y ∧
      cutoff g A n (particle w 0 oneTime) = cutoff g A n z := by
  cases g with
  | container U =>
    filter_upwards [euclidean_endpoints u (fun _ => y) (fun _ => z)] with w hw
    change cutoff _ _ _ (w zeroTime 0) = _ ∧ cutoff _ _ _ (w oneTime 0) = _
    rw [hw.1, hw.2]
    exact ⟨rfl, rfl⟩
  | torus L =>
    apply Measure.ae_sum_iff.mpr
    intro k
    filter_upwards [euclidean_endpoints u (fun _ => y)
      (liftedEndpoint 1 L (fun _ => z) k)] with w hw
    change cutoff _ _ _ (w zeroTime 0) = _ ∧ cutoff _ _ _ (w oneTime 0) = _
    rw [hw.1, hw.2]
    exact ⟨rfl, cutoff_lift L A n z k⟩

theorem unmarked_cutoffs (s : Spatial) (k : KernelConstants) (j : KernelJob)
    (hj : kernelJobValid s k j) (hb : Fix2.THM2.BinGeometryStatementV2 j)
    (hu : 0 < unmarkedKernel s j) :
    cutoff j.q.geometry j.A j.n j.y = 1 ∧ cutoff j.q.geometry j.A j.n j.z = 1 := by
  by_contra hn
  have hz : unmarkedKernel s j = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [freeBridge_cutoff_endpoints j.q.geometry (delta j.q) j.A j.n
      j.y j.z] with w hw
    intro he
    have hc := (hb hj.1.1 hj.2.2.2.2.2.1 (particle w 0) he.2.1).2.2 he.2.2
    exact hn ⟨hw.1 ▸ hc.1, hw.2 ▸ hc.2⟩
  exact (ne_of_gt hu) hz

end SFLean.Full.W.AMM15
