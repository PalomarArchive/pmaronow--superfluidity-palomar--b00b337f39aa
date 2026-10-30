module

public import SFLean.W.LNX014.BridgeAdapter

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.LNX014

open SFLean.Full.NCRI

def projected (L : Length) (p : Path) : OAI.HardSphere.ConfigurationPath 1 L :=
  OAI.HardSphere.Bridge.projectCurve L (coordinates p)

theorem projection_distance_le (L : Length) (x y : R3) :
    OAI.HardSphere.torusDistance L
      (OAI.HardSphere.Bridge.projectPoint L (WithLp.ofLp x))
      (OAI.HardSphere.Bridge.projectPoint L (WithLp.ofLp y)) ≤ dist x y := by
  rw [OAI.HardSphere.torusDistance, EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j hj
  apply pow_le_pow_left₀ dist_nonneg
  change dist (x j : AddCircle L.val) (y j : AddCircle L.val) ≤ dist (x j) (y j)
  rw [dist_eq_norm, ← AddCircle.coe_sub, dist_eq_norm]
  exact QuotientAddGroup.norm_mk_le_norm

theorem projected_diameter_le (L : Length) (p : Path) (a b : Time) (hab : a ≤ b) :
    OAI.HardSphere.PathCutoff.intervalDiameter a b (projected L p) ≤ diameter a b p := by
  apply OAI.HardSphere.PathCutoff.intervalDiameter_le a b _ Metric.diam_nonneg
  intro u v
  apply (projection_distance_le L _ _).trans
  have hbounded : Bornology.IsBounded (p '' Icc a b) :=
    (isCompact_Icc.image p.continuous).isBounded
  have hab' : a.val ≤ b.val := hab
  apply Metric.dist_le_diam_of_mem hbounded
  all_goals
    apply mem_image_of_mem
    constructor
    · change a.val ≤ (1 - _) * a.val + _ * b.val
      nlinarith [mul_nonneg u.property.1 (sub_nonneg.mpr hab'),
        mul_nonneg v.property.1 (sub_nonneg.mpr hab')]
    · change (1 - _) * a.val + _ * b.val ≤ b.val
      nlinarith [mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr hab'),
        mul_nonneg (sub_nonneg.mpr v.property.2) (sub_nonneg.mpr hab')]

theorem projected_mesh (L : Length) {q : ℕ} (j : Fin q) (p : Path) :
    OAI.HardSphere.PathCutoff.meshSegment j (projected L p) =
      projected L (meshPath j p) := rfl

theorem projected_regular (L : Length) (s : Spatial) {D α t : ℝ}
    (hD : 0 < D) (hα : 0 < α) (ht : 0 < t) (p : Path) (hp : regular s D α t p) :
    OAI.HardSphere.PathCutoff.Regular (meshCount D α t) (α/D)
      (D ^ (1/12 : ℝ)) s.Creg (clampTime (D⁻¹/(2*t))) (closeScale s D/8)
      (projected L p) := by
  have hq : 0 < meshCount D α t := by
    unfold meshCount
    have : 0 < ⌈t/(α/D)^2⌉₊ := Nat.ceil_pos.mpr (by positivity)
    omega
  have hqreal : 0 < (meshCount D α t : ℝ) := by exact_mod_cast hq
  have hratio (j : Fin (meshCount D α t)) :
      OAI.HardSphere.PathCutoff.diameterRatio (α/D)
        (OAI.HardSphere.PathCutoff.meshSegment j (projected L p)) ≤
      diameter 0 1 (meshPath j p)/(α/D) := by
    rw [projected_mesh]
    exact div_le_div_of_nonneg_right
      (projected_diameter_le L (meshPath j p) 0 1 zero_le_one) (by positivity)
  refine ⟨⟨fun j => (hratio j).trans (hp.1 j), ?_⟩, ?_, ?_⟩
  · calc
      ∑ j : Fin (meshCount D α t),
          OAI.HardSphere.PathCutoff.cubicCost (α/D)
            (OAI.HardSphere.PathCutoff.meshSegment j (projected L p)) ≤
          ∑ j : Fin (meshCount D α t), (1+diameter 0 1 (meshPath j p)/(α/D))^3 := by
        apply Finset.sum_le_sum
        intro j hj
        apply pow_le_pow_left₀
        · exact add_nonneg zero_le_one
            (OAI.HardSphere.PathCutoff.diameterRatio_nonneg (by positivity) _)
        · exact add_le_add_right (hratio j) 1
      _ ≤ s.Creg*(meshCount D α t : ℝ) := by
        have h := hp.2.1
        rw [← div_eq_inv_mul] at h
        exact (div_le_iff₀ hqreal).mp h
  · exact (projected_diameter_le L p 0 _ (by exact (clampTime _).property.1)).trans hp.2.2.1
  · exact (projected_diameter_le L p _ 1 (by exact (reverseTime _).property.2)).trans hp.2.2.2

theorem projection_distance_eq (L : Length) (x y : R3)
    (h : ∀ j : Fin 3, |x j-y j| ≤ L.val/2) :
    OAI.HardSphere.torusDistance L
      (OAI.HardSphere.Bridge.projectPoint L (WithLp.ofLp x))
      (OAI.HardSphere.Bridge.projectPoint L (WithLp.ofLp y)) = dist x y := by
  rw [OAI.HardSphere.torusDistance, EuclideanSpace.dist_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [OAI.HardSphere.Bridge.scalar_dist_eq (x j) (y j) (h j), Real.dist_eq]

theorem exists_projection_endpoint_distances (y z : R3) (c : Path) :
    ∃ L : Length, 50 < L.val ∧
      OAI.HardSphere.torusDistance L
        (OAI.HardSphere.Bridge.projectPoint L (WithLp.ofLp y)) (projected L c 0 0) =
          dist y (c 0) ∧
      OAI.HardSphere.torusDistance L
        (OAI.HardSphere.Bridge.projectPoint L (WithLp.ofLp z)) (projected L c 1 0) =
          dist z (c 1) := by
  let L : Length := ⟨100 + 2*dist y (c 0) + 2*dist z (c 1), by positivity⟩
  refine ⟨L, ?_, ?_, ?_⟩
  · dsimp [L]
    linarith [dist_nonneg (x := y) (y := c 0), dist_nonneg (x := z) (y := c 1)]
  · apply projection_distance_eq
    intro j
    have h := PiLp.norm_apply_le (y-c 0) j
    change |y j-c 0 j| ≤ L.val/2
    change |y j-c 0 j| ≤ ‖y-c 0‖ at h
    dsimp [L]
    rw [dist_eq_norm]
    linarith [dist_nonneg (x := z) (y := c 1)]
  · apply projection_distance_eq
    intro j
    have h := PiLp.norm_apply_le (z-c 1) j
    change |z j-c 1 j| ≤ L.val/2
    change |z j-c 1 j| ≤ ‖z-c 1‖ at h
    dsimp [L]
    rw [dist_eq_norm z]
    linarith [dist_nonneg (x := y) (y := c 0)]

end SFLean.Full.W.LNX014
