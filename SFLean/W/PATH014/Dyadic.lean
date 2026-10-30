module

public import SFLean.Full.Defs.Paths.LiftNodes
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.PATH014

open SFLean.Full.Defs.Paths

theorem meshTime_val (m k : ℕ) (hk : k ≤ 2 ^ m) :
    (meshTime m k).val = (k : ℝ) / (2 : ℝ) ^ m := by
  change min 1 ((k : ℝ) / (2 : ℝ) ^ m) = _
  exact min_eq_right ((div_le_one (by positivity : (0 : ℝ) < 2 ^ m)).2
    (by exact_mod_cast hk))

theorem meshTime_zero (m : ℕ) : meshTime m 0 = zeroTime := by
  apply Subtype.ext
  simp [meshTime, zeroTime]

theorem meshTime_last (m : ℕ) : meshTime m (2 ^ m) = oneTime := by
  apply Subtype.ext
  simp [meshTime, oneTime]

theorem meshTime_dist (m k : ℕ) (hk : k < 2 ^ m) :
    dist (meshTime m (k + 1)) (meshTime m k) = 1 / (2 : ℝ) ^ m := by
  rw [Subtype.dist_eq, Real.dist_eq,
    meshTime_val m (k + 1) (Nat.succ_le_of_lt hk),
    meshTime_val m k (Nat.le_of_lt hk)]
  simp only [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
  exact abs_of_pos (by positivity)

theorem eventually_small_mesh_increments (f : C(Time, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ k < 2 ^ m,
      |f (meshTime m (k + 1)) - f (meshTime m k)| < ε := by
  obtain ⟨δ, hδ, hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
  have hlim : Tendsto (fun m : ℕ => 1 / (2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with m hm
  intro k hk
  have hd : dist (meshTime m (k + 1)) (meshTime m k) < δ := by
    rw [meshTime_dist m k hk]
    exact hm
  simpa only [Real.dist_eq] using hf hd

theorem centered_representative_eq (L : Length) (v : ℝ) (hv : |v| < L.val / 2) :
    (QuotientAddGroup.equivIcoMod L.property (-(L.val / 2))
      (v : AddCircle L.val)).val = v := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  change (AddCircle.equivIco L.val (-(L.val / 2)) (v : AddCircle L.val)).val = v
  apply AddCircle.equivIco_coe_of_mem
  constructor <;> linarith [(abs_lt.mp hv).1, (abs_lt.mp hv).2]

theorem LiftDyadicStabilizationStatement_holds :
    SFLean.Full.Defs.Paths.LiftDyadicStabilizationStatement := by
  intro L x z hz
  have hc (c : Fin 3) : ∀ᶠ m in atTop, ∀ k < 2 ^ m,
      |z (meshTime m (k + 1)) c - z (meshTime m k) c| < L.val / 2 :=
    eventually_small_mesh_increments ⟨fun t => z t c, by fun_prop⟩
      (L.val / 2) (half_pos L.property)
  filter_upwards [Filter.eventually_all.mpr hc] with m hm
  ext c
  change (∑ k ∈ Finset.range (2 ^ m),
    (QuotientAddGroup.equivIcoMod L.property (-(L.val / 2))
      (x (meshTime m (k + 1)) c - x (meshTime m k) c)).val) =
    z oneTime c - z zeroTime c
  calc
    _ = ∑ k ∈ Finset.range (2 ^ m),
        (z (meshTime m (k + 1)) c - z (meshTime m k) c) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← hz (meshTime m (k + 1)) c, ← hz (meshTime m k) c, ← AddCircle.coe_sub]
      exact centered_representative_eq L _ (hm c k (Finset.mem_range.mp hk))
    _ = z oneTime c - z zeroTime c := by
      rw [Finset.sum_range_sub (fun k => z (meshTime m k) c), meshTime_last, meshTime_zero]

end SFLean.Full.W.PATH014
