module

public import SFLean.Full.ThermalLocal.BridgeNodes
public import SFLean.Full.ThermalLocal.TrialFacts
public import OAI.Analysis.HardSphere.Bridges.ReferenceHit

@[expose] public section

/-! The unscaled collision leaves, from openai/math@1581d4cb (Apache-2.0). -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace SFLean.Full.ThermalLocal
open SFLean.Full.Defs.Paths

theorem endpointTime_val {L : Length} {p : Parameters} (hp : GeometryConditions L p) :
    (endpointTime p).val = p.D⁻¹/(2*p.t) := by
  rw [endpointTime_eq_prefix hp]
  change (1/2:ℝ)*(legEndpointTime p).val = _
  rw [legEndpointTime_val hp]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem collision_event_eq (p : Parameters) (L : Length) (hp : GeometryConditions L p)
    (hL : 50 < L.val) (c : Point) (obstacle : C(Time, Torus L)) :
    {f : Curve | f ∈ trialCutoff p c ∧ ∃ s : Time,
      torusDistance L (projectPoint L (f s)) (obstacle s) ≤ radius p} =
    {f | OAI.HardSphere.Bridge.TrialCutoff L (halfMesh p) (radius p) (oscillationBound p)
      p.Creg (legEndpointTime p) (endpointScale p) c f ∧
        OAI.HardSphere.Bridge.TrialCollision (radius p) (oneCurve obstacle) f} := by
  ext f
  rw [mem_ofPred_eq, mem_ofPred_eq, trial_cutoff_correspondence L p hp hL c f]
  rfl

theorem ennreal_two_mul (x : ℝ) : (2:ℝ≥0∞)*ENNReal.ofReal x = ENNReal.ofReal (2*x) := by
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem reference_mesh_collision : ReferenceMeshCollisionStatement := by
  let k := OAI.HardSphere.Bridge.hitConstant
  have hk : 0 < k := OAI.HardSphere.Bridge.hitConstant_pos
  refine ⟨32*k,by positivity,?_⟩
  intro p L hp hL hC hm c y z hy hz obstacle hreg hsepY hsepZ
  have hr : 0 < radius p := div_pos hp.2.1 hp.1
  have ht := hp.2.2.1
  have hn : (0:ℝ) < halfMesh p := by exact_mod_cast hm.1
  have hq : (0:ℝ) < meshCount p := by exact_mod_cast meshCount_pos hp
  have hqc : (meshCount p : ℝ) = 2*(halfMesh p : ℝ) := by simp [meshCount]; ring
  have hτ : (2*p.t)/(meshCount p : ℝ) = meshDuration p := by
    rw [hqc]
    unfold meshDuration
    field_simp
  rcases hm with ⟨hnat,hr1,hsmall,hτr,hnscale,hwindow,hlarge,hdrift,hiso⟩
  have hreg' := (regular_correspondence L p hp obstacle).mp hreg
  have hy' : ‖y-c‖ ≤ 3 := (pi_norm_le_euclidean (y-c)).trans ((target_cells c 0).2.2 y hy)
  have hz' : ‖z-c‖ ≤ 3 := (pi_norm_le_euclidean (z-c)).trans hz
  have hbound := OAI.HardSphere.Bridge.reference_collision (meshCount_pos hp) y z c
    (oneCurve obstacle) (endpointTime p) hL (by positivity : 0 < 2*p.t) hr hr1
    (Real.rpow_nonneg hp.1.le _) hC (inv_pos.mpr hp.1) (endpointTime_val hp)
    hy' hz' hreg' hsmall (by rw [hτ]; exact hτr)
    (by rw [hqc]; nlinarith) (by rw [hτ]; exact hwindow)
    (by rw [hqc]; nlinarith)
    (by apply (div_le_iff₀ hq).mpr; rw [hqc]; have h := (div_le_iff₀ hn).mp hdrift; nlinarith)
    (hiso.trans hsepY) (hiso.trans hsepZ)
  have he := collision_event_eq p L hp hL c obstacle
  unfold OAI.HardSphere.Bridge.TrialCutoff at he
  rw [← endpointTime_eq_prefix hp] at he
  have he' : {f : Curve | f ∈ trialCutoff p c ∧ ∃ s : Time,
      torusDistance L (projectPoint L (f s)) (obstacle s) ≤ radius p} =
      {f | OAI.HardSphere.PathCutoff.Regular (meshCount p) (radius p) (oscillationBound p)
        p.Creg (endpointTime p) (endpointScale p) (OAI.HardSphere.Bridge.projectCurve L f) ∧
          OAI.HardSphere.Bridge.TrialConfined L c f ∧
            OAI.HardSphere.Bridge.TrialCollision (radius p) (oneCurve obstacle) f} := by
    rw [he]
    ext f
    simp only [mem_ofPred_eq, meshCount]
    tauto
  rw [reference_law_correspondence p.t y z, he']
  apply hbound.trans
  rw [ennreal_two_mul]
  apply ENNReal.ofReal_le_ofReal
  have ha : 0 ≤ p.Creg*p.t*radius p := mul_nonneg (mul_nonneg hC ht.le) hr.le
  have hb : 0 ≤ radius p*(1+oscillationBound p)^3/Real.sqrt (p.D⁻¹/2) := by
    have hR := Real.rpow_nonneg hp.1.le (1/12:ℝ)
    change 0 ≤ radius p*(1+p.D^(1/12:ℝ))^3/Real.sqrt (p.D⁻¹/2)
    positivity
  change 2*(k*(4*p.Creg*(2*p.t)*radius p+
      8*radius p*(1+oscillationBound p)^3/Real.sqrt (p.D⁻¹/2))) ≤ 32*k*meshError p
  calc
    _ = 16*k*meshError p := by unfold meshError; ring
    _ ≤ 32*k*meshError p := mul_le_mul_of_nonneg_right (by linarith) (add_nonneg ha hb)

theorem trial_mesh_collision : TrialMeshCollisionStatement := by
  classical
  let k := OAI.HardSphere.Bridge.hitConstant
  have hk : 0 < k := OAI.HardSphere.Bridge.hitConstant_pos
  refine ⟨32*k,by positivity,?_⟩
  intro p L hp hL hC hm c y z j hy hz obstacle hreg hsepY hsepZ
  have hr : 0 < radius p := div_pos hp.2.1 hp.1
  have ht := hp.2.2.1
  rcases hm with ⟨hn,hr1,hsmall,hτr,hnscale,hwindow,hlarge,hdrift,hiso⟩
  have hreg' := (regular_correspondence L p hp obstacle).mp hreg
  rw [endpointTime_eq_prefix hp] at hreg'
  have hmB : MeasurableSet (targetCell c j) := (target_cells c j).1
  have hvol : (volume : Measure Point) (targetCell c j) ≤ 1 := by
    rw [←coordinateLebesgue_eq, (target_cells c j).2.1]
  have hy' : ‖y-c‖ ≤ 3 := (pi_norm_le_euclidean (y-c)).trans ((target_cells c 0).2.2 y hy)
  have hz' : ‖z-c‖ ≤ 3 := (pi_norm_le_euclidean (z-c)).trans hz
  have hB (u : Point) (hu : u ∈ targetCell c j) : ‖u-c‖ ≤ 3 :=
    (pi_norm_le_euclidean (u-c)).trans ((target_cells c j).2.2 u hu)
  have hdist (a : Point) (ha : ‖a-c‖ ≤ 3) (u : Point) (hu : u ∈ targetCell c j) : ‖u-a‖ ≤ 13 := by
    calc
      _ = ‖(u-c)+(c-a)‖ := by congr 1; abel
      _ ≤ ‖u-c‖+‖c-a‖ := norm_add_le _ _
      _ ≤ 13 := by rw [norm_sub_rev c a]; linarith [hB u hu]
  have hbound := OAI.HardSphere.Bridge.physical_trial_collision_subset (m := 1) (ε := 1) hn
    Finset.univ (fun _ => y) (fun _ => z) c (oneCurve obstacle) (legEndpointTime p)
    hL ht hr hr1 (by norm_num) (Real.rpow_nonneg hp.1.le _) hC (inv_pos.mpr hp.1)
    (legEndpointTime_val hp)
    (fun i j hij => False.elim (hij (Subsingleton.elim _ _)))
    (fun i j hij => False.elim (hij (Subsingleton.elim _ _))) hreg' hsmall hτr hnscale hwindow hlarge
    (by norm_num; exact hdrift) hmB hvol hB (fun _ => hdist y hy') (fun _ => hdist z hz')
    (fun _ _ => hiso.trans hsepY) (fun _ _ => hiso.trans hsepZ)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hbound
  have he := collision_event_eq p L hp hL c obstacle
  simp_rw [he, trial_law_correspondence p.t y z]
  rw [coordinateLebesgue_eq,
    OAI.HardSphere.Bridge.trialCutoffHit_integral (halfMesh p) p.t (radius p) (oscillationBound p)
      p.Creg (endpointScale p) y z c hmB (legEndpointTime p) (oneCurve obstacle)]
  apply hbound.trans
  rw [ennreal_two_mul]
  apply ENNReal.ofReal_le_ofReal
  have ha : 0 ≤ p.Creg*p.t*radius p := mul_nonneg (mul_nonneg hC ht.le) hr.le
  have hb : 0 ≤ radius p*(1+oscillationBound p)^3/Real.sqrt (p.D⁻¹/2) := by
    have hR := Real.rpow_nonneg hp.1.le (1/12:ℝ)
    change 0 ≤ radius p*(1+p.D^(1/12:ℝ))^3/Real.sqrt (p.D⁻¹/2)
    positivity
  norm_num only [inv_one, one_pow, Nat.cast_one, one_add_one_eq_two] at ⊢
  change 2*(k*(8*p.Creg*p.t*radius p*2+
      8*radius p*(1+oscillationBound p)^3/Real.sqrt (p.D⁻¹/2))) ≤ 32*k*meshError p
  calc
    _ = 32*k*(p.Creg*p.t*radius p)+16*k*(radius p*(1+oscillationBound p)^3/Real.sqrt (p.D⁻¹/2)) := by ring
    _ ≤ 32*k*(p.Creg*p.t*radius p)+32*k*(radius p*(1+oscillationBound p)^3/Real.sqrt (p.D⁻¹/2)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (show 16*k ≤ 32*k by linarith) hb)
    _ = _ := by unfold meshError; ring

end SFLean.Full.ThermalLocal
