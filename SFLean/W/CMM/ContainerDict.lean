module

public import SFLean.Full.Contrib.CMM.Container

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.CMM
open SFLean.Full.Contrib
open SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (R3 Time zeroTime oneTime)

theorem intervalTime_eq (a b u : Time) :
    intervalTime a.val b.val u = SFLean.Full.Challenge.V2.Stiffness.Thermal.interval a b u := by
  apply Subtype.ext
  have h := (SFLean.Full.Challenge.V2.Stiffness.Thermal.interval a b u).property
  exact (min_eq_right (max_le zero_le_one h.2)).trans (max_eq_right h.1)

theorem DiameterDictionaryStatement_holds : CMM.DiameterDictionaryStatement := by
  intro a b z
  unfold SFLean.Full.Challenge.V2.Stiffness.Thermal.euclideanDiameter diameterOn
  congr 1
  apply ContinuousMap.ext
  intro u
  change Real.sqrt (∑ c : Fin 3,
    (z (SFLean.Full.Challenge.V2.Stiffness.Thermal.interval a b u.1) c -
     z (SFLean.Full.Challenge.V2.Stiffness.Thermal.interval a b u.2) c)^2) =
      ‖z (intervalTime a.val b.val u.1)-z (intervalTime a.val b.val u.2)‖
  rw [intervalTime_eq, intervalTime_eq, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem mesh_interval {m : ℕ} (j : Fin m) (u : Time) :
    intervalTime ((j:ℝ)/m) (((j:ℝ)+1)/m) u =
      SFLean.Full.Challenge.V2.Stiffness.Thermal.meshTime j u := by
  apply Subtype.ext
  have h := (SFLean.Full.Challenge.V2.Stiffness.Thermal.meshTime j u).property
  have he : (1-u.val)*((j:ℝ)/m)+u.val*(((j:ℝ)+1)/m) = ((j:ℝ)+u.val)/m := by ring
  change min 1 (max 0 _) = _
  rw [he]
  exact (min_eq_right (max_le zero_le_one h.2)).trans (max_eq_right h.1)

theorem mesh_diameter {m : ℕ} (j : Fin m) (z : SinglePath) :
    SFLean.Full.Challenge.V2.Stiffness.Thermal.euclideanDiameter zeroTime oneTime
      (SFLean.Full.Challenge.V2.Stiffness.Thermal.meshLift j z) =
        diameterOn ((j:ℝ)/m) (((j:ℝ)+1)/m) z := by
  have hid (u : Time) :
      SFLean.Full.Challenge.V2.Stiffness.Thermal.interval zeroTime oneTime u = u := by
    apply Subtype.ext
    simp [SFLean.Full.Challenge.V2.Stiffness.Thermal.interval,
      SFLean.Full.Defs.Paths.zeroTime, SFLean.Full.Defs.Paths.oneTime]
  unfold SFLean.Full.Challenge.V2.Stiffness.Thermal.euclideanDiameter diameterOn
  congr 1
  apply ContinuousMap.ext
  intro u
  change Real.sqrt (∑ c : Fin 3,
    (z (SFLean.Full.Challenge.V2.Stiffness.Thermal.meshTime j
      (SFLean.Full.Challenge.V2.Stiffness.Thermal.interval zeroTime oneTime u.1)) c -
     z (SFLean.Full.Challenge.V2.Stiffness.Thermal.meshTime j
      (SFLean.Full.Challenge.V2.Stiffness.Thermal.interval zeroTime oneTime u.2)) c)^2) = _
  simp only [hid, mesh_interval, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem RegularDictionaryStatement_holds : CMM.RegularDictionaryStatement := by
  intro s hs q hq hscale z
  have hD : 0 < SUPC.density q := SUPC.density_pos q hq.2.1 hq.1
  have ht := q.t.property
  have hi : (SUPC.density q)⁻¹ < q.t.val := hscale.1
  have he : 0 ≤ (SUPC.density q)⁻¹/(2*q.t.val) ∧
      (SUPC.density q)⁻¹/(2*q.t.val) ≤ 1 := by
    constructor
    · positivity
    · exact (div_le_one (mul_pos (by norm_num) q.t.property)).mpr (by linarith [hi])
  have hclamp : (SFLean.Full.Challenge.V2.Stiffness.Thermal.endpointTime (SUPC.params s q 0)).val =
      (SUPC.density q)⁻¹/(2*q.t.val) := by
    change min 1 (max 0 ((SUPC.density q)⁻¹/(2*q.t.val))) = _
    rw [max_eq_right he.1, min_eq_right he.2]
  have hm : SFLean.Full.Challenge.V2.Stiffness.Thermal.meshCount (SUPC.params s q 0) =
      meshCount (SUPC.native q) := by
    simp [SFLean.Full.Challenge.V2.Stiffness.Thermal.meshCount, meshCount, two_mul,
      SFLean.Full.Challenge.V2.Stiffness.Thermal.halfMesh, halfMesh,
      SFLean.Full.Challenge.V2.Stiffness.Thermal.radius, radius,
      SUPC.params, SFLean.Full.Challenge.V2.Stiffness.localParameters, SUPC.native, SUPC.density]
  have hd (j : Fin (SFLean.Full.Challenge.V2.Stiffness.Thermal.meshCount (SUPC.params s q 0))) :
      SFLean.Full.Challenge.V2.Stiffness.Thermal.euclideanDiameter
        SFLean.Full.Challenge.V2.Stiffness.Paths.zeroTime
        SFLean.Full.Challenge.V2.Stiffness.Paths.oneTime
        (SFLean.Full.Challenge.V2.Stiffness.Thermal.meshLift j z) =
      diameterOn ((j:ℝ)/SFLean.Full.Challenge.V2.Stiffness.Thermal.meshCount (SUPC.params s q 0))
        (((j:ℝ)+1)/SFLean.Full.Challenge.V2.Stiffness.Thermal.meshCount (SUPC.params s q 0)) z :=
    mesh_diameter j z
  have hdia (a b : SFLean.Full.Challenge.V2.Stiffness.Paths.Time) :
      SFLean.Full.Challenge.V2.Stiffness.Thermal.euclideanDiameter a b z =
        diameterOn a.val b.val z := DiameterDictionaryStatement_holds a b z
  unfold SFLean.Full.Challenge.V2.Stiffness.Thermal.regularLift
  simp_rw [hd, hdia, hm]
  simp only [SFLean.Full.Challenge.V2.Stiffness.Thermal.reverse, hclamp]
  rw [hm]
  rfl

theorem FrozenStatisticMeasurabilityStatement_holds :
    CMM.FrozenStatisticMeasurabilityStatement := by
  intro s _ q _ E A
  exact SUPC.statistic_measurable s q E A

theorem StatisticDictionaryStatement_holds : CMM.StatisticDictionaryStatement := by
  intro s hs q hq hscale E A x
  have he (i : Fin q.N) :
      SUPC.pathEvent s q E
        (SFLean.Full.Challenge.V2.Stiffness.Paths.containerParticlePath q.N x i) ↔
      pathEvent (SUPT.spatial s) (SUPC.native q) E (particle x i) := by
    cases E with
    | all => rfl
    | diameter => exact Iff.of_eq (congrArg (1 < ·)
        (DiameterDictionaryStatement_holds zeroTime oneTime (particle x i)))
    | irregular => exact not_congr (RegularDictionaryStatement_holds s hs q hq hscale (particle x i))
  have hv (v : Site) (i : Fin q.N) :
      SFLean.Full.Challenge.V2.Stiffness.containerVisits v x i ↔
      visits (SUPC.native q).geometry v (particle x i) := Iff.rfl
  simp only [SUPC.statistic, SUPC.markedCount, markedStatistic, visitsTo,
    Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [he, hv]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h <;> simp [h]

end SFLean.Full.W.CMM
