module

public import SFLean.W.F2LTO011.Transport
public import SFLean.W.F2LTO011.Targets

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO011

open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem raw_obstacle_estimate (p : SlabParams) (hp : standing p) (H : ℝ)
    (s : SlabSample p) (hs : validSample p s) (v : Cell p) (hc : certificate p H v s)
    (hden : 8*p.α^2 ≤ D p) :
    failureSumV2 p s v (fun i ω => cutoffSuccess p v ω → obstacleSuccess p s i ω) ≤
      (targets p v).card*(visitors p s v).card*(2*ENNReal.ofReal
        (OAI.HardSphere.Bridge.hitConstant*(8*p.sc.Creg*p.t.val*r p*
          ((s0 p)⁻¹^3+((sourceRows p s v).card : ℝ))+
            8*r p*(1+D p^(1/12 : ℝ))^3/Real.sqrt ((D p)⁻¹/2)))) := by
  let E := sourceRows p s v
  let e := E.equivFin.symm
  let label : Fin E.card → Row p := fun i => (e i).val
  let y : Fin E.card → Fin 3 → ℝ := fun i c =>
    nearestLift p (cellCenter p v) (s.1.1 (label i)) c
  let z : Fin E.card → Fin 3 → ℝ := fun i c =>
    nearestLift p (cellCenter p v) (s.1.2 (s.2.1.val (label i))) c
  let center : Fin 3 → ℝ := fun c => (v c).val
  let ω : Row p → OAI.HardSphere.ConfigurationPath 1 (side p) :=
    fun k => SFLean.Full.ThermalLocal.oneCurve (pathOf p s k)
  let J := visitors p s v
  let ζ : ℝ≥0∞ := 2*ENNReal.ofReal
    (OAI.HardSphere.Bridge.hitConstant*(8*p.sc.Creg*p.t.val*r p*((s0 p)⁻¹^3+(E.card : ℝ))+
      8*r p*(1+D p^(1/12 : ℝ))^3/Real.sqrt ((D p)⁻¹/2)))
  have hel (i : Fin E.card) : sourceEligible p s v (label i) :=
    (Finset.mem_filter.mp (e i).property).2
  have hinj : Function.Injective label := Subtype.val_injective.comp e.injective
  have hsum (F : Row p → ℝ≥0∞) : (∑ i ∈ E, F i) = ∑ i : Fin E.card, F (label i) := by
    rw [← Finset.sum_coe_sort]
    exact (e.sum_comp (fun i : E => F i.val)).symm
  have hD : 0 < D p := by linarith [hp.2.2.2.1]
  have hr := standing_r_pos p hp
  have ht := p.t.property
  have hn := standing_mt_pos p hp
  have hnr : (0 : ℝ) < mt p := Nat.cast_pos.mpr hn
  have hsc := hp.1
  have hs0 : 0 < s0 p := by unfold s0; exact mul_pos hsc.2.2.2.2.1.1 (Real.rpow_pos_of_pos hD _)
  have hscale := hp.2.2.2.2.2.2.2.1
  have hL : 50 < (side p).val := by
    change (50 : ℝ) < p.K.val
    exact_mod_cast (show 50 < p.K.val by have := hp.2.2.1; omega)
  have hprojY (i : Fin E.card) : OAI.HardSphere.Bridge.projectPoint (side p) (y i) =
      s.1.1 (label i) := by
    dsimp [y]
    rw [nearestLift_coordinates]
    exact OAI.HardSphere.Bridge.nearestLift_project _ _ _
  have hprojZ (i : Fin E.card) : OAI.HardSphere.Bridge.projectPoint (side p) (z i) =
      s.1.2 (s.2.1.val (label i)) := by
    dsimp [z]
    rw [nearestLift_coordinates]
    exact OAI.HardSphere.Bridge.nearestLift_project _ _ _
  have hnearY (i : Fin E.card) : ‖y i-center‖ ≤ 3 := by
    dsimp [y,center]
    rw [nearestLift_coordinates]
    exact (OAI.HardSphere.Bridge.nearestLift_bound (side p) _ _
      (OAI.HardSphere.Groups.centeredCell_distance ((inCell_iff_centered p v _).mp (hel i).1))).trans
        (by norm_num)
  have hnearZ (i : Fin E.card) : ‖z i-center‖ ≤ 3 := by
    dsimp [z,center]
    rw [nearestLift_coordinates]
    exact OAI.HardSphere.Bridge.nearestLift_bound _ _ _ (hel i).2.1
  have hsepY (i j : Fin E.card) (hij : i ≠ j) :
      (s0 p)^2 ≤ OAI.HardSphere.GaussianPacking.square (y i-y j) := by
    have hd := (hel i).2.2.1 (label j) (hinj.ne hij.symm)
    have hh := OAI.HardSphere.Groups.projection_square_distance (side p) (y i) (y j)
    rw [hprojY,hprojY] at hh
    exact (pow_le_pow_left₀ hs0.le hd.le 2).trans hh
  have hsepZ (i j : Fin E.card) (hij : i ≠ j) :
      (s0 p)^2 ≤ OAI.HardSphere.GaussianPacking.square (z i-z j) := by
    have hd := (hel i).2.2.2.1 (s.2.1.val (label j)) (s.2.1.property.1.ne (hinj.ne hij.symm))
    have hh := OAI.HardSphere.Groups.projection_square_distance (side p) (z i) (z j)
    rw [hprojZ,hprojZ] at hh
    exact (pow_le_pow_left₀ hs0.le hd.le 2).trans hh
  have hreg (j : Row p) (hj : j ∈ J) : OAI.HardSphere.PathCutoff.Regular (mt p+mt p)
      (r p) (D p^(1/12 : ℝ)) p.sc.Creg
      (OAI.HardSphere.Wiener.prefixTime OAI.HardSphere.Bridge.midpointTime (legEndpoint p))
      (s0 p/8) (ω j) := by
    have hh := regular_to_donor p hp (pathOf p s j) (hc.2.2.2.2.1 j hj)
    simpa only [two_mul,endpoint_eq_prefix p hp] using hh
  have hτr : p.t.val/(mt p : ℝ) ≤ r p^2 := by
    apply (div_le_iff₀ hnr).mpr
    have hh := Nat.le_ceil (p.t.val/r p^2)
    change p.t.val/r p^2 ≤ (mt p : ℝ) at hh
    have hh' := (div_le_iff₀ (sq_pos_of_pos hr)).mp hh
    nlinarith
  have hnscale : (mt p : ℝ)*r p^2 ≤ 2*p.t.val := by
    have hh := (le_div_iff₀ hnr).mp hscale.1
    nlinarith
  have hlarge : 8*p.t.val ≤ (mt p : ℝ)*(D p)⁻¹ := by
    have hrr : 8*r p^2 ≤ (D p)⁻¹ := by
      unfold r
      field_simp
      nlinarith
    have hh := (div_le_iff₀ hnr).mp hτr
    nlinarith
  have hdrift : 2*13/(mt p : ℝ) ≤ r p := by
    have hh := hscale.2.2.2.2.1
    have he : 60*(p.t.val/(mt p : ℝ))/p.t.val = 60/(mt p : ℝ) := by field_simp
    rw [he] at hh
    exact (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ)*13 ≤ 60) hnr.le).trans hh
  have hiso : r p+2*(s0 p/8) < s0 p := by linarith [hscale.2.2.2.2.2.1]
  have hfar (j : Row p) (hj : j ∉ J) (q : Time) :
      12 < OAI.HardSphere.torusDistance (side p) (ω j q 0)
        (OAI.HardSphere.Bridge.projectPoint (side p) center) := by
    apply lt_of_not_ge
    intro hq
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q,hq⟩)
  have htarget (w : Cell p) (hw : w ∈ targets p v) :
      (∑ i ∈ E, ∫⁻ u in targetBoxV2 p v w,
        (trialLawV2 p s v i u) {η | ¬(cutoffSuccess p v η → obstacleSuccess p s i η)} ∂euclideanLebesgue) ≤
          (J.card : ℝ≥0∞)*ζ := by
    let A : Fin E.card → Set C(Time,Fin 3 → ℝ) := fun i =>
      {f | OAI.HardSphere.Bridge.TrialCutoff (side p) (mt p) (r p) (D p^(1/12 : ℝ))
        p.sc.Creg (legEndpoint p) (s0 p/8) center f ∧
        ∃ k, k ≠ label i ∧ OAI.HardSphere.Bridge.TrialCollision (r p) (ω k) f}
    have hA (i : Fin E.card) : MeasurableSet (A i) := by
      apply (OAI.HardSphere.Bridge.trialCutoff_measurable (side p) (mt p) (r p)
        (D p^(1/12 : ℝ)) p.sc.Creg (legEndpoint p) (s0 p/8) center).inter
      change MeasurableSet {f | ∃ k, k ≠ label i ∧ OAI.HardSphere.Bridge.TrialCollision (r p) (ω k) f}
      simp only [ofPred_exists]
      apply MeasurableSet.iUnion
      intro k
      by_cases hki : k = label i
      · simp only [hki,ne_eq,not_true_eq_false,false_and,ofPred_false]
        exact MeasurableSet.empty
      · simpa only [hki,ne_eq,not_false_eq_true,true_and] using
          (OAI.HardSphere.Bridge.trialCollision_closed (r p) (ω k)).measurableSet
    rw [hsum]
    calc
      _ ≤ ∑ i : Fin E.card, ∫⁻ u in coordinateBox p v w,
          OAI.HardSphere.Bridge.trialKernel p.t.val (y i) (z i) u (A i)
            ∂(volume : Measure (Fin 3 → ℝ)) := by
        apply Finset.sum_le_sum
        intro i _
        apply (lintegral_mono (fun u => trial_obstacle_measure_le p hp s v (label i) (hel i) u)).trans
        apply le_of_eq
        rw [targetBox_preimage]
        exact coordinates_preserving.setLIntegral_comp_preimage (coordinateBox_measurable p v w)
          ((OAI.HardSphere.Bridge.trialKernel p.t.val (y i) (z i)).measurable_coe (hA i))
      _ ≤ _ := by
        apply physical_obstacle_sum hn y z center ω label J (legEndpoint p)
          hL ht hr (by linarith [hscale.2.2.2.2.2.1,hscale.2.2.2.2.2.2]) hs0
          (Real.rpow_nonneg hD.le _) hsc.2.2.2.2.2.le (inv_pos.mpr hD) (legEndpoint_val p hp)
          hsepY hsepZ hreg hscale.2.2.2.1.le hτr hnscale
          (by linarith [hscale.2.1]) hlarge hdrift (coordinateBox_measurable p v w)
          (by rw [coordinateBox_volume]) (coordinateBox_near p hp v w hw)
        · intro i u hu
          have hh := norm_sub_le (u-center) (y i-center)
          have he : (u-center)-(y i-center) = u-y i := by abel
          rw [he] at hh
          linarith [hnearY i,coordinateBox_near p hp v w hw u hu]
        · intro i u hu
          have hh := norm_sub_le (u-center) (z i-center)
          have he : (u-center)-(z i-center) = u-z i := by abel
          rw [he] at hh
          linarith [hnearZ i,coordinateBox_near p hp v w hw u hu]
        · intro j _ i hji
          rw [hprojY]
          change r p+2*(s0 p/8) < torusDistance (side p) (s.1.1 (label i)) (pathOf p s j zeroTime)
          rw [(hs.2 j).1]
          exact hiso.trans ((hel i).2.2.1 j hji)
        · intro j _ i hji
          rw [hprojZ]
          change r p+2*(s0 p/8) < torusDistance (side p)
            (s.1.2 (s.2.1.val (label i))) (pathOf p s j oneTime)
          rw [(hs.2 j).2]
          exact hiso.trans ((hel i).2.2.2.1 _ (s.2.1.property.1.ne hji))
        · exact hfar
  unfold failureSumV2
  rw [Finset.sum_comm]
  apply (Finset.sum_le_sum htarget).trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  change ((targets p v).card : ℝ≥0∞)*((J.card : ℝ≥0∞)*ζ) ≤
    ((targets p v).card : ℝ≥0∞)*(J.card : ℝ≥0∞)*ζ
  exact le_of_eq (mul_assoc _ _ _).symm

end SFLean.Full.W.F2LTO011
