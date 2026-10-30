module

public import SFLean.W.F2LTO011.Sources
public import SFLean.W.PATH016.PhysicalBridgeLaw
public import SFLean.Full.ThermalLocal.TrialFacts
public import OAI.Analysis.HardSphere.Bridges.ReferenceHit

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO011

open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

def combinedTrial (p : SlabParams) (b c : C(Time,R3)) : RowPath p :=
  ⟨fun q => project (side p) (b (minusTime q)+c (plusTime q)-b oneTime), by
    unfold project minusTime plusTime
    fun_prop⟩

theorem combinedTrial_continuous (p : SlabParams) :
    Continuous (fun z : C(Time,R3) × C(Time,R3) => combinedTrial p z.1 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (C(Time,R3) × C(Time,R3)) × Time =>
    project (side p) (z.1.1 (minusTime z.2)+z.1.2 (plusTime z.2)-z.1.1 oneTime))
  unfold project minusTime plusTime
  fun_prop

theorem glueTrial_eq_combined (p : SlabParams) (b c : C(Time,R3))
    (hbc : c zeroTime = b oneTime) : glueTrial p b c = combinedTrial p b c := by
  have hcand : ∀ q : Time, combinedTrial p b c q =
      if q.val ≤ 1/2 then project (side p) (b (minusTime q))
        else project (side p) (c (plusTime q)) := by
    intro q
    change project (side p) (b (minusTime q)+c (plusTime q)-b oneTime) = _
    split_ifs with hq
    · have he : plusTime q = zeroTime := by
        apply Subtype.ext
        change max 0 (2*q.val-1) = 0
        exact max_eq_left (by linarith)
      rw [he,hbc,add_sub_cancel_right]
    · have he : minusTime q = oneTime := by
        apply Subtype.ext
        change min 1 (2*q.val) = 1
        exact min_eq_left (by linarith)
      rw [he,add_sub_cancel_left]
  have hglue := Classical.epsilon_spec
    (p := fun ω : RowPath p => ∀ q : Time, ω q =
      if q.val ≤ 1/2 then project (side p) (b (minusTime q))
        else project (side p) (c (plusTime q))) ⟨combinedTrial p b c,hcand⟩
  apply ContinuousMap.ext
  intro q
  exact (hglue q).trans (hcand q).symm

theorem halfBridge_endpoints (p : SlabParams) (x y : R3) :
    ∀ᵐ b ∂normalizedHalfBridge p x y, b zeroTime = x ∧ b oneTime = y := by
  have he := SFLean.Full.Defs.Paths.OAIBridge.euclidean_endpoint 1 p.t (fun _ => x) (fun _ => y)
  have hmap : Measurable (fun z : ContainerPath 1 => containerParticlePath 1 z 0) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ContainerPath 1 × Time => z.1 z.2 0)
    fun_prop
  have hset : MeasurableSet {b : C(Time,R3) | b zeroTime = x ∧ b oneTime = y} :=
    (measurableSet_eq_fun (ContinuousMap.measurable_eval zeroTime) measurable_const).inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval oneTime) measurable_const)
  apply (ae_map_iff hmap.aemeasurable hset).2
  filter_upwards [he.2] with z hz
  exact ⟨congrFun hz.1 0,congrFun hz.2 0⟩

theorem halfBridge_law (p : SlabParams) (x y : R3) :
    normalizedHalfBridge p x y = OAI.HardSphere.Bridge.law.map
      (fun β => SFLean.Full.ThermalLocal.euclideanCurve
        (OAI.HardSphere.Bridge.leg p.t.val (fun c => x c) (fun c => y c) β)) := by
  have he := SFLean.Full.W.PATH016.PhysicalBridgeLawCorrespondenceStatement_holds p.t x y
  have hE := SFLean.Full.ThermalLocal.euclideanCurve_continuous.measurable
  have hL := (OAI.HardSphere.Bridge.leg_continuous p.t.val (fun c => x c) (fun c => y c)).measurable
  have hh := congrArg (fun μ => μ.map SFLean.Full.ThermalLocal.euclideanCurve) he
  rw [Measure.map_map hE SFLean.Full.W.PATH016.continuous_forget_particle.measurable,
    Measure.map_map hE hL] at hh
  exact hh

theorem trialLaw_eq_combined (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (i : Row p) (u : R3) : trialLawV2 p s v i u =
    ((normalizedHalfBridge p (nearestLift p (cellCenter p v) (s.1.1 i)) u).prod
      (normalizedHalfBridge p u (nearestLift p (cellCenter p v) (s.1.2 (s.2.1.val i))))).map
        (fun z => combinedTrial p z.1 z.2) := by
  let μ := normalizedHalfBridge p (nearestLift p (cellCenter p v) (s.1.1 i)) u
  let ν := normalizedHalfBridge p u (nearestLift p (cellCenter p v) (s.1.2 (s.2.1.val i)))
  let : IsProbabilityMeasure μ := by dsimp [μ]; rw [halfBridge_law]; infer_instance
  let : IsProbabilityMeasure ν := by dsimp [ν]; rw [halfBridge_law]; infer_instance
  apply Measure.map_congr
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae
    (halfBridge_endpoints p (nearestLift p (cellCenter p v) (s.1.1 i)) u)
  have hsnd := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae
    (halfBridge_endpoints p u (nearestLift p (cellCenter p v) (s.1.2 (s.2.1.val i))))
  filter_upwards [hfst,hsnd] with z hz hz'
  exact glueTrial_eq_combined p z.1 z.2 (hz'.1.trans hz.2.symm)

theorem halfBridge_law_pinned (p : SlabParams) (x y : R3) :
    normalizedHalfBridge p x y = OAI.HardSphere.Bridge.law.map
      (fun β => SFLean.Full.ThermalLocal.euclideanCurve
        (OAI.HardSphere.Bridge.leg p.t.val (fun c => x c) (fun c => y c)
          (OAI.HardSphere.Bridge.pinned β))) := by
  rw [halfBridge_law]
  have hG := SFLean.Full.ThermalLocal.euclideanCurve_continuous.measurable.comp
    (OAI.HardSphere.Bridge.leg_continuous p.t.val (fun c => x c) (fun c => y c)).measurable
  have hh := Measure.map_map (μ := OAI.HardSphere.Bridge.law) hG
    OAI.HardSphere.Bridge.pinned_continuous.measurable
  rw [OAI.HardSphere.Bridge.pinned_law] at hh
  exact hh

theorem halfBridge_law_reversed (p : SlabParams) (x y : R3) :
    normalizedHalfBridge p x y = OAI.HardSphere.Bridge.law.map
      (fun β => SFLean.Full.ThermalLocal.euclideanCurve
        ((OAI.HardSphere.Bridge.leg p.t.val (fun c => y c) (fun c => x c)
          (OAI.HardSphere.Bridge.pinned β)).comp OAI.HardSphere.Wiener.reverseTime)) := by
  let H := fun β => OAI.HardSphere.Bridge.reverseNoise (OAI.HardSphere.Bridge.pinned β)
  have hH : Measurable H := OAI.HardSphere.Bridge.reverseNoise_preserving.measurable.comp
    OAI.HardSphere.Bridge.pinned_continuous.measurable
  have hpush : OAI.HardSphere.Bridge.law.map H = OAI.HardSphere.Bridge.law := by
    change OAI.HardSphere.Bridge.law.map
      (OAI.HardSphere.Bridge.reverseNoise ∘ OAI.HardSphere.Bridge.pinned) = _
    rw [← Measure.map_map OAI.HardSphere.Bridge.reverseNoise_preserving.measurable
      OAI.HardSphere.Bridge.pinned_continuous.measurable,
      OAI.HardSphere.Bridge.pinned_law,OAI.HardSphere.Bridge.reverseNoise_preserving.map_eq]
  rw [halfBridge_law]
  have hh := Measure.map_map (μ := OAI.HardSphere.Bridge.law)
    (SFLean.Full.ThermalLocal.euclideanCurve_continuous.measurable.comp
      (OAI.HardSphere.Bridge.leg_continuous p.t.val (fun c => x c) (fun c => y c)).measurable) hH
  rw [hpush] at hh
  apply hh.trans
  congr 1
  funext β
  apply congrArg SFLean.Full.ThermalLocal.euclideanCurve
  ext q c
  exact congrFun (OAI.HardSphere.Bridge.leg_reverse p.t.val (fun c => y c) (fun c => x c)
    (OAI.HardSphere.Bridge.pinned β) q) c

theorem trialLaw_eq_donor (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (i : Row p) (u : R3) :
    trialLawV2 p s v i u =
      (OAI.HardSphere.Bridge.trialKernel p.t.val
        (fun c => nearestLift p (cellCenter p v) (s.1.1 i) c)
        (fun c => nearestLift p (cellCenter p v) (s.1.2 (s.2.1.val i)) c)
        (fun c => u c)).map (SFLean.Full.ThermalLocal.projectCurve (side p)) := by
  let x := nearestLift p (cellCenter p v) (s.1.1 i)
  let z := nearestLift p (cellCenter p v) (s.1.2 (s.2.1.val i))
  let F := fun β => SFLean.Full.ThermalLocal.euclideanCurve
    (OAI.HardSphere.Bridge.leg p.t.val (fun c => x c) (fun c => u c)
      (OAI.HardSphere.Bridge.pinned β))
  let G := fun β => SFLean.Full.ThermalLocal.euclideanCurve
    ((OAI.HardSphere.Bridge.leg p.t.val (fun c => z c) (fun c => u c)
      (OAI.HardSphere.Bridge.pinned β)).comp OAI.HardSphere.Wiener.reverseTime)
  have hF : Measurable F := by
    exact SFLean.Full.ThermalLocal.euclideanCurve_continuous.measurable.comp
      ((OAI.HardSphere.Bridge.leg_continuous p.t.val (fun c => x c)
        (fun c => u c)).measurable.comp OAI.HardSphere.Bridge.pinned_continuous.measurable)
  have hG : Measurable G := by
    have hLeg := (OAI.HardSphere.Bridge.leg_continuous p.t.val (fun c => z c)
      (fun c => u c)).comp OAI.HardSphere.Bridge.pinned_continuous
    apply Continuous.measurable
    dsimp [G]
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : OAI.HardSphere.Bridge.Noise × Time =>
      SFLean.Full.ThermalLocal.euclideanPoint
        (OAI.HardSphere.Bridge.leg p.t.val (fun c => z c) (fun c => u c)
          (OAI.HardSphere.Bridge.pinned q.1) (OAI.HardSphere.Wiener.reverseTime q.2)))
    unfold SFLean.Full.ThermalLocal.euclideanPoint
    exact (by fun_prop : Continuous (@WithLp.toLp 2 (Fin 3 → ℝ))).comp
      ((hLeg.comp continuous_fst).eval
        (OAI.HardSphere.Wiener.reverseTime.continuous.comp continuous_snd))
  have hP : Measurable (SFLean.Full.ThermalLocal.projectCurve (side p)) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : C(Time,Fin 3 → ℝ) × Time =>
      SFLean.Full.ThermalLocal.projectPoint (side p) (q.1 q.2))
    unfold SFLean.Full.ThermalLocal.projectPoint
    fun_prop
  have hT : Measurable (OAI.HardSphere.Bridge.trialPath p.t.val
      (fun c => x c) (fun c => z c) (fun c => u c)) :=
    ((OAI.HardSphere.Bridge.trialPath_continuous p.t.val (fun c => x c) (fun c => z c)).comp
      (show Continuous (fun β : OAI.HardSphere.Bridge.Noise × OAI.HardSphere.Bridge.Noise =>
        ((fun c => u c),β)) by fun_prop)).measurable
  rw [trialLaw_eq_combined,halfBridge_law_pinned,halfBridge_law_reversed]
  change ((OAI.HardSphere.Bridge.law.map F).prod
    (OAI.HardSphere.Bridge.law.map G)).map _ = _
  rw [Measure.map_prod_map _ _ hF hG,
    Measure.map_map (combinedTrial_continuous p).measurable (hF.prodMap hG),
    OAI.HardSphere.Bridge.trialKernel_apply, Measure.map_map hP hT]
  congr 1
  funext β
  ext q c
  have hminus : minusTime q = OAI.HardSphere.Bridge.leftTime q := by
    apply Subtype.ext
    exact min_comm _ _
  have hplus : plusTime q = OAI.HardSphere.Bridge.rightTime q := by
    apply Subtype.ext
    exact max_comm _ _
  change ((OAI.HardSphere.Bridge.leg p.t.val (fun c => x c) (fun c => u c)
      (OAI.HardSphere.Bridge.pinned β.1) (minusTime q) c +
    OAI.HardSphere.Bridge.leg p.t.val (fun c => z c) (fun c => u c)
      (OAI.HardSphere.Bridge.pinned β.2) (OAI.HardSphere.Wiener.reverseTime (plusTime q)) c -
    OAI.HardSphere.Bridge.leg p.t.val (fun c => x c) (fun c => u c)
      (OAI.HardSphere.Bridge.pinned β.1) oneTime c : ℝ) : AddCircle (side p).val) = _
  rw [hminus,hplus,SFLean.Full.ThermalLocal.oneTime_eq_one,
    OAI.HardSphere.Bridge.pinned_leg_one]
  rfl

theorem nearestLift_coordinates (p : SlabParams) (v : R3) (x : Torus (side p)) :
    (fun c => nearestLift p v x c) =
      OAI.HardSphere.Bridge.nearestLift (side p) (fun c => v c) x := by
  ext c
  simp only [nearestLift,OAI.HardSphere.Bridge.nearestLift,AddCircle.equivIco,
    PiLp.add_apply,add_comm]
  rw [neg_div]

end SFLean.Full.W.F2LTO011
