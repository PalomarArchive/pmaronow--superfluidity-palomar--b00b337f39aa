module

public import SFLean.Full.Area.InterfaceNodes
public import OAI.Analysis.HardSphere.Bridges.BridgeSplit

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARW008

open SFLean.Full.Defs.Paths SFLean.Full.Area

abbrev ScalarPath := C(Time, ℝ)

def segmentClock (u v : Time) : C(Time, Time) :=
  ⟨segmentTime u v, by unfold segmentTime; fun_prop⟩

def scalarRemainder (u v : Time) : ScalarPath →L[ℝ] ScalarPath :=
  ContinuousMap.compCLM ℝ ℝ (segmentClock u v) -
    (ContinuousMap.evalCLM ℝ u).smulRight (1 - OAI.HardSphere.Wiener.linearPath) -
    (ContinuousMap.evalCLM ℝ v).smulRight OAI.HardSphere.Wiener.linearPath

@[simp] theorem scalarRemainder_apply (u v : Time) (b : ScalarPath) (s : Time) :
    scalarRemainder u v b s =
      b (segmentTime u v s) - (1-s.val)*b u - s.val*b v := by
  change b (segmentTime u v s) - b u * (1-s.val) - b v * s.val = _
  ring

def scalarResidual (u v : Time) : ScalarPath →L[ℝ] ScalarPath :=
  (Real.sqrt (v.val-u.val))⁻¹ • scalarRemainder u v

def scalarEndpoints (u v : Time) (b : ScalarPath) : Bool → ℝ :=
  fun k => b (if k then v else u)

theorem scalarEndpoints_continuous (u v : Time) : Continuous (scalarEndpoints u v) := by
  unfold scalarEndpoints
  fun_prop

theorem scalarRemainder_law (u v : Time) (h : u.val < v.val) :
    OAI.HardSphere.Wiener.bridgeLaw.map (scalarRemainder u v) =
      OAI.HardSphere.Wiener.bridgeLaw.map
        (fun b => Real.sqrt (v.val-u.val) • b) := by
  have hv : 0 < v.val := lt_of_le_of_lt u.property.1 h
  let q : Time := ⟨u.val/v.val, div_nonneg u.property.1 hv.le,
    (div_le_one hv).2 h.le⟩
  have hp : OAI.HardSphere.Wiener.bridgeLaw.map (OAI.HardSphere.Wiener.bridgePrefix v) =
      OAI.HardSphere.Wiener.bridgeLaw.map (fun b => Real.sqrt v.val • b) := by
    rw [OAI.HardSphere.Wiener.bridgeLaw,
      Measure.map_map (OAI.HardSphere.Wiener.bridgePrefix v).continuous.measurable
        OAI.HardSphere.Wiener.measurable_bridge]
    exact OAI.HardSphere.Wiener.bridgePrefix_law v
  have hr : OAI.HardSphere.Wiener.bridgeLaw.map (OAI.HardSphere.Wiener.bridgeRemainder q) =
      OAI.HardSphere.Wiener.bridgeLaw.map (fun b => Real.sqrt (1-q.val) • b) := by
    rw [OAI.HardSphere.Wiener.bridgeLaw,
      Measure.map_map (OAI.HardSphere.Wiener.bridgeRemainder q).continuous.measurable
        OAI.HardSphere.Wiener.measurable_bridge]
    exact OAI.HardSphere.Wiener.bridgeRemainder_law q
  have ht (s : Time) :
      OAI.HardSphere.Wiener.prefixTime v (OAI.HardSphere.Wiener.suffixTime q s) =
        segmentTime u v s := by
    apply Subtype.ext
    change v.val * (u.val/v.val+(1-u.val/v.val)*s.val) = _
    dsimp [segmentTime]
    field_simp
    ring
  have hq : OAI.HardSphere.Wiener.prefixTime v q = u := by
    apply Subtype.ext
    change v.val * (u.val / v.val) = u.val
    field_simp
  have he : scalarRemainder u v =
      (OAI.HardSphere.Wiener.bridgeRemainder q).comp
        (OAI.HardSphere.Wiener.bridgePrefix v) := by
    ext b s
    simp only [ContinuousLinearMap.comp_apply, scalarRemainder_apply,
      OAI.HardSphere.Wiener.bridgeRemainder_apply,
      OAI.HardSphere.Wiener.bridgePrefix_apply, ht, hq]
    change _ = b (segmentTime u v s) - (q.val+(1-q.val)*s.val)*b v -
      (1-s.val)*(b u-q.val*b v)
    ring
  have hs : Real.sqrt v.val * Real.sqrt (1-q.val) = Real.sqrt (v.val-u.val) := by
    rw [← Real.sqrt_mul hv.le]
    congr 1
    dsimp [q]
    field_simp
  rw [he, ContinuousLinearMap.coe_comp,
    ← Measure.map_map (OAI.HardSphere.Wiener.bridgeRemainder q).continuous.measurable
    (OAI.HardSphere.Wiener.bridgePrefix v).continuous.measurable, hp]
  calc
    _ = (OAI.HardSphere.Wiener.bridgeLaw.map (OAI.HardSphere.Wiener.bridgeRemainder q)).map
        (fun b => Real.sqrt v.val • b) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop),
        Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext b
      exact (OAI.HardSphere.Wiener.bridgeRemainder q).map_smul _ _
    _ = _ := by
      rw [hr, Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext b
      simp only [Function.comp_apply, smul_smul, hs]

theorem scalarResidual_law (u v : Time) (h : u.val < v.val) :
    OAI.HardSphere.Wiener.bridgeLaw.map (scalarResidual u v) =
      OAI.HardSphere.Wiener.bridgeLaw := by
  have hs : Real.sqrt (v.val-u.val) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr h))
  change OAI.HardSphere.Wiener.bridgeLaw.map
    ((fun b : ScalarPath => (Real.sqrt (v.val-u.val))⁻¹ • b) ∘ scalarRemainder u v) = _
  rw [← Measure.map_map (by fun_prop) (scalarRemainder u v).continuous.measurable,
    scalarRemainder_law u v h, Measure.map_map (by fun_prop) (by fun_prop)]
  have he : (fun b : ScalarPath => (Real.sqrt (v.val-u.val))⁻¹ •
      (Real.sqrt (v.val-u.val) • b)) = id := by
    funext b
    simp [smul_smul, hs]
  simp only [Function.comp_def, he, Measure.map_id]

theorem scalarRemainder_joint_gaussian (u v : Time) :
    ProbabilityTheory.IsGaussianProcess
      (Sum.elim (fun k ω => scalarEndpoints u v (OAI.HardSphere.Wiener.bridge ω) k)
        (fun s ω => scalarRemainder u v (OAI.HardSphere.Wiener.bridge ω) s))
      OAI.HardSphere.Wiener.law := by
  classical
  constructor
  intro I
  let loc : Bool ⊕ I → Time := Sum.elim (fun k => if k then v else u)
    (fun j => j.val.elim (fun k => if k then v else u) (segmentTime u v))
  let ev (i : Bool ⊕ I) : (Bool ⊕ I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let L : (Bool ⊕ I → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi
    (fun j => match j.val with
      | .inl k => ev (.inl k)
      | .inr s => ev (.inr j) - (1-s.val) • ev (.inl false) - s.val • ev (.inl true))
  convert (OAI.HardSphere.Wiener.finite_bridge_gaussian loc).map_fun L using 1
  funext ω j
  cases hj : j.val <;> simp [L, loc, ev, hj, scalarEndpoints]

theorem scalarRemainder_independent (u v : Time) (h : u.val ≤ v.val) :
    ProbabilityTheory.IndepFun
      (fun ω => scalarEndpoints u v (OAI.HardSphere.Wiener.bridge ω))
      (fun ω => scalarRemainder u v (OAI.HardSphere.Wiener.bridge ω))
      OAI.HardSphere.Wiener.law := by
  have hm (s : Time) := (OAI.HardSphere.Wiener.bridge_eval_law s).hasGaussianLaw.memLp_two
  have hc (k : Bool) (s : Time) :
      ProbabilityTheory.covariance
        (fun ω => scalarEndpoints u v (OAI.HardSphere.Wiener.bridge ω) k)
        (fun ω => scalarRemainder u v (OAI.HardSphere.Wiener.bridge ω) s)
        OAI.HardSphere.Wiener.law = 0 := by
    have hu : u.val ≤ (segmentTime u v s).val := by
      dsimp [segmentTime]
      nlinarith [s.property.1]
    have hv : (segmentTime u v s).val ≤ v.val := by
      dsimp [segmentTime]
      nlinarith [s.property.2]
    simp only [scalarRemainder_apply, scalarEndpoints]
    have h1 := ProbabilityTheory.covariance_fun_sub_right
      (hm (if k then v else u))
      ((hm (segmentTime u v s)).sub ((hm u).const_mul (1-s.val)))
      ((hm v).const_mul s.val)
    simp only [Pi.sub_apply] at h1
    rw [h1, ProbabilityTheory.covariance_sub_right
      (hm (if k then v else u)) (hm (segmentTime u v s)) ((hm u).const_mul (1-s.val))]
    simp only [ProbabilityTheory.covariance_const_mul_right,
      OAI.HardSphere.Wiener.bridge_covariance]
    cases k <;> simp only [Bool.false_eq_true, ↓reduceIte, min_self,
      min_eq_left hu, min_eq_right hv, min_eq_left h, min_eq_right h] <;>
      dsimp [segmentTime] <;> ring
  have hi := (scalarRemainder_joint_gaussian u v).indepFun_of_covariance_eq_zero
    (fun k => ((ContinuousMap.measurable_eval _).comp
      OAI.HardSphere.Wiener.measurable_bridge).aemeasurable)
    (fun s => ((ContinuousMap.measurable_eval s).comp
      ((scalarRemainder u v).continuous.measurable.comp
        OAI.HardSphere.Wiener.measurable_bridge)).aemeasurable) hc
  have hd := hi.comp measurable_id
    (Measurable.of_eval fun n => measurable_pi_apply (TopologicalSpace.denseSeq Time n))
  have hh := hd.comp measurable_id OAI.HardSphere.Wiener.denseEval_embedding.measurable_invFun
  convert hh using 1
  · rfl
  · funext ω
    exact (OAI.HardSphere.Wiener.denseEval_embedding.leftInverse_invFun _).symm

theorem scalar_joint_law (u v : Time) (h : u.val < v.val) :
    OAI.HardSphere.Wiener.bridgeLaw.map
      (fun b => (scalarEndpoints u v b, scalarResidual u v b)) =
      (OAI.HardSphere.Wiener.bridgeLaw.map (scalarEndpoints u v)).prod
        OAI.HardSphere.Wiener.bridgeLaw := by
  have hi := (scalarRemainder_independent u v h.le).comp measurable_id
    (show Measurable (fun b : ScalarPath => (Real.sqrt (v.val-u.val))⁻¹ • b) from by fun_prop)
  have hh := hi.map_prod_eq_prod_map_map
    ((scalarEndpoints_continuous u v).measurable.comp
      OAI.HardSphere.Wiener.measurable_bridge).aemeasurable
    (((scalarResidual u v).continuous.measurable).comp
      OAI.HardSphere.Wiener.measurable_bridge).aemeasurable
  have he : OAI.HardSphere.Wiener.bridgeLaw.map
      (fun b => (scalarEndpoints u v b, scalarResidual u v b)) =
      (OAI.HardSphere.Wiener.bridgeLaw.map (scalarEndpoints u v)).prod
        (OAI.HardSphere.Wiener.bridgeLaw.map (scalarResidual u v)) := by
    unfold OAI.HardSphere.Wiener.bridgeLaw
    rw [Measure.map_map ((scalarEndpoints_continuous u v).measurable.prodMk
        (scalarResidual u v).continuous.measurable) OAI.HardSphere.Wiener.measurable_bridge,
      Measure.map_map (scalarEndpoints_continuous u v).measurable
        OAI.HardSphere.Wiener.measurable_bridge,
      Measure.map_map (scalarResidual u v).continuous.measurable
        OAI.HardSphere.Wiener.measurable_bridge]
    exact hh
  rw [he, scalarResidual_law u v h]

end SFLean.Full.W.ARW008
