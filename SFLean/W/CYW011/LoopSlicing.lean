module

public import SFLean.W.CYW011.KernelReductions
public import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.CYW011

open SFLean.Full.Defs.Paths SFLean.Full.Cycles

attribute [local irreducible] euclideanBridge torusBridge permutationPathLaw loopBridge

def sliceTime (m : ℕ) (hm : 0 < m) (i : Fin m) (u : Time) : Time :=
  ⟨((i.val : ℝ) + u.val) / m,
    div_nonneg (add_nonneg (Nat.cast_nonneg _) u.property.1) (Nat.cast_nonneg _),
    (div_le_one (by exact_mod_cast hm)).mpr (by
      have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
      linarith [u.property.2])⟩

def sliceLoop (m : ℕ) (hm : 0 < m) (L : Length) (γ : Loop L) : ConfigurationPath m L :=
  ⟨fun u i => γ (sliceTime m hm i u), by unfold sliceTime; fun_prop⟩

theorem continuous_sliceLoop (m : ℕ) (hm : 0 < m) (L : Length) :
    Continuous (sliceLoop m hm L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Loop L × Time => fun i => p.1 (sliceTime m hm i p.2))
  unfold sliceTime
  fun_prop

theorem sliceLoop_cyclic (m : ℕ) (hm : 0 < m) (L : Length) (γ : Loop L)
    (hγ : γ oneTime = γ zeroTime) : cyclicEndpoints m L (sliceLoop m hm L γ) := by
  rcases m with _ | n
  · omega
  intro i
  obtain rfl | hi := Fin.eq_or_lt_of_le i.le_last
  · change γ (sliceTime (n + 1) hm (Fin.last n) oneTime) =
      γ (sliceTime (n + 1) hm (finRotate (n + 1) (Fin.last n)) zeroTime)
    rw [finRotate_last]
    have h1 : sliceTime (n + 1) hm (Fin.last n) oneTime = oneTime := by
      apply Subtype.ext
      change ((n : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) = 1
      push_cast
      exact div_self (by positivity)
    have h0 : sliceTime (n + 1) hm 0 zeroTime = zeroTime := by
      apply Subtype.ext
      simp [sliceTime, zeroTime]
    rw [h1, h0]
    exact hγ
  · have hrot : (finRotate (n + 1) i).val = i.val + 1 :=
      coe_finRotate_of_ne_last (ne_of_lt hi)
    have ht : sliceTime (n + 1) hm i oneTime =
        sliceTime (n + 1) hm (finRotate (n + 1) i) zeroTime := by
      apply Subtype.ext
      change ((i.val : ℝ) + 1) / (n + 1 : ℕ) =
        (((finRotate (n + 1) i).val : ℝ) + 0) / (n + 1 : ℕ)
      rw [hrot]
      push_cast
      ring
    exact congrArg γ ht

theorem segmentTime_reconstruction (m : ℕ) (hm : 0 < m) (u : Time) :
    (segmentIndex m u : ℝ) + (segmentTime m u).val = (m : ℝ) * u.val := by
  have hnonneg : 0 ≤ (m : ℝ) * u.val := mul_nonneg (Nat.cast_nonneg _) u.property.1
  have hidx : segmentIndex m u ≤ ⌊(m : ℝ) * u.val⌋₊ := min_le_right _ _
  have hidxR : (segmentIndex m u : ℝ) ≤ (⌊(m : ℝ) * u.val⌋₊ : ℝ) := by
    exact_mod_cast hidx
  have hfloor : (segmentIndex m u : ℝ) ≤ (m : ℝ) * u.val :=
    hidxR.trans (Nat.floor_le hnonneg)
  have hupper : (m : ℝ) * u.val - (segmentIndex m u : ℝ) ≤ 1 := by
    by_cases hi : m - 1 ≤ ⌊(m : ℝ) * u.val⌋₊
    · rw [segmentIndex, min_eq_left hi, Nat.cast_sub (by omega : 1 ≤ m)]
      have hu : (m : ℝ) * u.val ≤ m :=
        (mul_le_mul_of_nonneg_left u.property.2 (Nat.cast_nonneg m)).trans_eq (mul_one _)
      norm_num only [Nat.cast_one]
      linarith
    · rw [segmentIndex, min_eq_right (le_of_not_ge hi)]
      have hf := Nat.lt_floor_add_one ((m : ℝ) * u.val)
      linarith
  change (segmentIndex m u : ℝ) +
    max 0 (min 1 ((m : ℝ) * u.val - segmentIndex m u)) = _
  rw [min_eq_right hupper, max_eq_right (sub_nonneg.mpr hfloor)]
  ring

theorem joinLoop_sliceLoop (hc : JoinContinuityStatement) (m : ℕ) (hm : 0 < m)
    (L : Length) (γ : Loop L) (hγ : γ oneTime = γ zeroTime) :
    joinLoop m L (sliceLoop m hm L γ) = γ := by
  apply ContinuousMap.ext
  intro u
  rw [joinLoop_apply hc m L _ (sliceLoop_cyclic m hm L γ hγ) u]
  unfold joinEval
  rw [dite_eq_left hm]
  change γ (sliceTime m hm _ (segmentTime m u)) = γ u
  apply congrArg γ
  apply Subtype.ext
  change ((segmentIndex m u : ℝ) + (segmentTime m u).val) / m = u.val
  rw [segmentTime_reconstruction m hm u]
  exact mul_div_cancel_left₀ u.val (by exact_mod_cast hm.ne')

theorem segment_sliceTime (m : ℕ) (hm : 0 < m) (i : Fin m) (u : Time)
    (hu : u.val < 1) :
    segmentIndex m (sliceTime m hm i u) = i.val ∧
      segmentTime m (sliceTime m hm i u) = u := by
  have hmul : (m : ℝ) * (sliceTime m hm i u).val = (i.val : ℝ) + u.val := by
    change (m : ℝ) * (((i.val : ℝ) + u.val) / m) = _
    field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast hm.ne']
  have hfloor : ⌊(m : ℝ) * (sliceTime m hm i u).val⌋₊ = i.val := by
    rw [hmul]
    apply (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) u.property.1)).mpr
    constructor <;> linarith [u.property.1]
  have hidx : segmentIndex m (sliceTime m hm i u) = i.val := by
    rw [segmentIndex, hfloor, min_eq_right (by omega : i.val ≤ m - 1)]
  refine ⟨hidx, Subtype.ext ?_⟩
  change max 0 (min 1 ((m : ℝ) * (sliceTime m hm i u).val -
    segmentIndex m (sliceTime m hm i u))) = u.val
  rw [hidx, hmul, add_sub_cancel_left, min_eq_right hu.le, max_eq_right u.property.1]

theorem sliceLoop_joinLoop (hc : JoinContinuityStatement) (m : ℕ) (hm : 0 < m)
    (L : Length) (x : ConfigurationPath m L) (hx : cyclicEndpoints m L x) :
    sliceLoop m hm L (joinLoop m L x) = x := by
  have hd : Dense (Iio (1 : Time)) := by
    rw [dense_iff_closure_eq, closure_Iio' (show (Iio (1 : Time)).Nonempty from
      ⟨0, by change (0 : ℝ) < 1; norm_num⟩)]
    ext u
    simp only [mem_Iic, mem_univ, iff_true]
    exact u.property.2
  have he (i : Fin m) : Set.EqOn
      (fun u => joinLoop m L x (sliceTime m hm i u)) (fun u => x u i) (Iio (1 : Time)) := by
    intro u hu
    have hu' : u.val < 1 := hu
    obtain ⟨hi, ht⟩ := segment_sliceTime m hm i u hu'
    change joinLoop m L x (sliceTime m hm i u) = x u i
    rw [joinLoop_apply hc m L x hx]
    unfold joinEval
    rw [dite_eq_left hm]
    rw [ht]
    exact congrArg (x u) (Fin.ext hi)
  apply ContinuousMap.ext
  intro u
  funext i
  have hl : Continuous (fun v => joinLoop m L x (sliceTime m hm i v)) := by
    unfold sliceTime
    fun_prop
  have hr : Continuous (fun v => x v i) := by fun_prop
  exact (he i).closure hl hr (hd u)

theorem loopBridge_closed (hK : EuclideanKernelMeasurableStatement) (L : Length)
    (β : Duration) : ∀ᵐ γ ∂loopBridge L β, γ oneTime = γ zeroTime := by
  have hp := (continuous_particlePath 1 L 0).measurable
  have hT : Measurable (fun X : Start 1 => torusBridge 1 L β X X) :=
    (measurable_torusBridge hK 1 L β).comp
      (f := fun X : Start 1 => (X, X)) (measurable_id.prodMk measurable_id)
  have hM : Measurable (fun X : Start 1 =>
      (torusBridge 1 L β X X).map (fun x => particlePath 1 L x 0)) :=
    (Measure.measurable_map _ hp).comp hT
  have hclosed : MeasurableSet {γ : Loop L | γ oneTime = γ zeroTime} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval oneTime)
      (ContinuousMap.measurable_eval zeroTime)
  unfold loopBridge
  change ((startLaw 1 L).bind (fun X =>
    (torusBridge 1 L β X X).map (fun x => particlePath 1 L x 0)))
      {γ | γ oneTime = γ zeroTime}ᶜ = 0
  rw [Measure.bind_apply hclosed.compl hM.aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply ae_of_all
  intro X
  apply ae_iff.mp
  apply (ae_map_iff hp.aemeasurable hclosed).2
  filter_upwards [torusBridge_endpoints 1 L β X X] with x hx
  change x oneTime 0 = x zeroTime 0
  rw [hx.1, hx.2]

theorem rejoin_loopBridge_slices (hK : EuclideanKernelMeasurableStatement)
    (hc : JoinContinuityStatement) (m : ℕ) (hm : 0 < m) (L : Length) (β : Duration) :
    ((loopBridge L β).map (sliceLoop m hm L)).map (joinLoop m L) = loopBridge L β := by
  rw [Measure.map_map (join_measurable hc m L) (continuous_sliceLoop m hm L).measurable]
  have he : joinLoop m L ∘ sliceLoop m hm L =ᵐ[loopBridge L β] id := by
    filter_upwards [loopBridge_closed hK L β] with γ hγ
    exact joinLoop_sliceLoop hc m hm L γ hγ
  rw [Measure.map_congr he, Measure.map_id]

theorem cyclicBridgeConcatenation_iff_sliceLaw (hK : EuclideanKernelMeasurableStatement)
    (hc : JoinContinuityStatement) (m : ℕ) (hm : 0 < m) (L : Length) (β : Duration) :
    (permutationPathLaw m L β (finRotate m)).map (joinLoop m L) =
        loopBridge L (multipleDuration m hm β) ↔
      permutationPathLaw m L β (finRotate m) =
        (loopBridge L (multipleDuration m hm β)).map (sliceLoop m hm L) := by
  have hinverse :
      ((permutationPathLaw m L β (finRotate m)).map (joinLoop m L)).map (sliceLoop m hm L) =
        permutationPathLaw m L β (finRotate m) := by
    rw [Measure.map_map (continuous_sliceLoop m hm L).measurable (join_measurable hc m L)]
    have he : sliceLoop m hm L ∘ joinLoop m L =ᵐ[permutationPathLaw m L β (finRotate m)] id := by
      filter_upwards [permutationPathLaw_endpoints hK m L β (finRotate m)] with x hx
      exact sliceLoop_joinLoop hc m hm L x hx
    rw [Measure.map_congr he, Measure.map_id]
  constructor
  · intro h
    rw [← hinverse, h]
  · intro h
    rw [h, rejoin_loopBridge_slices hK hc]

end SFLean.Full.W.CYW011
