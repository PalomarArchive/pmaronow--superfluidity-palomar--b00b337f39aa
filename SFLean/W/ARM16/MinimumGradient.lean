module

public import SFLean.W.ARM16.SingleCutoff
public import SFLean.W.THW036.Support

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.ARM16

open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW036

def minFunction {j : ℕ} (L : OAI.HardSphere.Length) (r : ℝ) (Y : Config (j+1)) : ℝ :=
  minimumCutoff (.torus L) r (Fin.tail Y) (Y 0)

def occupied {j : ℕ} (L : OAI.HardSphere.Length) (r : ℝ) (w : Orbital)
    (X : Config j) : Finset (Fin j) := by
  classical
  exact Finset.univ.filter (fun i => ∃ y ∈ tsupport w.value, distance (.torus L) (X i) y ≤ 2*r)

def nearCount {j : ℕ} (L : OAI.HardSphere.Length) (r : ℝ) (w : Orbital)
    (X : Config j) (y : Point) : ℝ :=
  ∑ i ∈ occupied L r w X, if distance (.torus L) y (X i) < 2*r then 1 else 0

theorem nearCount_nonneg {j : ℕ} (L : OAI.HardSphere.Length) (r : ℝ) (w : Orbital)
    (X : Config j) (y : Point) : 0 ≤ nearCount L r w X y := by
  unfold nearCount
  apply Finset.sum_nonneg
  intro i _
  split_ifs <;> norm_num

theorem minFunction_ae_differentiable {j : ℕ} (L : OAI.HardSphere.Length)
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ X ∂configLaw (.torus L) j, ∀ᵐ y ∂pointLaw (.torus L),
      DifferentiableAt ℝ (minFunction L r) (Fin.cons y X) ∧
        ∀ i : Fin j, DifferentiableAt ℝ (singleCutoff L r i) (Fin.cons y X) := by
  obtain ⟨K, hK⟩ := minimum_lipschitz (j := j) L hr
  have hi (i : Fin j) : ∀ᵐ Y ∂configLaw (.torus L) (j+1),
      DifferentiableAt ℝ (singleCutoff L r i) Y := by
    obtain ⟨D, hD⟩ := singleCutoff_lipschitz L hr i
    exact ae_differentiable L hD
  apply ae_cons (j := j) L (P := fun Y =>
    DifferentiableAt ℝ (minFunction L r) Y ∧ ∀ i : Fin j, DifferentiableAt ℝ (singleCutoff L r i) Y)
  filter_upwards [ae_differentiable L hK, ae_all_iff.mpr hi] with Y hY hI
  exact ⟨hY, hI⟩

theorem weighted_minimum_gradient {j : ℕ} (L : OAI.HardSphere.Length)
    {r : ℝ} (hr : 0 < r) (w : Orbital) (hw : orbitalValid (.torus L) w)
    (Y : Config (j+1)) (hm : DifferentiableAt ℝ (minFunction L r) Y)
    (hi : ∀ i : Fin j, DifferentiableAt ℝ (singleCutoff L r i) Y) :
    w.value (Y 0)^2*(∑ p : Direction (j+1), realDirection (minFunction L r) p Y ^2) ≤
      w.bound*(4/r^2)*nearCount L r w (Fin.tail Y) (Y 0) := by
  classical
  have hc := nearCount_nonneg L r w (Fin.tail Y) (Y 0)
  have hb := hw.2.2.2.2.1
  by_cases hz : w.value (Y 0) = 0
  · simp only [hz, zero_pow (by decide : 2 ≠ 0), zero_mul]
    positivity
  have hgrad : (∑ p : Direction (j+1), realDirection (minFunction L r) p Y ^2) ≤
      (4/r^2)*nearCount L r w (Fin.tail Y) (Y 0) := by
    rcases minimum_attained L r Y with hone | ⟨i, he⟩
    · have hd : fderiv ℝ (minFunction L r) Y = 0 := by
        apply IsLocalMax.fderiv_eq_zero
        apply Eventually.of_forall
        intro Z
        change minFunction L r Z ≤ minFunction L r Y
        rw [show minFunction L r Y = 1 from hone]
        exact minimumCutoff_le_one _ _ _ _
      simp only [realDirection, hd, zero_apply, zero_pow (by decide : 2 ≠ 0),
        Finset.sum_const_zero]
      positivity
    · have hd : fderiv ℝ (minFunction L r) Y = fderiv ℝ (singleCutoff L r i) Y :=
        fderiv_eq_of_contact hm (hi i)
          (fun Z => minimumCutoff_le (.torus L) r (Fin.tail Z) (Z 0) i) he
      by_cases hn : distance (.torus L) (Y 0) (Y i.succ) < 2*r
      · have hmem : i ∈ occupied L r w (Fin.tail Y) := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, Y 0, subset_tsupport w.value hz, ?_⟩
          rw [distance_comm]
          exact hn.le
        have hcount : 1 ≤ nearCount L r w (Fin.tail Y) (Y 0) := by
          have h := Finset.single_le_sum
            (s := occupied L r w (Fin.tail Y))
            (f := fun i => if distance (.torus L) (Y 0) (Fin.tail Y i) < 2*r then (1 : ℝ) else 0)
            (fun i _ => by split_ifs <;> norm_num) hmem
          change 1 ≤ ∑ x ∈ occupied L r w (Fin.tail Y),
            if distance (.torus L) (Y 0) (Fin.tail Y x) < 2*r then (1 : ℝ) else 0
          simpa only [Fin.tail, hn, ite_true] using h
        calc
          _ = ∑ p : Direction (j+1), realDirection (singleCutoff L r i) p Y ^2 := by
            simp only [realDirection, hd]
          _ ≤ 4/r^2 := singleCutoff_gradient_bound L hr i Y
          _ ≤ _ := by simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hcount (by positivity : 0 ≤ 4/r^2)
      · have hfar := singleCutoff_gradient_far L hr i Y (le_of_not_gt hn)
        simp only [realDirection, hd, hfar, zero_apply,
          zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
        positivity
  calc
    _ ≤ w.bound*(∑ p : Direction (j+1), realDirection (minFunction L r) p Y ^2) :=
      mul_le_mul_of_nonneg_right (hw.2.2.2.2.2.1 (Y 0))
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    _ ≤ w.bound*((4/r^2)*nearCount L r w (Fin.tail Y) (Y 0)) :=
      mul_le_mul_of_nonneg_left hgrad hb
    _ = _ := by ring

end SFLean.Full.W.ARM16
