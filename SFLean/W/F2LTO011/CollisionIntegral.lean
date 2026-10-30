module

public import OAI.Analysis.HardSphere.Bridges.SupplyIntegral

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO011

open OAI.HardSphere OAI.HardSphere.Bridge
open OAI.HardSphere.Wiener (Time)
open OAI.HardSphere.GaussianPacking (Point)

theorem obstacle_only_measure_le {L : Length} {N : ℕ}
    (n : ℕ) (t r R C S : ℝ) (w : Time) (y z v u : Point)
    (ω : Fin N → ConfigurationPath 1 L) (i : Fin N) (J : Finset (Fin N))
    (hfar : ∀ j, j ∉ J → ∀ f, TrialCutoff L n r R C w S v f →
      ¬ TrialCollision r (ω j) f) :
    trialKernel t y z u {f | TrialCutoff L n r R C w S v f ∧
      ∃ j, j ≠ i ∧ TrialCollision r (ω j) f} ≤
      ∑ j ∈ J, if j = i then 0 else trialKernel t y z u
        {f | TrialCutoff L n r R C w S v f ∧ TrialCollision r (ω j) f} := by
  let E := fun j => if j = i then (∅ : Set C(Time,Point)) else
    {f | TrialCutoff L n r R C w S v f ∧ TrialCollision r (ω j) f}
  have hsub : {f | TrialCutoff L n r R C w S v f ∧
      ∃ j, j ≠ i ∧ TrialCollision r (ω j) f} ⊆ ⋃ j ∈ J, E j := by
    rintro f ⟨hf,j,hji,hj⟩
    have hJ : j ∈ J := by
      by_contra hnot
      exact hfar j hnot f hf hj
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hJ,by simp [E,hji,hf,hj]⟩⟩
  apply (measure_mono hsub).trans
  convert measure_biUnion_finset_le J E (μ := trialKernel t y z u) using 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hji : j = i <;> simp [E,hji]

theorem obstacle_only_integral_sum {L : Length} {N m : ℕ}
    (n : ℕ) (t r R C S : ℝ) (w : Time) (y z : Fin m → Point) (v : Point)
    (ω : Fin N → ConfigurationPath 1 L) (label : Fin m → Fin N)
    (J : Finset (Fin N)) {B : Set Point} (hB : MeasurableSet B)
    (hfar : ∀ j, j ∉ J → ∀ f, TrialCutoff L n r R C w S v f →
      ¬ TrialCollision r (ω j) f) (ζ : ℝ≥0∞)
    (hhit : ∀ j ∈ J, (∑ i ∈ Finset.univ.filter (fun i => j ≠ label i),
      ((volume.restrict B).prod (law.prod law))
        (trialCutoffHit n t r R C S (y i) (z i) v B w (ω j))) ≤ ζ) :
    (∑ i, ∫⁻ u in B, trialKernel t (y i) (z i) u
      {f | TrialCutoff L n r R C w S v f ∧
        ∃ j, j ≠ label i ∧ TrialCollision r (ω j) f} ∂(volume : Measure Point)) ≤ (J.card : ℝ≥0∞)*ζ := by
  let H := fun i j => ((volume.restrict B).prod (law.prod law))
    (trialCutoffHit n t r R C S (y i) (z i) v B w (ω j))
  have hi (i : Fin m) : (∫⁻ u in B, trialKernel t (y i) (z i) u
      {f | TrialCutoff L n r R C w S v f ∧
        ∃ j, j ≠ label i ∧ TrialCollision r (ω j) f} ∂(volume : Measure Point)) ≤
        ∑ j ∈ J, if j = label i then 0 else H i j := by
    apply (lintegral_mono fun u =>
      obstacle_only_measure_le n t r R C S w (y i) (z i) v u ω (label i) J hfar).trans
    rw [lintegral_finsetSum' J]
    · apply Finset.sum_le_sum
      intro j _
      by_cases hji : j = label i
      · simp [hji]
      · simp only [hji,ite_false]
        exact le_of_eq (trialCutoffHit_integral n t r R C S (y i) (z i) v hB w (ω j))
    · intro j _
      by_cases hji : j = label i
      · simp only [hji,ite_true]
        exact measurable_const.aemeasurable
      · simp only [hji,ite_false]
        exact ((trialKernel t (y i) (z i)).measurable_coe
          ((trialCutoff_measurable L n r R C w S v).inter
            (trialCollision_closed r (ω j)).measurableSet)).aemeasurable
  apply (Finset.sum_le_sum (fun i _ => hi i)).trans
  rw [Finset.sum_comm]
  calc
    _ = ∑ j ∈ J, ∑ i ∈ Finset.univ.filter (fun i => j ≠ label i), H i j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hji : j = label i <;> simp [hji]
    _ ≤ ∑ _j ∈ J, ζ := Finset.sum_le_sum (fun j hj => hhit j hj)
    _ = _ := by simp [nsmul_eq_mul]

theorem physical_obstacle_sum {L : Length} {N m n : ℕ} (hn : 0 < n)
    (y z : Fin m → Point) (v : Point) (ω : Fin N → ConfigurationPath 1 L)
    (label : Fin m → Fin N) (J : Finset (Fin N))
    {t r ε h R C S : ℝ} (w : Time)
    (hL : 50 < L.val) (ht : 0 < t) (hr : 0 < r) (hr1 : r ≤ 1) (hε : 0 < ε)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hh : 0 < h) (hw : (w : ℝ) = h/t)
    (hsepY : ∀ i j, i ≠ j → ε^2 ≤ OAI.HardSphere.GaussianPacking.square (y i-y j))
    (hsepZ : ∀ i j, i ≠ j → ε^2 ≤ OAI.HardSphere.GaussianPacking.square (z i-z j))
    (hreg : ∀ j ∈ J, OAI.HardSphere.PathCutoff.Regular (n+n) r R C
      (OAI.HardSphere.Wiener.prefixTime midpointTime w) S (ω j))
    (hsmall : r*R ≤ 1) (hτr : t/(n : ℝ) ≤ r^2) (hnscale : (n : ℝ)*r^2 ≤ 2*t)
    (hwindow : 2*(t/(n : ℝ)) ≤ h) (hlarge : 8*t ≤ (n : ℝ)*h) (hdrift : 2*13/(n : ℝ) ≤ r)
    {B : Set Point} (hB : MeasurableSet B) (hBvol : volume B ≤ 1)
    (hBv : ∀ u ∈ B, ‖u-v‖ ≤ 3)
    (hBY : ∀ i u, u ∈ B → ‖u-y i‖ ≤ 13) (hBZ : ∀ i u, u ∈ B → ‖u-z i‖ ≤ 13)
    (hy : ∀ j ∈ J, ∀ i, j ≠ label i →
      r+2*S < torusDistance L (projectPoint L (y i)) (ω j 0 0))
    (hz : ∀ j ∈ J, ∀ i, j ≠ label i →
      r+2*S < torusDistance L (projectPoint L (z i)) (ω j 1 0))
    (hfar : ∀ j, j ∉ J → ∀ q, 12 < torusDistance L (ω j q 0) (projectPoint L v)) :
    (∑ i, ∫⁻ u in B, trialKernel t (y i) (z i) u
      {f | TrialCutoff L n r R C w S v f ∧
        ∃ j, j ≠ label i ∧ TrialCollision r (ω j) f} ∂(volume : Measure Point)) ≤
      (J.card : ℝ≥0∞)*(2*ENNReal.ofReal
        (hitConstant*(8*C*t*r*(ε⁻¹^3+(m : ℝ))+8*r*(1+R)^3/Real.sqrt (h/2)))) := by
  apply obstacle_only_integral_sum n t r R C S w y z v ω label J hB
    (fun j hj f hf => trial_no_collision_far hf hr1 (ω j) (hfar j hj))
  intro j hj
  apply physical_trial_collision_subset hn (Finset.univ.filter (fun i => j ≠ label i))
    y z v (ω j) w hL ht hr hr1 hε hR hC hh hw hsepY hsepZ (hreg j hj)
    hsmall hτr hnscale hwindow hlarge hdrift hB hBvol hBv hBY hBZ
  · exact fun i hi => hy j hj i (Finset.mem_filter.mp hi).2
  · exact fun i hi => hz j hj i (Finset.mem_filter.mp hi).2

end SFLean.Full.W.F2LTO011
