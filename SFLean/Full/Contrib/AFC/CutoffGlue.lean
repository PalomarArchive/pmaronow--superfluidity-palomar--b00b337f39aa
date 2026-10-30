module

public import SFLean.Full.Contrib.AFC.Drift
public import SFLean.W.AFC.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.AFC
open SFLean.Full.Thermal.Slab SFLean.Full.W.AFC

theorem radius_pos_of_window (s : Spatial) (hs : spatialRanges s) (q : Parameters)
    (ha : alphaWindow s q) (hD : 2 < density q) : 0 < radius q := by
  have hα : 0 < q.alpha := by have := hs.1; have := ha.1; linarith
  exact div_pos hα (by linarith)

theorem cutoffTests_of_margins (s : Spatial) (hs : spatialRanges s)
    (h : ∀ j : Fin 3, MarginTestTailStatement s j) :
    ∀ j : Fin 3, CutoffTestTailStatement s j := by
  intro j t a ht ha
  obtain ⟨C, D, hC, hD, hb⟩ := h j t a ht ha
  refine ⟨C, D, hC, hD, ?_⟩
  intro q hqt hqa hDq hq y
  have hDen : 0 ≤ density q := by linarith
  have hpow : 0 ≤ density q^(1/12 : ℝ) := Real.rpow_nonneg hDen _
  have hclose : 0 ≤ closeScale s q :=
    mul_nonneg hs.2.2.2.2.1.le (Real.rpow_nonneg hDen _)
  apply (measure_mono (show {z | cutoffBad s q j z} ⊆ {z | marginBad s q j z} from ?_)).trans
    (hb q hqt hqa hDq hq y)
  intro z hz
  fin_cases j
  · change ¬(∀ i, meshOscillation q i z ≤ density q^(1/12 : ℝ)) at hz
    change ¬(∀ i, meshOscillation q i z ≤ density q^(1/12 : ℝ)/2)
    exact fun h => hz fun i => (h i).trans (by linarith)
  · change ¬((meshCount q : ℝ)⁻¹*∑ i, meshCubic q i z ≤ s.Creg) at hz
    change ¬((meshCount q : ℝ)⁻¹*∑ i, meshCubic q i z ≤ s.Creg/16)
    exact fun h => hz (h.trans (by linarith [hs.2.2.2.2.2.2]))
  · change ¬(diameterOn 0 ((density q)⁻¹/delta q) z ≤ closeScale s q/8 ∧
      diameterOn (1-(density q)⁻¹/delta q) 1 z ≤ closeScale s q/8) at hz
    change ¬(diameterOn 0 ((density q)⁻¹/delta q) z ≤ closeScale s q/16 ∧
      diameterOn (1-(density q)⁻¹/delta q) 1 z ≤ closeScale s q/16)
    exact fun h => hz ⟨h.1.trans (by linarith), h.2.trans (by linarith)⟩

def motionFailure (s : Spatial) (q : Parameters) (w : SinglePath) : Prop :=
  ¬marginRegular s q w ∨ density q^(1/12 : ℝ) < pathDiameter w

theorem failure_cover (s : Spatial) (q : Parameters) :
    {w | motionFailure s q w} ⊆
      (({w | marginBad s q 0 w} ∪ {w | marginBad s q 1 w}) ∪
        {w | marginBad s q 2 w}) ∪ {w | density q^(1/12 : ℝ) < pathDiameter w} := by
  intro w hw
  by_contra hn
  have hg : marginRegular s q w := by
    simp only [mem_union, mem_ofPred_eq, not_or] at hn
    have h0 := hn.1.1.1
    have h1 := hn.1.1.2
    have h2 := hn.1.2
    change ¬¬(∀ i, meshOscillation q i w ≤ density q^(1/12 : ℝ)/2) at h0
    change ¬¬((meshCount q : ℝ)⁻¹ * ∑ i, meshCubic q i w ≤ s.Creg/16) at h1
    change ¬¬(diameterOn 0 ((density q)⁻¹/delta q) w ≤ closeScale s q/16 ∧
      diameterOn (1-(density q)⁻¹/delta q) 1 w ≤ closeScale s q/16) at h2
    simp only [not_not] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  rcases hw with h | h
  · exact h hg
  · exact hn (Or.inr h)

theorem motionFailure_tail (s : Spatial) (h : ∀ j : Fin 3, MarginTestTailStatement s j)
    (hd : DiameterPaymentStatement) (hg : GaussianMaximumStatement) :
    ∀ t a : ℝ, 0 < t → 0 < a → ∃ C D0 : ℝ, 0 < C ∧ 2 < D0 ∧
      ∀ q : Parameters, q.t = t → alphaWindow s q → D0 ≤ density q →
      scaleRanges s q → motion (delta q) 0 {w | motionFailure s q w} ≤
        ENNReal.ofReal (C*density q^(-a)) := by
  intro t a ht ha
  obtain ⟨C0, D0, hC0, hD0, h0⟩ := h 0 t a ht ha
  obtain ⟨C1, D1, hC1, hD1, h1⟩ := h 1 t a ht ha
  obtain ⟨C2, D2, hC2, hD2, h2⟩ := h 2 t a ht ha
  obtain ⟨C3, D3, hC3, hD3, h3⟩ := hd hg t a ht ha
  refine ⟨C0+C1+C2+C3, D0+D1+D2+D3, by positivity, by linarith, ?_⟩
  intro q hqt hqa hD hq
  have hp : 0 ≤ density q^(-a) := Real.rpow_nonneg (by linarith) _
  have h0q := h0 q hqt hqa (by linarith) hq 0
  have h1q := h1 q hqt hqa (by linarith) hq 0
  have h2q := h2 q hqt hqa (by linarith) hq 0
  have h3q := h3 q hqt (by linarith)
  calc
    _ ≤ motion (delta q) 0 ((({w | marginBad s q 0 w} ∪ {w | marginBad s q 1 w}) ∪
        {w | marginBad s q 2 w}) ∪ {w | density q^(1/12 : ℝ) < pathDiameter w}) :=
      measure_mono (failure_cover s q)
    _ ≤ ((motion (delta q) 0 {w | marginBad s q 0 w}+
        motion (delta q) 0 {w | marginBad s q 1 w})+
        motion (delta q) 0 {w | marginBad s q 2 w})+
        motion (delta q) 0 {w | density q^(1/12 : ℝ) < pathDiameter w} :=
      (measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
    _ ≤ ((ENNReal.ofReal (C0*density q^(-a))+ENNReal.ofReal (C1*density q^(-a)))+
        ENNReal.ofReal (C2*density q^(-a)))+ENNReal.ofReal (C3*density q^(-a)) :=
      add_le_add (add_le_add (add_le_add h0q h1q) h2q) h3q
    _ = _ := by
      rw [← ENNReal.ofReal_add (mul_nonneg hC0.le hp) (mul_nonneg hC1.le hp),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg hC2.le hp),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg hC3.le hp)]
      congr 1
      ring

end SFLean.Full.Contrib.AFC
