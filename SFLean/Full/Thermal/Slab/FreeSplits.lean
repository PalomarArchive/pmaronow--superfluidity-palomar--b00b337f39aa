module

public import SFLean.Full.Thermal.Slab.FreePaths
public import OAI.Analysis.HardSphere.PathBounds.CertificateUnion

@[expose] public section

/-! The mesh maximum, centered cubic mean, and endpoint-window leaves. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Thermal.Slab

def cutoffBad (s : Spatial) (q : Parameters) (j : Fin 3) (z : SinglePath) : Prop :=
  ![¬(∀ i, meshOscillation q i z ≤ density q^(1/12:ℝ)),
    ¬((meshCount q:ℝ)⁻¹*∑ i, (1+meshOscillation q i z)^3 ≤ s.Creg),
    ¬(diameterOn 0 ((density q)⁻¹/delta q) z ≤ closeScale s q/8 ∧
      diameterOn (1-(density q)⁻¹/delta q) 1 z ≤ closeScale s q/8)] j
def CutoffTestTailStatement (s : Spatial) (j : Fin 3) : Prop :=
  ∀ t a : ℝ, 0 < t → 0 < a → ∃ C D0 : ℝ, 0 < C ∧ 2 < D0 ∧
    ∀ q : Parameters, q.t = t → alphaWindow s q → D0 ≤ density q →
    scaleRanges s q → ∀ y,
      motion (delta q) y {z | cutoffBad s q j z} ≤ ENNReal.ofReal (C*density q^(-a))
def MeshMeanBoundStatement (s : Spatial) : Prop :=
  ∀ q, scaleRanges s q → ∀ y (j : Fin (meshCount q)),
    Integrable (fun z => (1+meshOscillation q j z)^3) (motion (delta q) y) ∧
    (∫ z, (1+meshOscillation q j z)^3 ∂motion (delta q) y) ≤ s.Creg/256
def MeshCenteredUniformStatement (s : Spatial) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ k : ℕ, 0 < k → ∃ C D0 : ℝ, 0 < C ∧ 2 < D0 ∧
    ∀ q : Parameters, q.t = t → alphaWindow s q → D0 ≤ density q → scaleRanges s q →
    ∀ y, Integrable (fun z => |(meshCount q:ℝ)⁻¹*∑ j,
      ((1+meshOscillation q j z)^3-
        ∫ w, (1+meshOscillation q j w)^3 ∂motion (delta q) y)|^(2*k))
        (motion (delta q) y) ∧
      (∫ z, |(meshCount q:ℝ)⁻¹*∑ j,
        ((1+meshOscillation q j z)^3-
          ∫ w, (1+meshOscillation q j w)^3 ∂motion (delta q) y)|^(2*k)
        ∂motion (delta q) y) ≤ C*(halfMesh q:ℝ)^(-(k:ℝ))
def MaximumTailFromGaussianStatement (s : Spatial) : Prop :=
  spatialRanges s → GaussianMaximumStatement → CutoffTestTailStatement s 0
def MeanTailFromMomentsStatement (s : Spatial) : Prop :=
  spatialRanges s → regularityBudget s → MeshMeanBoundStatement s →
  MeshCenteredUniformStatement s → CutoffTestTailStatement s 1
def WindowTailFromGaussianStatement (s : Spatial) : Prop :=
  spatialRanges s → GaussianMaximumStatement → CutoffTestTailStatement s 2
def BridgeDriftTransferStatement (s : Spatial) : Prop :=
  spatialRanges s → regularityBudget s → GaussianMaximumStatement →
  FreeMotionCutoffStatement s → BridgeCutoffStatement s
def TwoLegDriftTransferStatement (s : Spatial) : Prop :=
  spatialRanges s → regularityBudget s → GaussianMaximumStatement →
  FreeMotionCutoffStatement s → TwoLegCutoffStatement s

theorem freeMotion_from_tests (s : Spatial) (h : ∀ j : Fin 3, CutoffTestTailStatement s j) :
    FreeMotionCutoffStatement s := by
  intro t a ht ha
  obtain ⟨C0, D0, hC0, hD0, h0⟩ := h 0 t a ht ha
  obtain ⟨C1, D1, hC1, hD1, h1⟩ := h 1 t a ht ha
  obtain ⟨C2, D2, hC2, hD2, h2⟩ := h 2 t a ht ha
  refine ⟨C0+C1+C2, D0+D1+D2, by positivity, by linarith, ?_⟩
  intro q hqt hqa hD hs y
  have hpow : 0 ≤ density q^(-a) := Real.rpow_nonneg (by linarith : 0 ≤ density q) _
  have h0q := h0 q hqt hqa (by linarith) hs y
  have h1q := h1 q hqt hqa (by linarith) hs y
  have h2q := h2 q hqt hqa (by linarith) hs y
  have hcover : {z | ¬regular s q z} ⊆
      ({z | cutoffBad s q 0 z} ∪ {z | cutoffBad s q 1 z}) ∪ {z | cutoffBad s q 2 z} := by
    intro z hz
    by_contra hn
    simp [cutoffBad] at hn
    exact hz ⟨by simpa only [one_div] using hn.1.1, hn.1.2, hn.2⟩
  calc
    _ ≤ motion (delta q) y (({z | cutoffBad s q 0 z} ∪ {z | cutoffBad s q 1 z}) ∪
        {z | cutoffBad s q 2 z}) := measure_mono hcover
    _ ≤ (motion (delta q) y {z | cutoffBad s q 0 z}+
        motion (delta q) y {z | cutoffBad s q 1 z})+
        motion (delta q) y {z | cutoffBad s q 2 z} :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ (ENNReal.ofReal (C0*density q^(-a))+ENNReal.ofReal (C1*density q^(-a)))+
        ENNReal.ofReal (C2*density q^(-a)) := add_le_add (add_le_add h0q h1q) h2q
    _ = _ := by
      rw [← ENNReal.ofReal_add (mul_nonneg hC0.le hpow) (mul_nonneg hC1.le hpow),
        ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hC0.le hpow) (mul_nonneg hC1.le hpow))
          (mul_nonneg hC2.le hpow)]
      congr 1
      ring

end SFLean.Full.Thermal.Slab
