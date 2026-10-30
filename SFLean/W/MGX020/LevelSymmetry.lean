module

public import SFLean.W.MGX020.WienerCore
public import SFLean.W.ARW051.Symmetry

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX020

open SFLean.Full.Defs.Paths SFLean.Full.Area

def levelSign (m : ℕ) : Index → ℝ
  | .inl _ => 1
  | .inr ⟨l, _⟩ => if l = m then -1 else 1

def flipScalar (m : ℕ) (ω : Noise) : Noise := fun j => levelSign m j * ω j

def flipLevel (m : ℕ) (ξ : Noise3) : Noise3 := fun i => flipScalar m (ξ i)

theorem flipScalar_preserving (m : ℕ) :
    MeasurePreserving (flipScalar m) noiseLaw noiseLaw := by
  have hm (j : Index) : Measurable (fun r : ℝ => levelSign m j * r) := by fun_prop
  refine ⟨by unfold flipScalar; fun_prop, ?_⟩
  unfold noiseLaw flipScalar
  refine (Measure.infinitePi_map_pi
    (μ := fun _ : Index => ProbabilityTheory.gaussianReal 0 1) hm).trans ?_
  congr 1
  funext j
  rcases j with u | ⟨l, k⟩
  · simp [levelSign]
  · by_cases h : l = m <;> simp [levelSign, h, ProbabilityTheory.gaussianReal_map_neg]

theorem flipLevel_preserving (m : ℕ) :
    MeasurePreserving (flipLevel m) noise3Law noise3Law := by
  have : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  exact measurePreserving_pi _ _ (fun _ => flipScalar_preserving m)

theorem flipLevel_head (m : ℕ) (ξ : Noise3) :
    headCoordinates m (flipLevel m ξ) = headCoordinates m ξ := by
  funext ⟨i, j, hj⟩
  rcases j with u | ⟨l, k⟩
  · simp [headCoordinates, flipLevel, flipScalar, levelSign]
  · have h : l ≠ m := Nat.ne_of_lt hj
    simp [headCoordinates, flipLevel, flipScalar, levelSign, h]

theorem flipLevel_detail (m : ℕ) (ξ : Noise3) (k : Fin (2^m)) :
    coefficient (flipLevel m ξ) (.inr ⟨m, k⟩) = -coefficient ξ (.inr ⟨m, k⟩) := by
  ext i
  simp [coefficient, flipLevel, flipScalar, levelSign]

theorem flipLevel_endpoint (m : ℕ) (ξ : Noise3) :
    seriesPath (flipLevel m ξ) oneTime = seriesPath ξ oneTime := by
  ext i
  change wienerPath (flipScalar m (ξ i)) oneTime = wienerPath (ξ i) oneTime
  rw [(OAIBridge.gaussian_series.2.2 _).2, (OAIBridge.gaussian_series.2.2 _).2]
  simp [flipScalar, levelSign]

theorem flipLevel_increment (m : ℕ) :
    ∀ᵐ ξ ∂noise3Law, areaIncrement m 0 (seriesPath (flipLevel m ξ)) =
      -areaIncrement m 0 (seriesPath ξ) := by
  obtain ⟨F, _, hF⟩ := ARW055.CoarseChordStatement_holds
    ARW046.SeriesGridStatement_holds OAIBridge.gaussian_series m
  have hI := ARW055.SeriesIncrementStatement_holds
    ARW047.SeriesMidpointStatement_holds OAIBridge.gaussian_series
    PATH007.AreaIncrementIdentityStatement_holds
  have hp := flipLevel_preserving m
  filter_upwards [hI, hp.quasiMeasurePreserving.ae hI, hF,
    hp.quasiMeasurePreserving.ae hF] with ξ hξ hξ' hC hC'
  rw [hξ'.2 m, hξ.2 m, hC', hC, flipLevel_head]
  simp only [flipLevel_detail, ARW051.cross3_neg_left, Finset.sum_neg_distrib, smul_neg]

end SFLean.Full.W.MGX020
