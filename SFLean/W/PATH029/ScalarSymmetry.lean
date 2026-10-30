module

public import SFLean.Full.Defs.Paths.Gaussian

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Topology BigOperators

namespace SFLean.Full.W.PATH029

open SFLean.Full.Defs.Paths

lemma level_neg (n : ℕ) (ω : Noise) : level n (-ω) = -level n ω := by
  simp [level, neg_smul, Finset.sum_neg_distrib, smul_neg]

lemma wienerPath_neg (ω : Noise) : wienerPath (-ω) = -wienerPath ω := by
  simp [wienerPath, level_neg, tsum_neg, neg_smul, add_comm]

lemma bridge_neg (ω : Noise) : bridge (-ω) = -bridge ω := by
  simp [bridge, wienerPath_neg, neg_smul, sub_eq_add_neg, add_comm]

lemma neg_noise_preserving :
    MeasurePreserving (fun ω : Noise => -ω) noiseLaw noiseLaw := by
  refine ⟨measurable_neg, ?_⟩
  change (Measure.infinitePi (fun _ : Index => ProbabilityTheory.gaussianReal 0 1)).map
    (fun ω k => -ω k) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_neg)]
  simp only [ProbabilityTheory.gaussianReal_map_neg, neg_zero]
  rfl

def flipNoise (b : Bool) (ω : Noise) : Noise := if b then -ω else ω

lemma flipNoise_preserving (b : Bool) :
    MeasurePreserving (flipNoise b) noiseLaw noiseLaw := by
  cases b
  · exact MeasurePreserving.id noiseLaw
  · exact neg_noise_preserving

lemma bridge_flipNoise (b : Bool) (ω : Noise) :
    bridge (flipNoise b ω) = (if b then (-1 : ℝ) else 1) • bridge ω := by
  cases b <;> simp [flipNoise, bridge_neg]

end SFLean.Full.W.PATH029
