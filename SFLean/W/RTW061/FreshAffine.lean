module

public import SFLean.Full.Routes.ProbabilityNodes
public import OAI.Analysis.HardSphere.Paths.Index

@[expose] public section

noncomputable section

open MeasureTheory SFLean.Full.Routes

namespace SFLean.Full.W.RTW061

theorem freshCoefficient_eq (l : ℕ) :
    ((2^l : ℕ) : ℝ) * cvel * decay^l =
      cvel * (2 : ℝ)^((3 : ℝ)*l/4) := by
  change OAI.HardSphere.DyadicSkeleton.freshScale l = _
  rw [OAI.HardSphere.DyadicSkeleton.freshScale_eq_rpow]
  change cvel * ((2 : ℝ)^l)^((3 : ℝ)/4) = _
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 2
  ring

theorem FreshAffineStatement_holds : SFLean.Full.Routes.FreshAffineStatement := by
  intro u k l b _hk _hstart hend j
  refine ⟨fun ω => position ω j (u+k) -
    cvel * (2 : ℝ)^((3 : ℝ)*l/4) * uniform ω j l b, ?_, ?_, ?_⟩
  · exact (OAI.HardSphere.DyadicSkeleton.measurable_position j (u+k)).sub
      (measurable_const.mul (OAI.HardSphere.DyadicSkeleton.measurable_uniform j l b))
  · intro ω t
    have h := OAI.HardSphere.DyadicSkeleton.position_update_future ω j l b (u+k) hend t
    change position (Function.update ω (j,l,b) t) j (u+k) - position ω j (u+k) =
      ((2^l : ℕ) : ℝ) * cvel * decay^l *
        (2*((t : ℝ) - (ω (j,l,b) : ℝ))) at h
    rw [freshCoefficient_eq] at h
    simp only [uniform, Function.update_self]
    nlinarith [h]
  · intro ω
    ring

end SFLean.Full.W.RTW061
