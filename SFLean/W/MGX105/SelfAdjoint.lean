module

public import SFLean.W.MGX105.PathReversal

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX105
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem pathPairing_reverse (p : Problem) (t : ℝ) (f g : Hilbert p) (x : Path p) :
    pathPairing p t f g (reversePath p x) = star (pathPairing p t g f x) := by
  have hz : reversePath p x Paths.zeroTime = x Paths.oneTime := by
    change x (OAI.HardSphere.Wiener.reverseTime 0) = x 1
    rw [OAI.HardSphere.Wiener.reverseTime_zero]
  have ho : reversePath p x Paths.oneTime = x Paths.zeroTime := by
    change x (OAI.HardSphere.Wiener.reverseTime 1) = x 0
    rw [OAI.HardSphere.Wiener.reverseTime_one]
  simp only [pathPairing, hz, ho, multiplier_reverse, star_mul, star_star]
  ring

theorem transition_clamp (p : Problem) (t : ℝ) :
    transition p (max 0 t) = transition p t := by
  simp only [transition, max_eq_right (le_max_left 0 t)]

theorem N10SelfAdjointStatement_holds : SFLean.Full.Magnetic.N10SelfAdjointStatement := by
  intro hconstruction _ p hp t
  have hpair := (hconstruction p hp (max 0 t) (le_max_left 0 t)).1
  rw [transition_clamp] at hpair
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change inner ℂ (transition p t f) g = inner ℂ f (transition p t g)
  rw [← inner_conj_symm, (hpair g f).2, (hpair f g).2, ← integral_conj]
  have hr := (reverse_preserving p (max 0 t)).integral_comp
    (reversePath p).measurableEmbedding (pathPairing p (max 0 t) f g)
  rw [← hr]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => (pathPairing_reverse p (max 0 t) f g x).symm

end SFLean.Full.W.MGX105
