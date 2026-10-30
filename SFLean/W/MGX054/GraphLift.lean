module

public import SFLean.W.MGX054.Forms

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX054

open SFLean.Full.Operators SFLean.Full.Magnetic

theorem N13FreeGraphLiftStatement_holds :
    SFLean.Full.Magnetic.N13FreeGraphLiftStatement := by
  intro p u C _hC hbound
  have hb (n : ℕ) : (1 / ((n : ℝ) + 1))⁻¹ *
      (‖scalarEquiv p.N p.M u‖ ^ 2 -
        (inner ℂ (scalarEquiv p.N p.M u)
          (OAI.HardSphere.freeTransition p.N p.M (1 / ((n : ℝ) + 1))
            (scalarEquiv p.N p.M u))).re) ≤ C := by
    let t : ℝ := 1 / ((n : ℝ) + 1)
    have ht : 0 < t := by dsimp [t]; positivity
    have ht1 : t ≤ 1 := by
      apply (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
      linarith [Nat.cast_nonneg (α := ℝ) n]
    apply (inv_mul_le_iff₀' ht).2
    rw [← heatDefect_eq p t ht.le u]
    exact hbound t ht ht1
  obtain ⟨v, hs, hn⟩ := OAI.HardSphere.free_graph_lift_of_heat_bound
    p.N p.M (-1) (by norm_num) (scalarEquiv p.N p.M u) C hb
  refine ⟨(jetEquiv p.N p.M).symm (v : OAI.HardSphere.HilbertJet p.N p.M),
    freeForm_transport p v, ?_, ?_⟩
  · exact (scalar_transport p v).trans
      ((congrArg (scalarEquiv p.N p.M).symm hs).trans
        ((scalarEquiv p.N p.M).symm_apply_apply u))
  · change ‖(jetEquiv p.N p.M).symm
      (v : OAI.HardSphere.HilbertJet p.N p.M)‖ ^ 2 ≤ ‖u‖ ^ 2 + C
    rw [(jetEquiv p.N p.M).symm.norm_map]
    change ‖(v : OAI.HardSphere.HilbertJet p.N p.M)‖ ^ 2 ≤
      ‖scalarEquiv p.N p.M u‖ ^ 2 + C at hn
    rw [(scalarEquiv p.N p.M).norm_map] at hn
    exact hn

end SFLean.Full.W.MGX054
