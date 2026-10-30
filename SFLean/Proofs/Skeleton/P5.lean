module

public import SFLean.Statements.Skeleton.Nodes
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

/-!
Section 10.3 Step 6 (`sec:stiff-parameters`), at edaf382:
choose a natural group size satisfying all three printed tests.
The coefficient in the third test is fixed before this choice.
-/

noncomputable section

open Filter Real
open scoped Topology

namespace SFLean.Skeleton

/-- Positive useful fraction from the existing spatial and thermal requirements. -/
theorem p5_qu_pos {W : World} (s : Step5 W) : 0 < s.qu := by
  unfold Step5.qu qu
  exact div_pos (mul_pos (by norm_num) s.spatial.1.2.1)
    (mul_pos (by norm_num) s.H1_pos)

/-- The three size tests hold together for some natural group size. -/
theorem p5_group_size_exists (q pmax C ε : ℝ) (hq : 0 < q)
    (hpmax : 0 < pmax) (hε : 0 < ε) :
    ∃ M : ℕ, 16 ≤ q * M ∧ exp (-(q * M / 8)) < pmax / 2 ∧
      C / (mstar q M : ℝ) < ε / 2 := by
  have hlin : Tendsto (fun M : ℕ => q * (M : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hq
  have hsize : ∀ᶠ M : ℕ in atTop, 16 ≤ q * M :=
    hlin.eventually_ge_atTop 16
  have htail : ∀ᶠ M : ℕ in atTop, exp (-(q * M / 8)) < pmax / 2 := by
    have hlim : Tendsto (fun M : ℕ => exp (-(q * M / 8))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (hlin.atTop_div_const (by norm_num))
    exact hlim.eventually_lt_const (half_pos hpmax)
  have hfloor : Tendsto (fun M : ℕ => (mstar q M : ℝ)) atTop atTop := by
    unfold mstar
    exact tendsto_natCast_atTop_atTop.comp
      (tendsto_nat_floor_atTop.comp (hlin.atTop_div_const (by norm_num)))
  have herror : ∀ᶠ M : ℕ in atTop, C / (mstar q M : ℝ) < ε / 2 := by
    have hlim : Tendsto (fun M : ℕ => C / (mstar q M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hfloor
    exact hlim.eventually_lt_const (half_pos hε)
  exact (hsize.and (htail.and herror)).exists

/-- Every admissible predecessor extends with the printed lambda0 formula. -/
theorem p5_exists_extension {W : World} (s : Step5 W) :
    ∃ t : Step6 W, t.toStep5 = s := by
  obtain ⟨M, hsize, htail, herror⟩ :=
    p5_group_size_exists s.qu s.pmax (C1 (massRatio s.t) s.lambda0) s.εmax
      (p5_qu_pos s) s.base.pos s.εmax_pos
  exact ⟨{
    toStep5 := s
    M := M
    quM := hsize
    tail := htail
    group_error := herror
  }, rfl⟩

/-- P5: the frozen group-size extension statement. -/
theorem node_p5 (W : World) : NodeP5Statement W := by
  intro _ s
  exact p5_exists_extension s

end SFLean.Skeleton
