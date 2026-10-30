module

public import SFLean.W.LNX028.Interval
public import SFLean.W.LNX028.Scalars

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.LNX028

open SFLean.Full.NCRI
open SFLean.Full.NCRI.Local

theorem IntervalCollisionStatement_holds : SFLean.Full.NCRI.Local.IntervalCollisionStatement := by
  intro _ _ s _ t _
  refine ⟨intervalConstant t, intervalConstant_pos t, ?_⟩
  intro p hp _ hpt E _ _ i _ j _ k _ _ l _ _ z hz q hq hbulk
  have hD : 2 < D p := hp.2.2.2.2.1
  have hn : (0 : ℝ) < halfMesh p := by exact_mod_cast mesh_pos p hp
  have ht := p.t.property
  let a : ℝ := (q : ℝ)*p.t.val/halfMesh p
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hbulk
  have hq0 : 0 < q := by
    by_contra hh
    have hzero : q = 0 := by omega
    simp [a, hzero] at ha
  have ha1 : a ≤ 1 := by
    have hqn : (q : ℝ) ≤ halfMesh p := by exact_mod_cast hq.le
    have htime : p.t.val ≤ 1 := hp.2.2.2.2.2.2.1
    apply le_trans _ htime
    exact (div_le_iff₀ hn).2 (by nlinarith)
  have hprob := normalized_interval_bound p hp (E.1.1 i) (E.1.2 j) z
    hz.1.2.2.1 q hq hq0
  have hb : bridgeLaw (delta p) (E.1.1 i) (E.1.2 j)
      {w | w ∈ widened p E i j ∧ collidesOn p z w (window p q)} ≤
      ENNReal.ofReal (OAI.HardSphere.Bridge.hitConstant*r p^3*
        (16*D p^(1/4 : ℝ)/a^(3/2 : ℝ))) := by
    apply hprob.trans (ENNReal.ofReal_le_ofReal ?_)
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (interval_factor_bound (D p) a (by linarith) ha ha1)
        (mul_nonneg OAI.HardSphere.Bridge.hitConstant_pos.le (pow_nonneg (radius_pos p hp).le _))
  rw [bridgeMeasure, Measure.smul_apply, smul_eq_mul]
  calc
    _ ≤ ENNReal.ofReal ((4*Real.pi*(delta p).val)^(-(3/2) : ℝ))*
        ENNReal.ofReal (OAI.HardSphere.Bridge.hitConstant*r p^3*
          (16*D p^(1/4 : ℝ)/a^(3/2 : ℝ))) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal (heatDensity_le _ _)) hb
    _ = ENNReal.ofReal ((4*Real.pi*(delta p).val)^(-(3/2) : ℝ)*
        (OAI.HardSphere.Bridge.hitConstant*r p^3*(16*D p^(1/4 : ℝ)/a^(3/2 : ℝ)))) := by
      exact (ENNReal.ofReal_mul
        (show 0 ≤ (4*Real.pi*(delta p).val)^(-(3/2) : ℝ) by
          have hd := (delta p).property
          positivity)).symm
    _ = _ := by
      rw [show (delta p).val = 2*p.t.val from rfl,
        normalize_interval_constant p.t (r p) (D p) a ha,
        show intervalConstant p.t = intervalConstant t from congrArg intervalConstant hpt]

end SFLean.Full.W.LNX028
