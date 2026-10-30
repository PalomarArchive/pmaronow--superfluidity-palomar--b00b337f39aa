module

public import SFLean.W.LNX028.Interval
public import SFLean.W.LNX028.Scalars

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CC01.Coll

open SFLean.Full.NCRI SFLean.Full.NCRI.Local

/-- The Euclidean interval estimate only needs the opponent's oscillation bound. -/
theorem interval_collision_bound (p : Parameters) (hp : standing p) (y x : R3)
    (z : Path)
    (hz : ∀ k ∈ Finset.range (halfMesh p), oscillation p z k ≤ D p^(1/12 : ℝ))
    (q : ℕ) (hq : q < halfMesh p)
    (hbulk : (D p)⁻¹/2 ≤ (q : ℝ)*p.t.val/halfMesh p) :
    bridgeMeasure (delta p) y x
      {w | (halfMinus p y w ∧ halfPlus p x w) ∧ collidesOn p z w (window p q)} ≤
      ENNReal.ofReal (LNX028.intervalConstant p.t*r p^3*D p^(1/4 : ℝ)/
        (p.t.val^(3/2 : ℝ)*((q : ℝ)*p.t.val/halfMesh p)^(3/2 : ℝ))) := by
  have hD : 2 < D p := hp.2.2.2.2.1
  have hn : (0 : ℝ) < halfMesh p := by exact_mod_cast LNX028.mesh_pos p hp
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
  have hprob := LNX028.normalized_interval_bound p hp y x z hz q hq hq0
  have hb : bridgeLaw (delta p) y x
      {w | (halfMinus p y w ∧ halfPlus p x w) ∧ collidesOn p z w (window p q)} ≤
      ENNReal.ofReal (OAI.HardSphere.Bridge.hitConstant*r p^3*
        (16*D p^(1/4 : ℝ)/a^(3/2 : ℝ))) := by
    apply hprob.trans (ENNReal.ofReal_le_ofReal ?_)
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (LNX028.interval_factor_bound (D p) a
        (by linarith) ha ha1)
        (mul_nonneg OAI.HardSphere.Bridge.hitConstant_pos.le
          (pow_nonneg (LNX028.radius_pos p hp).le _))
  rw [bridgeMeasure, Measure.smul_apply, smul_eq_mul]
  calc
    _ ≤ ENNReal.ofReal ((4*Real.pi*(delta p).val)^(-(3/2) : ℝ))*
        ENNReal.ofReal (OAI.HardSphere.Bridge.hitConstant*r p^3*
          (16*D p^(1/4 : ℝ)/a^(3/2 : ℝ))) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal (LNX028.heatDensity_le _ _)) hb
    _ = ENNReal.ofReal ((4*Real.pi*(delta p).val)^(-(3/2) : ℝ)*
        (OAI.HardSphere.Bridge.hitConstant*r p^3*
          (16*D p^(1/4 : ℝ)/a^(3/2 : ℝ)))) := by
      exact (ENNReal.ofReal_mul
        (show 0 ≤ (4*Real.pi*(delta p).val)^(-(3/2) : ℝ) by
          have hd := (delta p).property
          positivity)).symm
    _ = _ := by
      rw [show (delta p).val = 2*p.t.val from rfl,
        LNX028.normalize_interval_constant p.t (r p) (D p) a ha]

end SFLean.Full.W.CC01.Coll
