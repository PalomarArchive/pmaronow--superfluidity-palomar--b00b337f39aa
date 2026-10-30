module

public import SFLean.W.CC01.Coll.FirstHalf
public import SFLean.W.LNX030.Reversal

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CC01.Coll

open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem reversePath_twice (w : Path) : reversePath (reversePath w) = w := by
  ext s c
  change w (reverseTime (reverseTime s)) c = w s c
  rw [LNX030.reverseTime_involutive]

theorem halfMinus_reverse (hrev : BridgeReversalStatement) (p : Parameters)
    (hp : standing p) (y : R3) (w : Path) :
    halfMinus p y (reversePath w) ↔ halfPlus p y w := by
  simpa only [reversePath_twice] using hrev.2 p hp y (reversePath w)

theorem second_half_bound (hrev : BridgeReversalStatement) (p : Parameters)
    (hp : standing p) (E : Exposed p) (hsep : separated p E)
    (i j k l : Row p) (hj : j ∈ slots p E) (hlj : l ≠ j)
    (z : Path) (hz : z ∈ permitted p E k l) :
    bridgeMeasure (delta p) (E.1.1 i) (E.1.2 j)
      {w | w ∈ widened p E i j ∧ collidesOn p z w {a | 1/2 ≤ a.val}} ≤
      ENNReal.ofReal (firstHalfConstant p.t*p.spatial.alpha0*
        p.t.val^(-(3/2) : ℝ)*D p^(-(1/4) : ℝ)) := by
  have hzr : halfMinus p (E.1.2 l) (reversePath z) :=
    (halfMinus_reverse hrev p hp (E.1.2 l) z).mpr hz.2.1
  have hfirst := free_first_half_bound p hp (E.1.2 j) (E.1.1 i) (E.1.2 l)
    (reversePath z) hzr (hsep.2 j hj l hlj)
  let A : Set Path := {w | (halfMinus p (E.1.2 j) w ∧ halfPlus p (E.1.1 i) w) ∧
    collidesOn p (reversePath z) w {a | a.val ≤ 1/2}}
  have hsub : {w | w ∈ widened p E i j ∧
      collidesOn p z w {a | 1/2 ≤ a.val}} ⊆ reversePath ⁻¹' A := by
    intro w hw
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (halfMinus_reverse hrev p hp (E.1.2 j) w).mpr hw.1.2
    · exact (hrev.2 p hp (E.1.1 i) w).mp hw.1.1
    · obtain ⟨a, ha, hd⟩ := hw.2
      refine ⟨reverseTime a, ?_, ?_⟩
      · change 1/2 ≤ a.val at ha
        change 1-a.val ≤ 1/2
        linarith
      · change dist (z (reverseTime (reverseTime a)))
          (w (reverseTime (reverseTime a))) ≤ r p
        simpa only [LNX030.reverseTime_involutive] using hd
  have hle := (measure_mono
    (μ := bridgeMeasure (delta p) (E.1.1 i) (E.1.2 j)) hsub).trans
      (Measure.le_map_apply LNX030.reversePath_continuous.measurable.aemeasurable A)
  rw [hrev.1] at hle
  exact hle.trans hfirst

end SFLean.Full.W.CC01.Coll

namespace SFLean.Full.W.CC01

open SFLean.Full.NCRI SFLean.Full.NCRI.Local Coll

theorem CollisionReversalAssemblyStatement_holds :
    SFLean.Full.NCRI.Local.CollisionReversalAssemblyStatement := by
  intro hrev _ s hs t _ hh
  obtain ⟨C, hC, hhalf⟩ := hh
  refine ⟨C+firstHalfConstant t, add_pos hC (firstHalfConstant_pos t), ?_⟩
  intro p hp hps hpt E hvalid hsep i hi j hj k hk hki l hl hlj z hz
  let A : Set Path := {w | w ∈ widened p E i j ∧
    collidesOn p z w {a | a.val ≤ 1/2}}
  let B : Set Path := {w | w ∈ widened p E i j ∧
    collidesOn p z w {a | 1/2 ≤ a.val}}
  have hsub : {w | w ∈ widened p E i j ∧ collidesOn p z w univ} ⊆ A ∪ B := by
    intro w ⟨hw, a, _, ha⟩
    rcases le_total a.val (1/2) with h | h
    · exact Or.inl ⟨hw, a, h, ha⟩
    · exact Or.inr ⟨hw, a, h, ha⟩
  have hfirst := hhalf p hp hps hpt E hvalid hsep i hi j hj k hk hki l hl hlj z hz
  have hlast : bridgeMeasure (delta p) (E.1.1 i) (E.1.2 j) B ≤
      ENNReal.ofReal (firstHalfConstant t*s.alpha0*t.val^(-(3/2) : ℝ)*
        D p^(-(1/4) : ℝ)) := by
    simpa only [hps, hpt] using second_half_bound hrev p hp E hsep i j k l hj hlj z hz
  have hα0 : 0 ≤ s.alpha0 := le_trans (by norm_num) hs.1.1
  have ht := t.property
  have hD : 0 < D p := by linarith [hp.2.2.2.2.1]
  have hnonnegC : 0 ≤ C*s.alpha0*t.val^(-(3/2) : ℝ)*D p^(-(1/4) : ℝ) := by
    positivity
  have hnonnegK : 0 ≤ firstHalfConstant t*s.alpha0*t.val^(-(3/2) : ℝ)*
      D p^(-(1/4) : ℝ) := by
    have hK := (firstHalfConstant_pos t).le
    positivity
  calc
    bridgeMeasure (delta p) (E.1.1 i) (E.1.2 j)
        {w | w ∈ widened p E i j ∧ collidesOn p z w univ} ≤
        bridgeMeasure (delta p) (E.1.1 i) (E.1.2 j) (A ∪ B) := measure_mono hsub
    _ ≤ bridgeMeasure (delta p) (E.1.1 i) (E.1.2 j) A +
        bridgeMeasure (delta p) (E.1.1 i) (E.1.2 j) B := measure_union_le A B
    _ ≤ ENNReal.ofReal (C*s.alpha0*t.val^(-(3/2) : ℝ)*D p^(-(1/4) : ℝ)) +
        ENNReal.ofReal (firstHalfConstant t*s.alpha0*t.val^(-(3/2) : ℝ)*
          D p^(-(1/4) : ℝ)) := add_le_add hfirst hlast
    _ = ENNReal.ofReal ((C+firstHalfConstant t)*s.alpha0*t.val^(-(3/2) : ℝ)*
        D p^(-(1/4) : ℝ)) := by
      rw [← ENNReal.ofReal_add hnonnegC hnonnegK]
      congr 1
      ring

end SFLean.Full.W.CC01
