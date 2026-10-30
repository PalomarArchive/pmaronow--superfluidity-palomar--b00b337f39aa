module

public import SFLean.Full.NCRI.InsertionRefinements

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SFLean.Full.W.LNX031
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem collidesOn_closed (p : Parameters) (z : Path) (A : Set Time)
    (hA : IsClosed A) : IsClosed {w | collidesOn p z w A} := by
  let B : Set (Path × Time) := {v | v.2 ∈ A ∧ dist (z v.2) (v.1 v.2) ≤ r p}
  have hB : IsClosed B := by
    change IsClosed ({v : Path × Time | v.2 ∈ A} ∩
      {v | dist (z v.2) (v.1 v.2) ≤ r p})
    exact (hA.preimage continuous_snd).inter
      (isClosed_le (by fun_prop) continuous_const)
  convert isClosedMap_fst_of_compactSpace B hB using 1
  ext w
  constructor
  · rintro ⟨s, hs, hd⟩
    exact ⟨(w, s), ⟨hs, hd⟩, rfl⟩
  · rintro ⟨⟨v, s⟩, hs, rfl⟩
    exact ⟨s, hs.1, hs.2⟩

theorem not_pass_measurable (p : Parameters) (E : Exposed p) (i k : Row p)
    (z : Path) : MeasurableSet {w | ¬pass p E i k w z} := by
  classical
  by_cases h : cellDistance (anchor p E i) (anchor p E k) ≤ 123
  · convert (collidesOn_closed p z univ isClosed_univ).measurableSet using 1
    ext w
    simp only [pass, h, true_implies, not_forall, not_lt, collidesOn,
      mem_ofPred_eq, mem_univ, true_and, dist_comm]
  · simp [pass, h]

theorem row_collision_le_free (p : Parameters) (E : Exposed p) (i j k : Row p)
    (z : Path) :
    rowKernel p E i j {w | ¬pass p E i k w z} ≤
      bridgeMeasure (delta p) (E.1.1 i) (E.1.2 j)
        {w | w ∈ widened p E i j ∧ collidesOn p z w univ} := by
  classical
  rw [rowKernel, Measure.restrict_apply (not_pass_measurable p E i k z)]
  apply measure_mono
  intro w hw
  refine ⟨⟨hw.2.1, hw.2.2.1⟩, ?_⟩
  have hc : ¬∀ a : Time, r p < dist (w a) (z a) := by
    intro ha
    exact hw.1 (fun _ => ha)
  push Not at hc
  obtain ⟨a, ha⟩ := hc
  exact ⟨a, mem_univ a, by simpa [dist_comm] using ha⟩

theorem CollisionNormalizationStatement_holds :
    SFLean.Full.NCRI.Local.CollisionNormalizationStatement := by
  intro s hs t ht hCollision
  obtain ⟨C, hC, hBound⟩ := hCollision
  have hMass : 0 < lowerRowMass t.val := by
    unfold lowerRowMass
    have htpos := t.property
    positivity
  let A : ℝ := C*s.alpha0*t.val ^ (-(3/2) : ℝ)
  have hA : 0 < A := by
    dsimp [A]
    have hAlpha : 0 < s.alpha0 := by linarith [hs.1.1]
    have htpos := t.property
    positivity
  refine ⟨A/lowerRowMass t.val, div_pos hA hMass, ?_⟩
  intro p hp hps hpt E hE hSep i hi j hj hRow k hk hki l hl hlj z hz
  have hFree := hBound p hp hps hpt E hE hSep i hi j hj k hk hki l hl hlj z hz
  have hLower : ENNReal.ofReal (lowerRowMass t.val) ≤ rowKernel p E i j univ := by
    simpa [hpt] using hRow
  have hD : 0 ≤ D p ^ (-(1/4) : ℝ) := Real.rpow_nonneg (by linarith [hp.2.2.2.2.1]) _
  calc
    rowKernel p E i j {w | ¬pass p E i k w z} ≤
        bridgeMeasure (delta p) (E.1.1 i) (E.1.2 j)
          {w | w ∈ widened p E i j ∧ collidesOn p z w univ} :=
      row_collision_le_free p E i j k z
    _ ≤ ENNReal.ofReal (A*D p ^ (-(1/4) : ℝ)) := hFree
    _ = ENNReal.ofReal ((A/lowerRowMass t.val)*D p ^ (-(1/4) : ℝ))*
        ENNReal.ofReal (lowerRowMass t.val) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    _ ≤ ENNReal.ofReal ((A/lowerRowMass t.val)*D p ^ (-(1/4) : ℝ))*
        rowKernel p E i j univ := mul_le_mul_right hLower _

end SFLean.Full.W.LNX031
