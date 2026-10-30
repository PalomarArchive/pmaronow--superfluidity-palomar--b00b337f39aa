module

public import SFLean.Full.Thermal.Slab.Laws
public import OAI.Analysis.HardSphere.Allocation.CertificateSix

@[expose] public section

/-! Finite assignment assembly. No independence or conditional law is used. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Thermal.Slab

theorem not_certificate_iff (s : Spatial) (q : Parameters) (H : ℝ) (v : Site)
    (x : Path q.N) : ¬certificate s q H v x ↔ ∃ j, bad s q H j v x := by
  classical
  constructor
  · intro hn
    by_contra h
    have h0 := not_exists.mp h (0 : Fin 6)
    have h1 := not_exists.mp h (1 : Fin 6)
    have h2 := not_exists.mp h (2 : Fin 6)
    have h3 := not_exists.mp h (3 : Fin 6)
    have h4 := not_exists.mp h (4 : Fin 6)
    have h5 := not_exists.mp h (5 : Fin 6)
    simp [bad] at h0 h1 h2 h3 h4 h5
    exact hn ⟨h0, h1, h2, h3, h4, h5⟩
  · rintro ⟨j, hj⟩ hc
    rcases hc with ⟨h0, h1, h2, h3, h4, h5⟩
    fin_cases j
    · exact (not_lt.mpr h0) (by simpa [bad] using hj)
    · exact (not_le.mpr h1) (by simpa [bad] using hj)
    · exact (not_le.mpr h2) (by simpa [bad] using hj)
    · exact (not_lt.mpr h3) (by simpa [bad] using hj)
    · have hn : ¬(∀ i, visits q.geometry v (particle x i) → regular s q (particle x i)) :=
        by simpa [bad] using hj
      exact hn h4
    · exact (not_le.mpr h5) (by simpa [bad] using hj)

theorem certificate_mono (s : Spatial) (q : Parameters) {H H' : ℝ}
    (hD : 0 ≤ density q) (hH : H ≤ H') (v : Site) (x : Path q.N)
    (h : certificate s q H v x) : certificate s q H' v x := by
  exact ⟨h.1, h.2.1, h.2.2.1,
    h.2.2.2.1.trans (mul_le_mul_of_nonneg_right hH hD), h.2.2.2.2⟩

theorem jointBound_mono (s : Spatial) (q : Parameters) {H H' p depth : ℝ}
    (mu : Measure (Path q.N)) (hD : 0 ≤ density q) (hH : H ≤ H')
    (h : jointBound s q H p depth mu) : jointBound s q H' p depth mu := by
  intro A hA
  apply le_trans (measure_mono ?_) (h A hA)
  intro x hx v hv hc
  exact hx v hv (certificate_mono s q hD hH v x hc)

/-- Natural powers avoid a fractional-power convention at the union step. -/
def testBase (p : ℝ) : ℝ := (p/6)^6

def SixTestAssemblyStatement : Prop :=
  ∀ (s : Spatial) (q : Parameters) (H p depth : ℝ) (mu : Measure (Path q.N)),
    0 < p → p < 1 →
    (∀ j : Fin 6, singleTestBound s q H (testBase p) depth mu j) →
    jointBound s q H p depth mu

theorem sixTest_assembly : SixTestAssemblyStatement := by
  classical
  intro s q H p depth mu hp hp1 hj A hA
  let bad' (j : Fin 6) (v : Site) (x : Path q.N) :=
    siteAllowed q.geometry depth v ∧ bad s q H j v x
  have hb0 : 0 ≤ p/6 := by positivity
  have hb1 : ENNReal.ofReal (p/6) ≤ 1 := by
    apply ENNReal.ofReal_le_one.mpr
    linarith
  have hbad (j : Fin 6) (B : Finset Site) :
      mu {x | ∀ v ∈ B, bad' j v x} ≤ ENNReal.ofReal (p/6)^(6*B.card) := by
    by_cases hB : allowedSet q.geometry depth B
    · calc
        _ ≤ mu {x | ∀ v ∈ B, bad s q H j v x} :=
          measure_mono (fun _ hx v hv => (hx v hv).2)
        _ ≤ ENNReal.ofReal (testBase p^B.card) := hj j B hB
        _ = _ := by
          rw [ENNReal.ofReal_pow (by unfold testBase; positivity)]
          rw [testBase, ENNReal.ofReal_pow hb0, pow_mul]
    · have hempty : {x | ∀ v ∈ B, bad' j v x} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hx
        exact hB (fun v hv => (hx v hv).1)
      rw [hempty, measure_empty]
      exact bot_le
  have h := OAI.HardSphere.FreeVisits.finite_failure_union_finset
    mu (by norm_num : 0 < 6) bad' hb1 hbad A
  have hfactor : (6 : ℝ≥0∞)*ENNReal.ofReal (p/6) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6)]
    congr 1
    ring
  calc
    _ ≤ mu {x | ∀ v ∈ A, ∃ j, bad' j v x} := by
      apply measure_mono
      intro x hx v hv
      obtain ⟨j, hjv⟩ := (not_certificate_iff s q H v x).mp (hx v hv)
      exact ⟨j, hA v hv, hjv⟩
    _ ≤ ((6 : ℝ≥0∞)*ENNReal.ofReal (p/6))^A.card := h
    _ = _ := by rw [hfactor, ENNReal.ofReal_pow hp.le]

end SFLean.Full.Thermal.Slab
