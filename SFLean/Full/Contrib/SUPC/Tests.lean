module

public import SFLean.Full.Contrib.SUPC.Residuals
public import OAI.Analysis.HardSphere.Allocation.CertificateSix

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.SUPC
open SFLean.Full.Challenge.V2.Stiffness
open Paths SUPT

def testBound (s : SpatialData) (q : Job) (H p : ℝ) (j : Fin 6) : Prop :=
  ∀ A : Finset (Fin 3 → ℤ), sites q A →
    slab q {x | ∀ v ∈ A, bad s q H j v x} ≤ ENNReal.ofReal (p^A.card)

def threshold (s : SpatialData) (q : Job) (H : ℝ) : SFLean.Full.Thermal.Slab.Trajectory → ℝ
  | .visitors => H*density q
  | .diameter => s.theta*density q
  | .irregular => 1

theorem not_certificate (s : SpatialData) (q : Job) (H : ℝ)
    (v : Fin 3 → ℤ) (x : ContainerPath q.N) :
    ¬containerCertificate (params s q H) v x ↔ ∃ j, bad s q H j v x := by
  constructor
  · intro hn
    by_contra h
    have hall := not_exists.mp h
    apply hn
    exact ⟨le_of_not_gt (hall 0), lt_of_not_ge (hall 1), lt_of_not_ge (hall 2),
      le_of_not_gt (hall 3), not_not.mp (hall 4), lt_of_not_ge (hall 5)⟩
  · rintro ⟨j, hj⟩ ⟨h0, h1, h2, h3, h4, h5⟩
    fin_cases j
    · exact not_lt_of_ge h0 hj
    · exact not_le_of_gt h1 hj
    · exact not_le_of_gt h2 hj
    · exact not_lt_of_ge h3 hj
    · exact hj h4
    · exact not_le_of_gt h5 hj

theorem bad_count (s : SpatialData) (q : Job) (H : ℝ)
    (j : SFLean.Full.Thermal.Slab.Trajectory) (v : Fin 3 → ℤ) (x : ContainerPath q.N)
    (h : bad s q H (SFLean.Full.Thermal.Slab.testIndex j) v x) :
    threshold s q H j ≤ (markedCount s q (SFLean.Full.Thermal.Slab.testEvent j) v x : ℝ) := by
  cases j with
  | visitors => simpa [threshold, SFLean.Full.Thermal.Slab.testEvent,
      SFLean.Full.Thermal.Slab.testIndex, bad, markedCount, pathEvent, containerVisitors] using h.le
  | diameter =>
      change s.theta*density q ≤ ((containerLongVisitors v x).card : ℝ)
      exact h
  | irregular =>
      have hh : ¬∀ i, containerVisits v x i →
          Thermal.regularLift (params s q 0) (containerParticlePath q.N x i) := h
      push Not at hh
      obtain ⟨i, hv, hi⟩ := hh
      have hn : 0 < markedCount s q .irregular v x := Finset.card_pos.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hi⟩⟩
      change (1:ℝ) ≤ (markedCount s q .irregular v x : ℝ)
      exact_mod_cast hn

theorem double_count (s : SpatialData) (q : Job) (H : ℝ)
    (j : SFLean.Full.Thermal.Slab.Trajectory) (A : Finset (Fin 3 → ℤ))
    (x : ContainerPath q.N)
    (hx : ∀ v ∈ A, bad s q H (SFLean.Full.Thermal.Slab.testIndex j) v x) :
    threshold s q H j*A.card ≤ statistic s q (SFLean.Full.Thermal.Slab.testEvent j) A x := by
  calc
    _ = ∑ _v ∈ A, threshold s q H j := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun v hv => bad_count s q H j v x (hx v hv)

theorem six_tests (s : SpatialData) (q : Job) (H p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (htests : ∀ j : Fin 6, testBound s q H ((p/6)^6) j)
    (A : Finset (Fin 3 → ℤ)) (hA : sites q A) :
    slab q {x | ∀ v ∈ A, ¬containerCertificate (params s q H) v x} ≤
      ENNReal.ofReal (p^A.card) := by
  have hbase : ENNReal.ofReal (p/6) ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
  have htest (j : Fin 6) (B : Finset (Fin 3 → ℤ)) :
      slab q {x | ∀ v ∈ B, interior q.shape (length q) v ∧ bad s q H j v x} ≤
        ENNReal.ofReal (p/6)^(6*B.card) := by
    by_cases hB : sites q B
    · have he : {x | ∀ v ∈ B, interior q.shape (length q) v ∧ bad s q H j v x} =
          {x | ∀ v ∈ B, bad s q H j v x} := by
        ext x
        exact ⟨fun hx v hv => (hx v hv).2, fun hx v hv => ⟨hB v hv, hx v hv⟩⟩
      rw [he]
      convert htests j B hB using 1
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), pow_mul]
    · have hempty : {x : ContainerPath q.N |
          ∀ v ∈ B, interior q.shape (length q) v ∧ bad s q H j v x} = ∅ := by
        ext x
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        intro hx
        exact hB (fun v hv => (hx v hv).1)
      rw [hempty, measure_empty]
      exact bot_le
  have hu := OAI.HardSphere.FreeVisits.finite_failure_union_finset
    (slab q) (by norm_num : 0 < 6)
    (fun j v x => interior q.shape (length q) v ∧ bad s q H j v x) hbase htest A
  norm_num only [Nat.cast_ofNat] at hu
  have hfac : (6:ℝ≥0∞)*ENNReal.ofReal (p/6) = ENNReal.ofReal p := by
    rw [←ENNReal.ofReal_ofNat 6, ←ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6)]
    congr 1
    ring
  calc
    _ = slab q {x | ∀ v ∈ A, ∃ j, interior q.shape (length q) v ∧ bad s q H j v x} := by
      congr 1
      ext x
      simp only [mem_setOf_eq, not_certificate]
      exact ⟨fun hx v hv => (hx v hv).imp (fun j hj => ⟨hA v hv, hj⟩),
        fun hx v hv => (hx v hv).imp (fun _ hj => hj.2)⟩
    _ ≤ _ := hu.trans (by rw [hfac, ENNReal.ofReal_pow hp.le])

end SFLean.Full.Contrib.SUPC
