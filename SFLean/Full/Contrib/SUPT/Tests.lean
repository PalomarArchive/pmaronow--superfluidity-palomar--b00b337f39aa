module

public import SFLean.Full.Contrib.SUPT.Residuals
public import OAI.Analysis.HardSphere.Allocation.CertificateSix

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.Contrib.SUPT
open SFLean.Full.Challenge.V2.Stiffness
open Paths

def testBound (s : SpatialData) (q : Job) (H p : ℝ) (j : Fin 6) : Prop :=
  ∀ A : Finset (Fin 3 → Fin q.K.val),
    slab q {x | ∀ v ∈ A, bad s q H j v x} ≤ ENNReal.ofReal (p^A.card)

def threshold (s : SpatialData) (q : Job) (H : ℝ) : SFLean.Full.Thermal.Slab.Trajectory → ℝ
  | .visitors => H*density q
  | .diameter => s.theta*density q
  | .irregular => 1

theorem not_certificate (s : SpatialData) (q : Job) (H : ℝ)
    (v : Fin 3 → Fin q.K.val) (x : ConfigurationPath q.N (length q)) :
    ¬Thermal.certificate (length q) (params s q H) v x ↔ ∃ j, bad s q H j v x := by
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
    (j : SFLean.Full.Thermal.Slab.Trajectory) (v : Fin 3 → Fin q.K.val)
    (x : ConfigurationPath q.N (length q))
    (h : bad s q H (SFLean.Full.Thermal.Slab.testIndex j) v x) :
    threshold s q H j ≤ (markedCount s q (SFLean.Full.Thermal.Slab.testEvent j) v x : ℝ) := by
  cases j with
  | visitors => simpa [threshold, SFLean.Full.Thermal.Slab.testEvent,
      SFLean.Full.Thermal.Slab.testIndex, bad, markedCount, pathEvent, Thermal.visitors] using h.le
  | diameter =>
      change s.theta*density q ≤ ((Thermal.longVisitors (length q)
        (Thermal.cellCenter (length q) v) x).card : ℝ)
      exact h
  | irregular =>
      have hh : ¬∀ i, Thermal.visits (length q) (Thermal.cellCenter (length q) v) i x →
          Thermal.regular (length q) (params s q 0) (particlePath q.N (length q) x i) := h
      push Not at hh
      obtain ⟨i, hv, hi⟩ := hh
      have hn : 0 < markedCount s q .irregular v x := Finset.card_pos.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hi⟩⟩
      change (1:ℝ) ≤ (markedCount s q .irregular v x : ℝ)
      exact_mod_cast hn

theorem double_count (s : SpatialData) (q : Job) (H : ℝ)
    (j : SFLean.Full.Thermal.Slab.Trajectory) (A : Finset (Fin 3 → Fin q.K.val))
    (x : ConfigurationPath q.N (length q))
    (hx : ∀ v ∈ A, bad s q H (SFLean.Full.Thermal.Slab.testIndex j) v x) :
    threshold s q H j*A.card ≤ statistic s q (SFLean.Full.Thermal.Slab.testEvent j) A x := by
  calc
    _ = ∑ _v ∈ A, threshold s q H j := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun v hv => bad_count s q H j v x (hx v hv)

/-- The finite assignment union, including the empty tested set. -/
theorem six_tests (s : SpatialData) (q : Job) (H p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (htests : ∀ j : Fin 6, testBound s q H ((p/6)^6) j) (A : Finset (Fin 3 → Fin q.K.val)) :
    slab q {x | ∀ v ∈ A, ¬Thermal.certificate (length q) (params s q H) v x} ≤
      ENNReal.ofReal (p^A.card) := by
  have hbase : ENNReal.ofReal (p/6) ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
  have htest (j : Fin 6) (B : Finset (Fin 3 → Fin q.K.val)) :
      slab q {x | ∀ v ∈ B, bad s q H j v x} ≤ ENNReal.ofReal (p/6)^(6*B.card) := by
    convert htests j B using 1
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), pow_mul]
  have hu := OAI.HardSphere.FreeVisits.finite_failure_union_finset
    (slab q) (by norm_num : 0 < 6) (bad s q H) hbase htest A
  norm_num only [Nat.cast_ofNat] at hu
  have hfac : (6:ℝ≥0∞)*ENNReal.ofReal (p/6) = ENNReal.ofReal p := by
    rw [←ENNReal.ofReal_ofNat 6, ←ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6)]
    congr 1
    ring
  calc
    _ = slab q {x | ∀ v ∈ A, ∃ j, bad s q H j v x} := by
      congr 1
      ext x
      simp only [mem_ofPred_eq, not_certificate]
    _ ≤ _ := hu.trans (by rw [hfac, ENNReal.ofReal_pow hp.le])

theorem endpoint_floor (s : SpatialData) (hs : GoodSpatial s) (c p : ℝ)
    (hc : 0 < c) (hp : 0 < p) :
    ∃ D0 : ℝ, 3 ≤ D0 ∧ ∀ D : ℝ, D0 ≤ D →
      Real.exp (-c*D) ≤ p ∧ Real.exp (-c*s.theta*s.b*D^(2/3:ℝ)) ≤ p := by
  have hθ : 0 < s.theta := hs.1.1.2.2.2.1
  have hb : 0 < s.b := hs.1.1.2.2.2.2.2.1
  have hlin : Tendsto (fun D : ℝ => Real.exp (-c*D)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (by linarith : -c < 0)).mpr tendsto_id)
  have hcl : Tendsto (fun D : ℝ => Real.exp (-c*s.theta*s.b*D^(2/3:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg
      (by have h : 0 < c*s.theta*s.b := by positivity
          nlinarith : -c*s.theta*s.b < 0)).mpr (tendsto_rpow_atTop (by norm_num)))
  obtain ⟨D0, hD0⟩ := eventually_atTop.1
    (((tendsto_order.1 hlin).2 p hp).and ((tendsto_order.1 hcl).2 p hp))
  exact ⟨max 3 D0, le_max_left _ _, fun D hD =>
    ⟨(hD0 D ((le_max_right _ _).trans hD)).1.le,
      (hD0 D ((le_max_right _ _).trans hD)).2.le⟩⟩

theorem exp_card_bound {a p : ℝ} (_hp : 0 ≤ p) (ha : Real.exp a ≤ p) (n : ℕ) :
    ENNReal.ofReal (Real.exp (a*n)) ≤ ENNReal.ofReal (p^n) := by
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm a, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le ha n

end SFLean.Full.Contrib.SUPT
