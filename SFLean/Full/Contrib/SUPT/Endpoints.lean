module

public import SFLean.Full.Contrib.SUPT.Tests

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace SFLean.Full.Contrib.SUPT
open SFLean.Full.Challenge.V2.Stiffness
open Paths

theorem eval_measurable (q : Job) (u : Time) :
    Measurable (fun x : ConfigurationPath q.N (length q) => x u) :=
  (continuous_eval_const u).measurable

theorem endpoint_tests (hmeas : ObservableMeasurabilityStatement) (s : SpatialData)
    (hs : GoodSpatial s) (hrates : SpatialRates s) (p : ℝ) (hp : 0 < p) :
    ∃ D0 : ℝ, 3 ≤ D0 ∧ ∀ q, InRange s D0 q →
      (slab q).map (fun x => x zeroTime) = equilibrium q →
      (slab q).map (fun x => x oneTime) = equilibrium q →
      ∀ H (j : Fin 6), j.val < 3 → testBound s q H p j := by
  obtain ⟨c, Ds, hc, hDs, hrate⟩ := hrates
  obtain ⟨Dn, hDn, hnum⟩ := endpoint_floor s hs c p hc hp
  refine ⟨max 3 (max Ds Dn), le_max_left _ _, ?_⟩
  intro q hq hzero hone H j hj A
  have hq3 := inRange_mono s (le_max_left _ _) q hq
  have hD := hq.2.2.2.2.2.1
  have hqS := inRange_mono s ((le_max_left Ds Dn).trans (le_max_right _ _)) q hq
  have hnumD := hnum (density q) ((le_max_right Ds Dn).trans ((le_max_right _ _).trans hD))
  obtain ⟨hlow, hclose⟩ := hrate q hqS A
  have hsets := (hmeas s hs q hq3).1 A
  have hlow0 : slab q {x | ∀ v ∈ A, low s q v (x zeroTime)} =
      equilibrium q {X | ∀ v ∈ A, low s q v X} := by
    rw [←hzero, Measure.map_apply (eval_measurable q zeroTime) hsets.1]
    rfl
  have hclose0 : slab q {x | ∀ v ∈ A, close s q v (x zeroTime)} =
      equilibrium q {X | ∀ v ∈ A, close s q v X} := by
    rw [←hzero, Measure.map_apply (eval_measurable q zeroTime) hsets.2]
    rfl
  have hclose1 : slab q {x | ∀ v ∈ A, close s q v (x oneTime)} =
      equilibrium q {X | ∀ v ∈ A, close s q v X} := by
    rw [←hone, Measure.map_apply (eval_measurable q oneTime) hsets.2]
    rfl
  fin_cases j
  · change slab q {x | ∀ v ∈ A, low s q v (x zeroTime)} ≤ _
    rw [hlow0]
    exact hlow.trans (exp_card_bound hp.le hnumD.1 _)
  · change slab q {x | ∀ v ∈ A, close s q v (x zeroTime)} ≤ _
    rw [hclose0]
    exact hclose.trans (exp_card_bound hp.le hnumD.2 _)
  · change slab q {x | ∀ v ∈ A, close s q v (x oneTime)} ≤ _
    rw [hclose1]
    exact hclose.trans (exp_card_bound hp.le hnumD.2 _)
  all_goals norm_num at hj

end SFLean.Full.Contrib.SUPT
