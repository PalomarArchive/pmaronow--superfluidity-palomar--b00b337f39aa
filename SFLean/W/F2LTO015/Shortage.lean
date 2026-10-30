module

public import SFLean.W.F2LTO015.Eligibility
public import SFLean.W.F2LTO015.Lists
public import SFLean.W.F2LTO015.FiniteSampling
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.W.F2LTO015
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem ConditionalShortageStatementV2_holds :
    SFLean.Full.Fix2.LTOR.ConditionalShortageStatementV2 := by
  classical
  intro huniform hhyper p hp H hH hu hsize s hs v hv a ha
  obtain ⟨hsource, huseful, hoccupancy⟩ := hu s hs v hv
  have hell : 0 < p.sc.ℓ := hp.1.2.1
  have hD : 0 < D p := by have := hp.2.2.2.1; linarith
  have hsub := source_subset_eligible p hp s hs v
  have hmarks := useful_subset_eligible p hp s hs v
  have hsourceE : ((sourceRows p s v).card : ℝ) ≤ (eligibleRows p s v).card := by
    exact_mod_cast Finset.card_le_card hsub
  have hEpos : (0:ℝ) < (eligibleRows p s v).card :=
    (div_pos (mul_pos hell hD) (by norm_num)).trans_le (hsource.trans hsourceE)
  have hEbound : ((eligibleRows p s v).card : ℝ) ≤ H*D p := by
    exact (show ((eligibleRows p s v).card : ℝ) ≤ occupancy p (initial p s) v by
      exact_mod_cast eligible_card_le_occupancy p s hs v).trans hoccupancy
  have hsizeE : p.m*p.M ≤ (eligibleRows p s v).card := by
    exact_mod_cast hsize.trans (hsource.trans hsourceE)
  have hM : p.M ≤ (eligibleRows p s v).card :=
    (Nat.le_mul_of_pos_left p.M hp.2.2.2.2.2.2.2.2.1).trans hsizeE
  have hqpos : 0 < qu p H := div_pos (mul_pos (by norm_num) hell)
    (mul_pos (by norm_num) hH)
  have hidentity : qu p H*(H*D p) = (9/10:ℝ)*(p.sc.ℓ*D p/2) := by
    unfold qu
    field_simp [hH.ne']
    ring
  have hfrac : qu p H*((eligibleRows p s v).card : ℝ) ≤
      ((usefulRowsV2 p s v).card : ℝ) := by
    calc
      _ ≤ qu p H*(H*D p) := mul_le_mul_of_nonneg_left hEbound hqpos.le
      _ = (9/10:ℝ)*(p.sc.ℓ*D p/2) := hidentity
      _ ≤ (9/10:ℝ)*(sourceRows p s v).card :=
        mul_le_mul_of_nonneg_left hsource (by norm_num)
      _ ≤ _ := by
        convert huseful using 1
        norm_num
  have hqle : qu p H ≤ 1 := by
    have hcard : ((usefulRowsV2 p s v).card : ℝ) ≤ (eligibleRows p s v).card := by
      exact_mod_cast Finset.card_le_card hmarks
    exact (mul_le_mul_iff_left₀ hEpos).mp (by nlinarith [hfrac])
  have (w : Cell p) : IsProbabilityMeasure (listLaw p s w) := listLaw_probability p s w
  have hshort := finite_sampling_shortage hhyper (listLaw p s v) (eligibleRows p s v)
    (usefulRowsV2 p s v) hmarks (block p a) (by intro A hA; trivial) p.M hM
    (qu p H) ⟨hqpos, hqle⟩ hfrac (block_ae_spec p s v hsizeE a ha)
    (fun U hU hcard => huniform p hp s v hsizeE a ha U hU hcard)
  have heval := (measurePreserving_eval (listLaw p s) v).map_eq
  rw [← heval, Measure.map_apply (measurable_pi_apply v) (by trivial)] at hshort
  exact hshort

end SFLean.Full.W.F2LTO015
