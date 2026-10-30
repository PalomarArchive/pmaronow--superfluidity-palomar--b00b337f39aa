module

public import SFLean.W.DEDUP07.PhaseEnergy
public import SFLean.W.DEDUP07.Current

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP07
open SFLean.Full.Thermal.Energy

theorem FrameEnergyStatement_holds : SFLean.Full.Contrib.DEDUP.FrameEnergyStatement := by
  intro p j f w C Cins hreg hC hins hw hbound hcost hj hmax hCi hlat hplane
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hp := hreg.1
  have hr : 0 < radius p := div_pos hp.2.2.1 hp.2.2.2.2
  have hbudget := insertion_budget hp hC hbound hreg.2.2.2.1
  have hcost' := insertion_cost hp hreg.2.1 hC hbound hcost hCi
  intro W hW u hu k hk
  have hulabel := bosonicDomain_subset_labelled p.geometry (radius p) n univ hu
  have hocc : ∀ᵐ X ∂configLaw p.geometry n,
      u.1 X ≠ 0 → (localOccupancy p.geometry (radius p) w X : ℝ) ≤ 2*p.N := by
    apply Eventually.of_forall
    intro X _
    exact_mod_cast ((localOccupancy_le p.geometry (radius p) w X).trans
      (show n ≤ 2*p.N by omega))
  obtain ⟨v, hv, hrel, hnorm, hkin, hmarg, hsym⟩ :=
    hins (radius p) w n (2*p.N) u hr hw hbudget hulabel hocc
  have hcurrent := InsertionCurrentStatement_holds p.geometry hp.1
    (radius p) w n u v hr hw hulabel hv hrel
  obtain ⟨l, hl, hg, hfreq⟩ := hlat
  have hkbound := (hfreq k hk).1
  have hsingle : SFLean.Full.Fix2.THM1.LowModeLatticeStatementV2 p.geometry {k} := by
    refine ⟨l, hl, hg, ?_⟩
    intro q hq
    have he : q = k := Finset.mem_singleton.mp hq
    subst q
    exact hfreq k hk
  have hperiodic := planePhase_periodic (n := n) hsingle
  refine ⟨phaseJet p.geometry k v, phaseJet_mem_domain k hperiodic hv, ?_,
    phaseJet_oldSymmetric k (hsym (fun π => bosonic_scalar_symmetry hu π)),
    (phaseJet_norm p.geometry k v).trans hnorm, ?_⟩
  · apply Lp.ext
    have hformula := hplane n rfl k hk u.1
    simp only [Fin.cast_refl, Function.comp_id] at hformula
    filter_upwards [phaseMap_ae p.geometry k v.1, hrel, hformula] with Y h1 h2 h3
    change phaseMap p.geometry k v.1 Y = f.insertion k u.1 Y
    rw [h1, h2, h3]
    change planePhase k Y * (u.1 (Fin.tail Y) *
      (normalizedOrbital p.geometry (radius p) w (Fin.tail Y) (Y 0) : ℂ)) =
        u.1 (Fin.tail Y) *
          (normalizedOrbital p.geometry (radius p) w (Fin.tail Y) (Y 0) : ℂ) * planePhase k Y
    ring
  · have hfield := fieldEnergy_phaseJet_le k hW hcurrent hmarg
    rw [hnorm] at hfield
    have hb := mul_le_mul_of_nonneg_right hcost' (sq_nonneg ‖u.1‖)
    have hk' := mul_le_mul_of_nonneg_right hkbound (sq_nonneg ‖u.1‖)
    change fieldEnergy W (phaseJet p.geometry k v) ≤
      kinetic u - potential W u + (Cins*p.alpha+1)*‖u.1‖^2
    nlinarith

end SFLean.Full.W.DEDUP07
