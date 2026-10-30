module

public import SFLean.Full.Contrib.CRM.Insertion
public import SFLean.W.THW022.Counterexample
public import SFLean.W.THW039.Domain

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace SFLean.Full.W.CRM21

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CRM (InsertionAt)

theorem localOccupancy_le_particles {j : ℕ} (g : Geometry) (r : ℝ)
    (w : Orbital) (X : Config j) : localOccupancy g r w X ≤ j := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin j)

theorem insertion_budget_identity (p : Parameters) (hp : parametersValid p) (C : ℝ) :
    C * (2 / size p.geometry) * (2 * (p.N : ℝ)) * radius p ^ 3 =
      (4 * C) * p.alpha ^ 3 / density p ^ 2 := by
  have hV : size p.geometry ≠ 0 := ne_of_gt hp.1.2
  have hN : (p.N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hp.2.1)
  simp only [radius, density]
  field_simp [hV, hN]
  ring

theorem NonzeroSectorsStatement_holds :
    SFLean.Full.Contrib.CRM.NonzeroSectorsStatement := by
  intro p hp _ha C hC hIns hsmall horb
  obtain ⟨w, hw, hbound, _hcost⟩ := horb
  have hr : 0 < radius p := div_pos hp.2.2.1 hp.2.2.2.2
  have hC0 : 0 ≤ C := by linarith
  have hbudget : C * w.bound * (2 * (p.N : ℝ)) * radius p ^ 3 ≤ 1/4 := by
    calc
      C * w.bound * (2 * (p.N : ℝ)) * radius p ^ 3 ≤
          C * (2 / size p.geometry) * (2 * (p.N : ℝ)) * radius p ^ 3 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound hC0)
            (by positivity)) (pow_nonneg hr.le 3)
      _ = (4 * C) * p.alpha ^ 3 / density p ^ 2 := insertion_budget_identity p hp C
      _ ≤ 1/4 := hsmall
  intro j
  induction j with
  | zero =>
      intro _
      exact SFLean.Full.W.THW022.nonzeroSector_vacuum p.geometry (radius p)
  | succ j ih =>
      intro hj
      obtain ⟨u, hu, hn⟩ := ih (by omega)
      have hocc : ∀ᵐ X ∂configLaw p.geometry j,
          u.1 X ≠ 0 → (localOccupancy p.geometry (radius p) w X : ℝ) ≤
            2 * (p.N : ℝ) := by
        apply Filter.Eventually.of_forall
        intro X _
        exact_mod_cast (localOccupancy_le_particles p.geometry (radius p) w X).trans
          (show j ≤ 2 * p.N by omega)
      obtain ⟨v, hv, _hrel, hvn, _⟩ := hIns (radius p) w j (2 * p.N) u hr hw
        hbudget (bosonicDomain_subset_labelled p.geometry (radius p) j univ hu) hocc
      obtain ⟨s, hs, hsn, _⟩ := SFLean.Full.W.THW039.RmsSymmetrizationStatement_holds
        p.geometry hp.1 (radius p) (j+1) v hv
      exact ⟨s, hs, hsn.trans (hvn.trans hn)⟩

end SFLean.Full.W.CRM21
