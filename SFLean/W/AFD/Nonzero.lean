module

public import SFLean.W.AFD.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Thermal.Energy

theorem NonzeroSectorsStatement_holds : SFLean.Full.Contrib.AFD.NonzeroSectorsStatement := by
  classical
  intro p Ccut hreg hconstants hrms
  obtain ⟨hp, _, hcut, hsmall, w, hw, hbound, _⟩ := hreg
  have hr : 0 < radius p := div_pos hp.2.2.1 hp.2.2.2.2
  have hmass : (Ccut/4)*w.bound*(2*(p.N : ℝ))*(radius p)^3 ≤ 1/4 := by
    calc
      _ ≤ (Ccut/4)*(2/size p.geometry)*(2*(p.N : ℝ))*(radius p)^3 := by
        gcongr
      _ = Ccut*p.alpha^3/(density p)^2 := by
        dsimp [radius, density]
        field_simp
        ring
      _ ≤ _ := hsmall
  intro n hn
  induction n with
  | zero =>
    exact ⟨THW068.vacuumVector _, THW068.vacuumVector_domain _ _,
      THW068.vacuumVector_norm _⟩
  | succ n ih =>
    obtain ⟨u, hu, hnorm⟩ := ih (by omega)
    have hocc : ∀ᵐ X ∂configLaw p.geometry n,
        u.1 X ≠ 0 → (localOccupancy p.geometry (radius p) w X : ℝ) ≤ 2*(p.N : ℝ) := by
      apply Filter.Eventually.of_forall
      intro X _
      have hc := Finset.card_le_card (Finset.filter_subset
        (fun i => ∃ y ∈ tsupport w.value, distance p.geometry (X i) y ≤ 2*radius p)
          (Finset.univ : Finset (Fin n)))
      have hcn : localOccupancy p.geometry (radius p) w X ≤ n := by
        simpa only [localOccupancy, Finset.card_univ, Fintype.card_fin] using hc
      exact_mod_cast (show localOccupancy p.geometry (radius p) w X ≤ 2*p.N by omega)
    obtain ⟨v, hv, _, hvnorm, _⟩ := hconstants.2.2.2 p.geometry hp.1 (radius p) w n
      (2*p.N) u hr hw hmass (bosonicDomain_subset_labelled _ _ _ _ hu) hocc
    obtain ⟨z, hz, hzNorm, _⟩ := hrms p.geometry hp.1 (radius p) (n+1) v hv
    exact ⟨z, hz, hzNorm.trans (hvnorm.trans hnorm)⟩

end SFLean.Full.W.AFD
