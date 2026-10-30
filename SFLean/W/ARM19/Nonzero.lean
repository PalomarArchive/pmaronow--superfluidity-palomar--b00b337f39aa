module

public import SFLean.Full.Contrib.ARM.Insertion
public import SFLean.W.THW022.Counterexample
public import SFLean.W.THW039.Domain

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.ARM19

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.ARM
open SFLean.Full.Contrib.SUPT

theorem insertion_budget (q : Job) (hp : parametersValid (energyParameters q))
    (C : ℝ) (hC : 1 ≤ C)
    (hsmall : (4*C)*q.alpha^3/(SFLean.Full.Contrib.SUPT.density q)^2 ≤ 1/4) :
    C * (SFLean.Full.W.THW051.torusOrbital (length q)).bound * (2*q.N) *
      (radius (energyParameters q))^3 ≤ 1/4 := by
  have hV : 0 < size (energyParameters q).geometry := hp.1.2
  have hN : (q.N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp.2.1)
  have ha : 0 < q.alpha := hp.2.2.1
  calc
    _ = (2*C)*q.alpha^3/(SFLean.Full.Contrib.SUPT.density q)^2 := by
      change C * (size (energyParameters q).geometry)⁻¹ * (2*q.N) *
        (radius (energyParameters q))^3 = _
      change C * (size (energyParameters q).geometry)⁻¹ * (2*q.N) *
        (radius (energyParameters q))^3 =
          (2*C)*(energyParameters q).alpha^3 /
            (SFLean.Full.Thermal.Energy.density (energyParameters q))^2
      dsimp only [radius, SFLean.Full.Thermal.Energy.density, energyParameters]
      field_simp [ne_of_gt hV, hN]
    _ ≤ (4*C)*q.alpha^3/(SFLean.Full.Contrib.SUPT.density q)^2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ha.le 3)) (sq_nonneg _)
    _ ≤ 1/4 := hsmall

theorem NonzeroSectorsStatement_holds : SFLean.Full.Contrib.ARM.NonzeroSectorsStatement := by
  classical
  intro q hp _ C hC hins hsmall
  have hr : 0 < radius (energyParameters q) := div_pos hp.2.2.1 hp.2.2.2.2
  have hmass := insertion_budget q hp C hC hsmall
  intro n hn
  change n ≤ 2*q.N at hn
  induction n with
  | zero =>
    exact SFLean.Full.W.THW022.nonzeroSector_vacuum _ _
  | succ n ih =>
    obtain ⟨u, hu, hnorm⟩ := ih (by omega)
    have hocc : ∀ᵐ X ∂configLaw (energyParameters q).geometry n,
        u.1 X ≠ 0 → (localOccupancy (energyParameters q).geometry
          (radius (energyParameters q))
          (SFLean.Full.W.THW051.torusOrbital (length q)) X : ℝ) ≤ 2*q.N := by
      apply Filter.Eventually.of_forall
      intro X _
      have hc := Finset.card_filter_le (Finset.univ : Finset (Fin n))
        (fun i => ∃ y ∈ tsupport (SFLean.Full.W.THW051.torusOrbital (length q)).value,
          distance (energyParameters q).geometry (X i) y ≤ 2*radius (energyParameters q))
      have hcn : localOccupancy (energyParameters q).geometry
          (radius (energyParameters q))
          (SFLean.Full.W.THW051.torusOrbital (length q)) X ≤ n := by
        simpa only [localOccupancy, Finset.card_univ, Fintype.card_fin] using hc
      exact_mod_cast (show localOccupancy (energyParameters q).geometry
        (radius (energyParameters q))
        (SFLean.Full.W.THW051.torusOrbital (length q)) X ≤ 2*q.N by omega)
    obtain ⟨v, hv, _, hvnorm, _⟩ := hins (length q) hp.1
      (radius (energyParameters q)) (SFLean.Full.W.THW051.torusOrbital (length q))
      n (2*q.N) u hr (SFLean.Full.W.THW051.torusOrbital_valid (length q))
      hmass (bosonicDomain_subset_labelled _ _ _ _ hu) hocc
    obtain ⟨z, hz, hzNorm, _⟩ := SFLean.Full.W.THW039.RmsSymmetrizationStatement_holds
      (energyParameters q).geometry hp.1 (radius (energyParameters q)) (n+1) v hv
    exact ⟨z, hz, hzNorm.trans (hvnorm.trans hnorm)⟩

end SFLean.Full.W.ARM19
