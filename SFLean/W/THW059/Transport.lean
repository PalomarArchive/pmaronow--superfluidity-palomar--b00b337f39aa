module

public import SFLean.Full.Thermal.Spatial.Filling

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW059
open Thermal.Energy Thermal.Spatial

theorem spectral_support_of_positionLaw {g : Geometry} {n : ℕ}
    (ρ : State g n) (Q : Config n → Prop)
    (hQ : ∀ᵐ X ∂positionLaw ρ, Q X) (i : ℕ) (hi : 0 < ρ.weight i) :
    ∀ᵐ X ∂configLaw g n, (ρ.vector i).1 X ≠ 0 → Q X := by
  have hd : AEMeasurable
      (fun X => ∑' j, ENNReal.ofReal (ρ.weight j * ‖(ρ.vector j).1 X‖ ^ 2))
      (configLaw g n) := by
    apply AEMeasurable.tsum
    intro j
    exact (aemeasurable_const.mul
      ((Lp.aestronglyMeasurable (ρ.vector j).1).norm.aemeasurable.pow_const 2)).ennreal_ofReal
  have hp := (ae_withDensity_iff' hd).mp hQ
  filter_upwards [hp] with X hX hne
  apply hX
  apply ne_of_gt
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum i)
  exact ENNReal.ofReal_pos.mpr (mul_pos hi (pow_pos (norm_pos_iff.mpr hne) 2))

theorem spectral_filling_transport {g : Geometry} {n k : ℕ} {r E : ℝ}
    (ρ : State g n) (v : ℕ → Jet g (n+k))
    (hρ : stateValid r univ ρ) (hk : finiteKinetic ρ) (he : finiteEntropy ρ)
    (hv : ∀ i, 0 < ρ.weight i →
      v i ∈ formDomain g r (n+k) univ true ∧ ‖(v i).1‖ = 1)
    (ho : ∀ i j, 0 < ρ.weight i → 0 < ρ.weight j → i ≠ j →
      inner ℂ (v i).1 (v j).1 = 0)
    (hE : ∀ i, 0 < ρ.weight i → kinetic (v i) = kinetic (ρ.vector i) + E) :
    ∃ τ : State g (n+k), stateValid r univ τ ∧
      finiteKinetic τ ∧ finiteEntropy τ ∧ entropy τ = entropy ρ ∧
      stateKinetic τ = stateKinetic ρ + E := by
  let τ : State g (n+k) := ⟨ρ.weight, v⟩
  have hw : Summable ρ.weight := hρ.2.1.summable
  have hterms : (fun i => τ.weight i * kinetic (τ.vector i)) =
      fun i => ρ.weight i * kinetic (ρ.vector i) + ρ.weight i * E := by
    funext i
    change ρ.weight i * kinetic (v i) = _
    by_cases hi : 0 < ρ.weight i
    · rw [hE i hi, mul_add]
    · have hz : ρ.weight i = 0 := le_antisymm (le_of_not_gt hi) (hρ.1 i)
      simp [hz]
  have hsum : finiteKinetic τ := by
    unfold finiteKinetic
    rw [hterms]
    exact hk.add (hw.mul_right E)
  refine ⟨τ, ⟨hρ.1, hρ.2.1, hv, ho⟩, hsum, he, rfl, ?_⟩
  change (∑' i, τ.weight i * kinetic (τ.vector i)) = _
  rw [hterms, hk.tsum_add (hw.mul_right E), tsum_mul_right, hρ.2.1.tsum_eq]
  simp [stateKinetic]

end SFLean.Full.W.THW059
