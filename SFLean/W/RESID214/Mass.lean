module

public import SFLean.W.RESID214.Sandwich

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped BigOperators ENNReal Topology ComplexOrder

namespace SFLean.Full.W.RESID214
open SFLean.Full.Entropy SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.ACAL43

theorem position_cell_mass {g : Geometry} {j : ℕ} (σ : State g j)
    (hw : ∀ n, 0 ≤ σ.weight n) (E : Set (Config j)) (hE : MeasurableSet E) :
    (positionLaw σ) E = ∑' n, ENNReal.ofReal
      (σ.weight n * ‖cellRestriction E hE (σ.vector n).1‖ ^ 2) := by
  let q : Config j → ℝ := E.indicator (fun _ => 1)
  have hqm : Measurable q := measurable_const.indicator hE
  have hq : MemLp (fun X => (q X : ℂ)) ∞ (configLaw g j) := by
    convert (memLp_top_const (1 : ℂ) (μ := configLaw g j)).indicator hE using 1
    ext X
    by_cases hX : X ∈ E <;> simp [q, hX]
  have hm := SFLean.Full.W.ACAL06.multiplier_weighted_mass σ hw q hqm hq
  have he : ((positionLaw σ).withDensity
      (fun X => ENNReal.ofReal (q X ^ 2))) univ = positionLaw σ E := by
    have hi := SFLean.Full.W.ACAL06.weighted_mass_indicator (positionLaw σ)
      (fun _ => 1) hE
    simp only [one_pow, ENNReal.ofReal_one] at hi
    change ((positionLaw σ).withDensity
      (fun X => ENNReal.ofReal (q X ^ 2))) univ = ((positionLaw σ).withDensity 1) E at hi
    simpa only [withDensity_one] using hi
  rw [he] at hm
  rw [hm]
  apply tsum_congr
  intro n
  congr 3
  congr 1
  apply Lp.ext
  filter_upwards [SFLean.Full.W.THW007.multiplier_ae _ hq (σ.vector n).1,
    cellRestriction_ae E hE (σ.vector n).1] with X h1 h2
  rw [h1, h2]
  by_cases hX : X ∈ E <;> simp [q, hX]

theorem cellSandwich_trace {g : Geometry} {j : ℕ} (σ : State g j)
    (hv : Orthonormal ℂ (fun n => (σ.vector n).1))
    (hw : ∀ n, 0 ≤ σ.weight n) (hs : HasSum σ.weight 1)
    (E : Set (Config j)) (hE : MeasurableSet E) :
    positiveTrace (coordinateBasis ℕ)
      (cellSandwich (rootSynthesis hv σ.weight hw hs) E hE) = positionLaw σ E := by
  rw [position_cell_mass σ hw E hE]
  exact tsum_congr fun n => congrArg ENNReal.ofReal
    (cellSandwich_diagonal hv σ.weight hw hs E hE n)

theorem cellSandwich_hasSum {g : Geometry} {j : ℕ} (σ : State g j)
    (hv : Orthonormal ℂ (fun n => (σ.vector n).1))
    (hw : ∀ n, 0 ≤ σ.weight n) (hs : HasSum σ.weight 1)
    (E : Set (Config j)) (hE : MeasurableSet E) (hfin : positionLaw σ E ≠ ⊤) :
    HasSum (SFLean.Full.Entropy.diagonal (coordinateBasis ℕ)
      (cellSandwich (rootSynthesis hv σ.weight hw hs) E hE)) (positionLaw σ E).toReal := by
  have ht := cellSandwich_trace σ hv hw hs E hE
  rw [← ht]
  exact SFLean.Full.W.ENW025.hasSum_of_positiveTrace _ (cellSandwich_positive _ E hE)
    (ht ▸ hfin)

end SFLean.Full.W.RESID214
