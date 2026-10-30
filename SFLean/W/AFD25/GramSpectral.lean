module

public import SFLean.Full.Contrib.AFD25.KernelStatements
public import SFLean.W.THW072.DensityOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD25
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.AFD25

def densityVectors {g : Geometry} {j : ℕ} (σ : State g j) (k : ℕ) : Scalar g j :=
  (Real.sqrt (σ.weight k) : ℂ) • (σ.vector k).1

theorem densityVectors_norm {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) (k : ℕ) : ‖densityVectors σ k‖ ^ 2 = σ.weight k := by
  by_cases hk : 0 < σ.weight k
  · simp only [densityVectors, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (hσ.1 k), hσ.2.2.1 k hk, mul_one]
  · have hz : σ.weight k = 0 := le_antisymm (le_of_not_gt hk) (hσ.1 k)
    simp [densityVectors, hz]

theorem densityVectors_hasSum {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) : HasSum (fun k => ‖densityVectors σ k‖ ^ 2) 1 := by
  simpa only [densityVectors_norm hσ] using hσ.2.1

theorem densityVectors_pair {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) (u z : Scalar g j) :
    (∑' k, inner ℂ u (densityVectors σ k) * inner ℂ (densityVectors σ k) z) =
      statePair σ u z := by
  apply tsum_congr
  intro k
  simp only [densityVectors, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hs : (Real.sqrt (σ.weight k) : ℂ) ^ 2 = (σ.weight k : ℂ) := by
    exact_mod_cast Real.sq_sqrt (hσ.1 k)
  calc
    _ = (Real.sqrt (σ.weight k) : ℂ) ^ 2 *
        inner ℂ u (σ.vector k).1 * inner ℂ (σ.vector k).1 z := by ring
    _ = _ := by rw [hs]

theorem densityVectors_kernel {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) :
    ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      gramKernel (fun k => densityVectors σ k) X Y = stateKernel σ X Y := by
  have hc : ∀ᵐ X ∂configLaw g j, ∀ k,
      densityVectors σ k X = (Real.sqrt (σ.weight k) : ℂ) * (σ.vector k).1 X := by
    apply ae_all_iff.mpr
    intro k
    filter_upwards [Lp.coeFn_smul (Real.sqrt (σ.weight k) : ℂ) (σ.vector k).1] with X hX
    simpa only [densityVectors, Pi.smul_apply, smul_eq_mul] using hX
  filter_upwards [hc] with X hX
  filter_upwards [hc] with Y hY
  apply tsum_congr
  intro k
  change densityVectors σ k X * star (densityVectors σ k Y) = _
  rw [hX k, hY k, star_mul]
  have hr (t : ℝ) : star (t : ℂ) = (t : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal]
  rw [hr]
  have hs : (Real.sqrt (σ.weight k) : ℂ) ^ 2 = (σ.weight k : ℂ) := by
    exact_mod_cast Real.sq_sqrt (hσ.1 k)
  calc
    _ = (Real.sqrt (σ.weight k) : ℂ) ^ 2 * (σ.vector k).1 X *
        star ((σ.vector k).1 Y) := by ring
    _ = _ := by rw [hs]

theorem gramSpectralization (hsep : GramKernelSeparationStatement)
    (hspec : DensitySpectralizationStatement) {g : Geometry} {j : ℕ}
    (v : ℕ → Scalar g j) (hv : HasSum (fun k => ‖v k‖ ^ 2) 1) :
    ∃ σ : State g j, spectralStateValid σ ∧
      ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
        stateKernel σ X Y = gramKernel (fun k => v k) X Y := by
  obtain ⟨A, hA⟩ := THW072.operator_of_vectors v hv
  obtain ⟨σ, hσ, hpair⟩ := hspec g j A
  have he : ∀ u z : Scalar g j,
      (∑' k, inner ℂ u (v k) * inner ℂ (v k) z) =
        ∑' k, inner ℂ u (densityVectors σ k) * inner ℂ (densityVectors σ k) z := by
    intro u z
    rw [densityVectors_pair hσ, hpair, hA]
  have hk := hsep g j v (densityVectors σ) hv (densityVectors_hasSum hσ) he
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hk, densityVectors_kernel hσ] with X hX hY
  filter_upwards [hX, hY] with Y hX hY
  exact hY.symm.trans hX.symm

theorem coordinateTraceState (hexp : CoordinateGramExpansionStatement)
    (hsep : GramKernelSeparationStatement) (hspec : DensitySpectralizationStatement)
    {g : Geometry} {J a b : ℕ} (F : Config a × Config b → Config J)
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (v : ℕ → Config J → ℂ) (hv : ∀ k, MemLp (v k) 2 (configLaw g J))
    (hs : HasSum (fun k => ‖(hv k).toLp (v k)‖ ^ 2) 1) :
    ∃ σ : State g a, spectralStateValid σ ∧
      ∀ᵐ X ∂configLaw g a, ∀ᵐ Y ∂configLaw g a,
        Integrable (fun Z => gramKernel v (F (X, Z)) (F (Y, Z))) (configLaw g b) ∧
        stateKernel σ X Y = ∫ Z, gramKernel v (F (X, Z)) (F (Y, Z)) ∂configLaw g b := by
  obtain ⟨w, hw, hk⟩ := hexp g J a b F hF v hv hs
  obtain ⟨σ, hσ, hker⟩ := gramSpectralization hsep hspec w hw
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hk, hker] with X hX hY
  filter_upwards [hX, hY] with Y hX hY
  exact ⟨hX.1, hY.trans hX.2⟩

end SFLean.Full.W.AFD25
