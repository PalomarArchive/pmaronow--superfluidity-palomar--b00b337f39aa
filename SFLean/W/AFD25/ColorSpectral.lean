module

public import SFLean.W.AFD25.SectorMass
public import SFLean.W.AFD25.GramSpectral
public import SFLean.W.THW008.Coordinates

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD25
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.AFD25

theorem normalizedSector_kernel {g : Geometry} {J : ℕ} {r : ℝ}
    {m : Masks} (σ : State g J) (hσ : stateValid r univ σ) (j : Fin (J+1))
    (hw : 0 < THW072.sectorWeight σ m j) (X Y : Config J) :
    gramKernel (normalizedSector σ m j hw) X Y =
      sectorKernel σ m j.val X Y / (THW072.sectorWeight σ m j : ℂ) := by
  have he (k : ℕ) : normalizedSector σ m j hw k X * star (normalizedSector σ m j hw k Y) =
      ((Nat.choose J j.val : ℂ) * (sectorFactor m j.val X : ℂ) *
        ((σ.weight k : ℂ) * (σ.vector k).1 X * star ((σ.vector k).1 Y)) *
          (sectorFactor m j.val Y : ℂ)) / (THW072.sectorWeight σ m j : ℂ) := by
    have hs : (Real.sqrt (σ.weight k / THW072.sectorWeight σ m j) : ℂ) ^ 2 =
        (σ.weight k : ℂ) / (THW072.sectorWeight σ m j : ℂ) := by
      exact_mod_cast Real.sq_sqrt (div_nonneg (hσ.1 k) hw.le)
    have hc : (Real.sqrt (Nat.choose J j.val) : ℂ) ^ 2 = (Nat.choose J j.val : ℂ) := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (Nat.choose J j.val) : (0 : ℝ) ≤ _)
    have hr (t : ℝ) : star (t : ℂ) = (t : ℂ) := by
      simp only [Complex.star_def, Complex.conj_ofReal]
    simp only [normalizedSector, star_mul, hr]
    calc
      _ = (Real.sqrt (σ.weight k / THW072.sectorWeight σ m j) : ℂ) ^ 2 *
          (Real.sqrt (Nat.choose J j.val) : ℂ) ^ 2 * (sectorFactor m j.val X : ℂ) *
          (σ.vector k).1 X * star ((σ.vector k).1 Y) * (sectorFactor m j.val Y : ℂ) := by ring
      _ = _ := by rw [hs, hc]; ring
  unfold gramKernel
  simp_rw [he]
  rw [tsum_div_const, tsum_mul_right, tsum_mul_left]
  rfl

theorem coordinateSectorState (hexp : CoordinateGramExpansionStatement)
    (hsep : GramKernelSeparationStatement) (hspec : DensitySpectralizationStatement)
    {g : Geometry} {J a b : ℕ} {r : ℝ} {O : Set Point} {m : Masks}
    (σ : State g J) (hσ : stateValid r univ σ) (hm : masksValid g O m)
    (j : Fin (J+1)) (hw : 0 < THW072.sectorWeight σ m j)
    (F : Config a × Config b → Config J)
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J)) :
    ∃ ρ : State g a, spectralStateValid ρ ∧
      ∀ᵐ X ∂configLaw g a, ∀ᵐ Y ∂configLaw g a,
        Integrable (fun Z => sectorKernel σ m j.val (F (X, Z)) (F (Y, Z))) (configLaw g b) ∧
        stateKernel ρ X Y = (∫ Z, sectorKernel σ m j.val (F (X, Z)) (F (Y, Z))
          ∂configLaw g b) / (THW072.sectorWeight σ m j : ℂ) := by
  obtain ⟨ρ, hρ, hk⟩ := coordinateTraceState hexp hsep hspec F hF
    (normalizedSector σ m j hw) (normalizedSector_memLp σ hm j hw)
    (normalizedSector_hasSum σ hσ hm j hw)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hk] with X hX
  filter_upwards [hX] with Y hY
  simp_rw [normalizedSector_kernel σ hσ j hw] at hY
  refine ⟨?_, ?_⟩
  · have hz : (THW072.sectorWeight σ m j : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hw
    convert hY.1.mul_const (THW072.sectorWeight σ m j : ℂ) using 1
    ext Z
    exact (div_mul_cancel₀ _ hz).symm
  · simpa only [integral_div] using hY.2

theorem ColorSpectralStatement_of_residuals
    (hexp : CoordinateGramExpansionStatement) (hsep : GramKernelSeparationStatement) :
    SFLean.Full.Contrib.AFD.ColorSpectralStatement := by
  intro _ hspec q _ J O m σ _ hm hσ _
  have hinside (j : Fin (J+1)) : ∃ ρ : State (SFLean.Full.Contrib.AFD.energy q).geometry j.val,
      0 < THW072.sectorWeight σ m j → spectralStateValid ρ ∧
      ∀ᵐ X ∂configLaw (SFLean.Full.Contrib.AFD.energy q).geometry j.val,
      ∀ᵐ Y ∂configLaw (SFLean.Full.Contrib.AFD.energy q).geometry j.val,
        Integrable (fun Z => sectorKernel σ m j.val
          (joinConfig (Nat.le_of_lt_succ j.isLt) X Z)
          (joinConfig (Nat.le_of_lt_succ j.isLt) Y Z))
            (configLaw (SFLean.Full.Contrib.AFD.energy q).geometry (J-j.val)) ∧
        stateKernel ρ X Y = (∫ Z, sectorKernel σ m j.val
          (joinConfig (Nat.le_of_lt_succ j.isLt) X Z)
          (joinConfig (Nat.le_of_lt_succ j.isLt) Y Z)
            ∂configLaw (SFLean.Full.Contrib.AFD.energy q).geometry (J-j.val)) /
              (THW072.sectorWeight σ m j : ℂ) := by
    by_cases hw : 0 < THW072.sectorWeight σ m j
    · obtain ⟨ρ, hρ, hk⟩ := coordinateSectorState hexp hsep hspec σ hσ hm j hw
        (fun Z => joinConfig (Nat.le_of_lt_succ j.isLt) Z.1 Z.2)
        (THW008.joinConfig_measurePreserving _ (Nat.le_of_lt_succ j.isLt))
      exact ⟨ρ, fun _ => ⟨hρ, hk⟩⟩
    · exact ⟨⟨0, 0⟩, fun h => (hw h).elim⟩
  have houtside (j : Fin (J+1)) : ∃ ρ : State (SFLean.Full.Contrib.AFD.energy q).geometry (J-j.val),
      0 < THW072.sectorWeight σ m j → spectralStateValid ρ ∧
      ∀ᵐ X ∂configLaw (SFLean.Full.Contrib.AFD.energy q).geometry (J-j.val),
      ∀ᵐ Y ∂configLaw (SFLean.Full.Contrib.AFD.energy q).geometry (J-j.val),
        Integrable (fun Z => sectorKernel σ m j.val
          (joinConfig (Nat.le_of_lt_succ j.isLt) Z X)
          (joinConfig (Nat.le_of_lt_succ j.isLt) Z Y))
            (configLaw (SFLean.Full.Contrib.AFD.energy q).geometry j.val) ∧
        stateKernel ρ X Y = (∫ Z, sectorKernel σ m j.val
          (joinConfig (Nat.le_of_lt_succ j.isLt) Z X)
          (joinConfig (Nat.le_of_lt_succ j.isLt) Z Y)
            ∂configLaw (SFLean.Full.Contrib.AFD.energy q).geometry j.val) /
              (THW072.sectorWeight σ m j : ℂ) := by
    by_cases hw : 0 < THW072.sectorWeight σ m j
    · have : SigmaFinite (configLaw (SFLean.Full.Contrib.AFD.energy q).geometry j.val) :=
        THW008.configLaw_sigmaFinite _ _
      have : SigmaFinite (configLaw (SFLean.Full.Contrib.AFD.energy q).geometry (J-j.val)) :=
        THW008.configLaw_sigmaFinite _ _
      obtain ⟨ρ, hρ, hk⟩ := coordinateSectorState hexp hsep hspec σ hσ hm j hw
        (fun Z => joinConfig (Nat.le_of_lt_succ j.isLt) Z.2 Z.1)
        ((THW008.joinConfig_measurePreserving _ (Nat.le_of_lt_succ j.isLt)).comp
          Measure.measurePreserving_swap)
      exact ⟨ρ, fun _ => ⟨hρ, hk⟩⟩
    · exact ⟨⟨0, 0⟩, fun h => (hw h).elim⟩
  choose ρ hρ using hinside
  choose τ hτ using houtside
  let l : LocalizationData (SFLean.Full.Contrib.AFD.energy q).geometry J :=
    ⟨THW072.sectorWeight σ m, ρ, τ⟩
  refine ⟨l, ⟨fun _ => rfl, ?_⟩, THW072.sectorWeight_nonneg σ m,
    sectorWeight_sum σ hσ hm, ?_⟩
  · intro j hj
    exact ⟨(hρ j hj).2, (hτ j hj).2⟩
  · intro j hj
    exact ⟨(hρ j hj).1, (hτ j hj).1⟩

end SFLean.Full.W.AFD25
