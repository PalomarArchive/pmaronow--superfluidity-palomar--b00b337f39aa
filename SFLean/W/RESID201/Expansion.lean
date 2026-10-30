module

public import SFLean.W.RESID201.HeatAction

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID201
open SFLean.Full.Contrib SFLean.Full.Contrib.ACAL SFLean.Full.Contrib.ACAL02
open SFLean.Full.Challenge.V2.Stiffness
open SFLean.Full.Thermal.Energy

theorem native_heatWeight_half_square (T : SFLean.Full.Operators.Temperature)
    (e : EReal) (hbot : e ≠ ⊥) (htop : e ≠ ⊤) :
    heatWeight T.val e = ENNReal.ofReal
      (Real.exp (-(SFLean.Full.Defs.Paths.halfDuration (betaOf T)).val * e.toReal) ^ 2) := by
  rw [heatWeight, ite_eq_right htop, ite_eq_right hbot,
    pow_two, ← Real.exp_add]
  congr 2
  change -e.toReal / T.val = -(T.val⁻¹ / 2) * e.toReal + -(T.val⁻¹ / 2) * e.toReal
  ring

theorem nativeKernelRow_coefficients (q : SUPT.Job)
    (hp : parametersValid (energyParameters q))
    (d : ThermalData (energyParameters q).geometry)
    (hd : MinmaxBasisStatement (energyParameters q) d)
    (hn : nonzeroSector (energyParameters q).geometry (radius (energyParameters q)) q.N)
    (e : HilbertBasis ℕ ℂ (nativeCarrier q))
    (hb : ∀ k, (e k).val = (d.eigenjet q.N (fun _ => 0) k).1)
    (t : Paths.Duration) (k : ℕ) :
    ∀ᵐ X ∂configLaw (energyParameters q).geometry q.N,
      inner ℂ (carrierKernelRow q hp t X) (e k) =
        (Real.exp (-t.val * (spectralLevel (energyParameters q).geometry
          (radius (energyParameters q)) q.N (fun _ => 0) k).toReal) : ℂ) *
            (d.eigenjet q.N (fun _ => 0) k).1 X := by
  have hs := hd q.N hp.2.1 hn (fun _ => 0) zeroField_bounded
  have hact := nativeKernel_heat_action q hp t _ _ (hs.2.1 k)
    (native_eigenvalue_nonneg _ (hs.2.1 k) (hs.2.2.1.norm_eq_one k))
  filter_upwards [hact] with X hX
  change inner ℂ (nativeKernelRow q t X) (e k).val = _
  rw [hb k, (nativeKernelRow_pairing q t X _).2]
  exact hX

theorem native_halfKernel_expansion (q : SUPT.Job)
    (hp : parametersValid (energyParameters q))
    (d : ThermalData (energyParameters q).geometry)
    (hd : MinmaxBasisStatement (energyParameters q) d)
    (hn : nonzeroSector (energyParameters q).geometry (radius (energyParameters q)) q.N) :
    ∀ᵐ X ∂configLaw (energyParameters q).geometry q.N,
      (∫⁻ Y, Paths.symmetrizedKernel q.N (SUPT.length q)
        (q.alpha / SUPT.density q) (SFLean.Full.Defs.Paths.halfDuration (betaOf q.T))
        (projectConfiguration q X) Y ^ 2 ∂Paths.torusLebesgue q.N (SUPT.length q)) =
          nativeHeatDensity q d X := by
  obtain ⟨e, hb⟩ := native_basis_exists q hp d hd hn
  have hs := hd q.N hp.2.1 hn (fun _ => 0) zeroField_bounded
  have hc := ae_all_iff.mpr
    (nativeKernelRow_coefficients q hp d hd hn e hb
      (SFLean.Full.Defs.Paths.halfDuration (betaOf q.T)))
  filter_upwards [hc] with X hX
  rw [nativeKernelRow_parseval q hp _ e X]
  apply tsum_congr
  intro k
  rw [hX k, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [native_heatWeight_half_square q.T _ (hs.1 k).1 (hs.1 k).2]

theorem HalfKernelExpansionStatement_holds :
    SFLean.Full.Contrib.ACAL02.HalfKernelExpansionStatement := by
  intro _hdict _hFK _htrace q _hK hp d hd hn
  exact native_halfKernel_expansion q hp d hd hn

end SFLean.Full.W.RESID201
