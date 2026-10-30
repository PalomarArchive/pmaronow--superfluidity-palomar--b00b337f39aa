module

public import SFLean.Full.Contrib.ACAL43.Dictionary
public import SFLean.W.THW024.GibbsAdapter
public import SFLean.W.ENW006.GibbsRelative

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SFLean.Full.W.ACAL43
open SFLean.Full.Entropy
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.ACAL43

theorem zero_boundedField : boundedField (fun _ : Point => 0) :=
  ⟨measurable_const, 0, le_rfl, by simp⟩

theorem certified_gibbs_pair (p : Parameters) (d : ThermalData p.geometry)
    (hp : parametersValid p)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d) (i j : ℕ) :
    statePair (gibbs p d p.N (fun _ => 0))
      (d.eigenjet p.N (fun _ => 0) i).1 (d.eigenjet p.N (fun _ => 0) j).1 =
      ((gibbs p d p.N (fun _ => 0)).weight j : ℂ) *
        inner ℂ (d.eigenjet p.N (fun _ => 0) i).1
          (d.eigenjet p.N (fun _ => 0) j).1 := by
  have hv := (hd.1 p.N hp.2.1 hd.2.2.2.2 (fun _ => 0) zero_boundedField).2.2.1
  change (∑' l, ((gibbs p d p.N (fun _ => 0)).weight l : ℂ) *
    inner ℂ (d.eigenjet p.N (fun _ => 0) i).1
      (d.eigenjet p.N (fun _ => 0) l).1 *
    inner ℂ (d.eigenjet p.N (fun _ => 0) l).1
      (d.eigenjet p.N (fun _ => 0) j).1) = _
  rw [tsum_eq_single j]
  · simp [inner_self_eq_norm_sq_to_K, hv.norm_eq_one]
  · intro l hlj
    simp [hv.inner_eq_zero hlj]

theorem certified_gibbs_weight (p : Parameters) (d : ThermalData p.geometry)
    (hp : parametersValid p)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d) (j : ℕ) :
    (gibbs p d p.N (fun _ => 0)).weight j =
      Real.exp (-p.T⁻¹ * (spectralLevel p.geometry (radius p) p.N (fun _ => 0) j).toReal) /
        SFLean.Full.Entropy.partition
          (fun k => (spectralLevel p.geometry (radius p) p.N (fun _ => 0) k).toReal)
          p.T⁻¹ := by
  have hf := (hd.1 p.N hp.2.1 hd.2.2.2.2 (fun _ => 0) zero_boundedField).1
  simp only [gibbs, ite_eq_right hp.2.1.ne']
  rw [
    SFLean.Full.W.THW024.heatWeight_of_finite (hf j).2 (hf j).1,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,
    SFLean.Full.W.THW024.partition_toReal_eq_entropy_partition hp.2.1.ne' hf]
  congr 2
  rw [div_eq_mul_inv]
  ring

theorem basis_inner_ext {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (a : HilbertBasis ℕ ℂ H) {x y : H}
    (h : ∀ i, inner ℂ (a i) x = inner ℂ (a i) y) : x = y := by
  apply a.repr.injective
  ext i
  simpa only [a.repr_apply_apply] using h i

theorem represented_gibbs_spectrum (p : Parameters) (d : ThermalData p.geometry)
    (hp : parametersValid p)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    (τ : State p.geometry p.N) (r : RelativePair (Hilbert ℕ))
    (hb : r.secondBasis = coordinateBasis ℕ) (hr : CoordinatePairRepresents p d τ r) :
    GibbsSpectrum r.secondBasis
      (fun j => (spectralLevel p.geometry (radius p) p.N (fun _ => 0) j).toReal)
      p.T⁻¹ r.second := by
  have hv := (hd.1 p.N hp.2.1 hd.2.2.2.2 (fun _ => 0) zero_boundedField).2.2.1
  rw [hb]
  intro j
  apply basis_inner_ext (coordinateBasis ℕ)
  intro i
  rw [hr.2, certified_gibbs_pair p d hp hd,
    certified_gibbs_weight p d hp hd, inner_smul_right]
  congr 1
  rw [orthonormal_iff_ite.mp hv, orthonormal_iff_ite.mp (coordinateBasis ℕ).orthonormal]

theorem represented_gibbs_gap (htherm : CoordinateThermodynamicsStatement)
    (p : Parameters) (d : ThermalData p.geometry) (hp : parametersValid p)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    (τ : State p.geometry p.N) (hτ : stateValid (radius p) univ τ)
    (hk : finiteKinetic τ) (hs : finiteEntropy τ)
    (r : RelativePair (Hilbert ℕ)) (hr : r.Valid (coordinateBasis ℕ))
    (hb : r.secondBasis = coordinateBasis ℕ) (hrep : CoordinatePairRepresents p d τ r) :
    r.value = ENNReal.ofReal
      ((functional p (fun _ => 0) τ - freeEnergy p p.N (fun _ => 0)) / p.T) := by
  obtain ⟨hS, hSent, hE, hEn⟩ := htherm p d hp hd τ hτ hk hs r hr hrep
  have hf := (hd.1 p.N hp.2.1 hd.2.2.2.2 (fun _ => 0) zero_boundedField).1
  have hZ := (hd.2.2.1 p.N hd.2.2.2.2 (fun _ => 0) zero_boundedField).1
  have hh := SFLean.Full.W.THW024.spectral_heat_summable hp.2.1.ne' hZ hf
  have hg := represented_gibbs_spectrum p d hp hd τ r hb hrep
  have hE' : FiniteEnergy r.secondBasis
      (fun j => (spectralLevel p.geometry (radius p) p.N (fun _ => 0) j).toReal)
      r.first := by simpa only [hb] using hE
  rw [SFLean.Full.W.ENW006.GibbsRelativeIdentityStatement_holds
    (coordinateBasis ℕ) r _ _ hr (inv_pos.mpr hp.2.2.2.1) hh hg hS hE', hb, hEn, hSent]
  rw [← SFLean.Full.W.THW024.partition_toReal_eq_entropy_partition hp.2.1.ne' hf]
  congr 1
  simp only [functional, particleSum, Finset.sum_const_zero, expect, integral_zero,
    sub_zero, freeEnergy, ite_eq_left hZ]
  field_simp [hp.2.2.2.1.ne']
  ring

end SFLean.Full.W.ACAL43
