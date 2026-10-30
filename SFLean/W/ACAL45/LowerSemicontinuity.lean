module

public import SFLean.W.ACAL45.KernelLimit
public import SFLean.W.ACAL45.SpectralPairs
public import SFLean.W.ACAL45.RelativeLimit
public import SFLean.Full.Contrib.ACAL45.Residuals
public import SFLean.W.THX005.GibbsVariation

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace SFLean.Full.W.ACAL45
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.ACAL45

theorem certified_freeEnergy_le_functional (p : Parameters) (d : ThermalData p.geometry)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    (σ : State p.geometry p.N) (hσ : stateValid (radius p) univ σ)
    (hK : finiteKinetic σ) (hS : finiteEntropy σ) :
    freeEnergy p p.N (fun _ => 0) ≤ functional p (fun _ => 0) σ := by
  have hW : boundedField (fun _ : Point => 0) := by
    refine ⟨measurable_const, 0, le_rfl, ?_⟩
    simp
  exact THX005.gibbsVariation_of_minmax p d hd.1 p.N (fun _ => 0) hW
    (hd.2.2.1 p.N hd.2.2.2.2 (fun _ => 0) hW).1 σ hσ hK hS (by
      convert integrable_zero (Config p.N) ℝ (positionLaw σ) using 1
      funext X
      exact Finset.sum_const_zero)

theorem CompanionLowerSemicontinuityStatement_of_residuals
    (htrace : KernelTraceConvergenceStatement)
    (hidentity : PhysicalGibbsRelativeIdentityStatement) :
    SFLean.Full.Contrib.ACAL.CompanionLowerSemicontinuityStatement := by
  intro p d hp hd _ G _ hpos τ F τs hτ hK hS hc hbound hFs hlim ε hε
  obtain ⟨a⟩ := certified_nat_hilbertBasis p d hp hd
  have hW : boundedField (fun _ : Point => 0) := by
    refine ⟨measurable_const, 0, le_rfl, ?_⟩
    simp
  have hg := (hd.2.2.1 p.N hd.2.2.2.2 (fun _ => 0) hW).2.1
  obtain ⟨s, hs, hsfirst, hssecond⟩ := state_relativePair_exists a τ
    (gibbs p d p.N (fun _ => 0)) (THW016.stateValid_spectral hτ)
    (THW016.stateValid_spectral hg)
  have hpair (n : ℕ) := state_relativePair_exists a (τs n)
    (gibbs p d p.N (fun _ => 0)) (THW016.stateValid_spectral (hFs n).2.2.1)
    (THW016.stateValid_spectral hg)
  choose r hr hrfirst hrsecond using hpair
  obtain ⟨M, hM⟩ := hbound
  have hkernels := companion_kernels_tendsto p d G τ F τs hpos
    (fun n => (hFs n).2.1) hc M hM
    (fun n => (hFs n).1) (fun n => (hFs n).2.2.2.2.2) hlim
  have ht := htrace p.geometry p.N a τ τs (THW016.stateValid_spectral hτ)
    (fun n => THW016.stateValid_spectral (hFs n).2.2.1) hkernels
  have hconv : SFLean.Full.Entropy.RelativePair.Converges a r s := by
    constructor
    · simpa only [hrfirst, hsfirst] using ht
    · simp only [hrsecond, hssecond]
      simp [SFLean.Full.Entropy.traceDistance, SFLean.Full.Entropy.positiveTrace,
        SFLean.Full.Entropy.diagonal]
  have hT : 0 < p.T := hp.2.2.2.1
  have hnonneg (n : ℕ) : 0 ≤
      (functional p (fun _ => 0) (τs n) - freeEnergy p p.N (fun _ => 0)) / p.T :=
    div_nonneg (sub_nonneg.mpr (certified_freeEnergy_le_functional p d hd (τs n)
      (hFs n).2.2.1 (hFs n).2.2.2.1 (hFs n).2.2.2.2.1)) hT.le
  have hse := hidentity p d hp hd a τ hτ hK hS s hs hsfirst hssecond
  have hre (n : ℕ) := hidentity p d hp hd a (τs n) (hFs n).2.2.1
    (hFs n).2.2.2.1 (hFs n).2.2.2.2.1 (r n) (hr n) (hrfirst n) (hrsecond n)
  have he := relative_value_eventually_le_add a r s hr hs hconv _ _ hnonneg hse hre
    (ε / p.T) (div_pos hε hT)
  apply eventually_atTop.mp
  filter_upwards [he] with n hn
  have hh : functional p (fun _ => 0) τ - freeEnergy p p.N (fun _ => 0) ≤
      functional p (fun _ => 0) (τs n) - freeEnergy p p.N (fun _ => 0) + ε :=
    (div_le_div_iff_of_pos_right hT).mp (by
    simpa only [add_div] using hn)
  linarith

end SFLean.Full.W.ACAL45
