module

public import SFLean.W.CC01.OldLabel.DonorEigen
public import SFLean.W.CC01.OldLabel.IntegralAction
public import SFLean.W.CC01.OldLabel.Rows
public import SFLean.W.F2OP001.KernelRows
public import SFLean.W.F2OP007.SpectralIdentification

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.OldLabel
open SFLean.Full.Operators SFLean.Full.Normal SFLean.Full.Defs

theorem transport_pair_integral (N : ℕ) (L : Length)
    (f g : TorusL2 N L) (k : Configuration N L → Configuration N L → ℂ) :
    (∫ z, star (F2OP007.scalarTransport N L g z.1) * k z.1 z.2 *
      F2OP007.scalarTransport N L f z.2 ∂((torusLaw N L).prod (torusLaw N L))) =
    ∫ z, star (g z.1) * k z.1 z.2 * f z.2 ∂((torusLaw N L).prod (torusLaw N L)) := by
  letI := OPW009.torusLaw_finite N L
  letI : SigmaFinite (torusLaw N L) := IsFiniteMeasure.toSigmaFinite _
  letI : SFinite (torusLaw N L) := inferInstance
  have hg := (Measure.quasiMeasurePreserving_fst
    (μ := torusLaw N L) (ν := torusLaw N L)).ae_eq_comp (F2OP007.scalarTransport_ae N L g)
  have hf := (Measure.quasiMeasurePreserving_snd
    (μ := torusLaw N L) (ν := torusLaw N L)).ae_eq_comp (F2OP007.scalarTransport_ae N L f)
  apply integral_congr_ae
  filter_upwards [hg, hf] with z hgz hfz
  change F2OP007.scalarTransport N L g z.1 = g z.1 at hgz
  change F2OP007.scalarTransport N L f z.2 = f z.2 at hfz
  rw [hgz, hfz]

theorem oldKernelRow_eigen_coefficient (n : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (ha : 0 < a) (hne : (torusAllowed (n + 1) L a).Nonempty) (j : ℕ) :
    ∀ᵐ X ∂torusLaw (n + 1) L,
      inner ℂ (oldKernelRow n L a β X) (scalar (distinguishedEigenJet n L a j)) =
        (Real.exp (-β.val * (minmax scalar (distinguishedDomain n L a) kinetic j).toReal) : ℂ) *
          scalar (distinguishedEigenJet n L a j) X := by
  letI := OPW009.torusLaw_finite (n + 1) L
  let f := scalar (distinguishedEigenJet n L a j)
  let w : ℂ := Real.exp (-β.val * (minmax scalar (distinguishedDomain n L a) kinetic j).toReal)
  let k (X Y : Configuration (n + 1) L) : ℂ :=
    (NIX021.oldKernelAverage n L a β X Y).toReal
  have hs := spectralJets_spec _ _ _ (distinguishedSpectrum n L a ha hne).1
  have hf : f ∈ physicalSpace (distinguishedDomain n L a) :=
    (Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨_, hs.2.1 j, rfl⟩)
  obtain ⟨C, hC, hb⟩ := oldKernelAverage_uniform_bound n L a β
  have hk : Measurable (fun z : Configuration (n + 1) L × Configuration (n + 1) L =>
      k z.1 z.2) := (NIX021.measurable_oldKernelAverage n L a β).ennreal_toReal.complex_ofReal
  have hb' (X Y : Configuration (n + 1) L) : ‖k X Y‖ ≤ C := by
    simp only [k, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb X Y)).trans_eq
      (ENNReal.toReal_ofReal hC.le)
  apply row_coefficient_of_pairing (torusLaw (n + 1) L) k hk C hb'
    (oldKernelRow n L a β) (oldKernelRow_ae n L a β) (fun X Y => by simp [k]) f w
  intro g
  calc
    inner ℂ g (w • f) = inner ℂ (F2OP007.scalarTransport (n + 1) L g)
        (w • F2OP007.scalarTransport (n + 1) L f) := by
      rw [← (F2OP007.scalarTransport (n + 1) L).map_smul]
      exact ((F2OP007.scalarTransport (n + 1) L).inner_map_map g (w • f)).symm
    _ = inner ℂ (F2OP007.scalarTransport (n + 1) L g)
        (OAI.HardSphere.formHeat (n + 1) L a β.val (F2OP007.scalarTransport (n + 1) L f)) := by
      rw [donor_distinguished_heat_action n L a ha hne β.val β.property j]
    _ = _ := (oldKernelAverage_pairs_formHeat n L a β
      (F2OP007.scalarTransport (n + 1) L f) (F2OP007.scalarTransport (n + 1) L g)
      (distinguished_scalarTransport_invariant n L a ⟨f, hf⟩)).2.trans
        (transport_pair_integral (n + 1) L f g k)

theorem boseKernelRow_eigen_coefficient (N : ℕ) (hN : 0 < N) (L : Length) (a : ℝ)
    (β : Paths.Duration) (ha : 0 < a) (hne : (torusAllowed N L a).Nonempty) (j : ℕ) :
    ∀ᵐ X ∂torusLaw N L,
      inner ℂ (F2OP001.boseKernelRow N L a β X)
          (scalar (spectralJets (torusFormDomain N L a) kinetic kineticPair j)) =
        (Real.exp (-β.val * (minmax scalar (torusFormDomain N L a) kinetic j).toReal) : ℂ) *
          scalar (spectralJets (torusFormDomain N L a) kinetic kineticPair j) X := by
  letI := OPW009.torusLaw_finite N L
  let f := scalar (spectralJets (torusFormDomain N L a) kinetic kineticPair j)
  let w : ℂ := Real.exp (-β.val * (minmax scalar (torusFormDomain N L a) kinetic j).toReal)
  let k := F2OP001.boseKernelValue N L a β
  have hs := spectralJets_spec _ _ _ (F2OP007.torus_minmax_exists N hN L a ha hne)
  have hf : f ∈ torusSpace N L a :=
    (Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨_, hs.2.1 j, rfl⟩)
  obtain ⟨C, hC, hb⟩ := F2OP007.torusKernel_uniform_bound N L β.val β.property
  have hkernel : SFLean.Full.Fix2.OP.torusKernel N L a β.val = k := by
    funext X Y
    simp only [SFLean.Full.Fix2.OP.torusKernel, dif_pos β.property, k, F2OP001.boseKernelValue]
  have hk : Measurable (fun z : Configuration N L × Configuration N L => k z.1 z.2) := by
    rw [← hkernel]
    exact F2OP007.torusKernel_measurable N L a β.val
  have hb' (X Y : Configuration N L) : ‖k X Y‖ ≤ C := by
    rw [← hkernel]
    exact hb a X Y
  apply row_coefficient_of_pairing (torusLaw N L) k hk C hb'
    (F2OP001.boseKernelRow N L a β) (F2OP001.boseKernelRow_ae N L a β)
    (fun X Y => by simp [k, F2OP001.boseKernelValue]) f w
  intro g
  calc
    inner ℂ g (w • f) = inner ℂ (F2OP007.scalarTransport N L g)
        (w • F2OP007.scalarTransport N L f) := by
      rw [← (F2OP007.scalarTransport N L).map_smul]
      exact ((F2OP007.scalarTransport N L).inner_map_map g (w • f)).symm
    _ = inner ℂ (F2OP007.scalarTransport N L g)
        (OAI.HardSphere.formHeat N L a β.val (F2OP007.scalarTransport N L f)) := by
      rw [F2OP007.donor_heat_spectral_action N hN L a ha hne β.val β.property j]
    _ = _ := (F2OP007.symmetrizedKernel_pairs_formHeat N L a β
      (F2OP007.scalarTransport N L f) (F2OP007.scalarTransport N L g)
      (F2OP007.scalarTransport_bosonic N L a ⟨f, hf⟩)).trans
        (transport_pair_integral N L f g k)

end SFLean.Full.W.CC01.OldLabel
