module

public import SFLean.W.F2OP007.SpectralIdentification

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2OP007

open SFLean.Full.Operators
open SFLean.Full.Defs

theorem TorusHeatKernelStatementV2_holds :
    SFLean.Full.Fix2.OP.TorusHeatKernelStatementV2 := by
  intro N hN L a ha hne t ht f g
  let := OPW009.torusLaw_finite N L
  refine ⟨torusKernel_pairing_integrable N L a t ht (f : TorusL2 N L) (g : TorusL2 N L), ?_⟩
  calc
    _ = inner ℂ (scalarTransport N L (g : TorusL2 N L))
        (scalarTransport N L
          (heatOperator (torusFormDomain N L a) kinetic kineticPair t (f : TorusL2 N L))) :=
      ((scalarTransport N L).inner_map_map _ _).symm
    _ = inner ℂ (scalarTransport N L (g : TorusL2 N L))
        (OAI.HardSphere.formHeat N L a t (scalarTransport N L (f : TorusL2 N L))) := by
      rw [torus_heat_eq_donor N hN L a ha hne t ht f]
    _ = ∫ z, star (scalarTransport N L (g : TorusL2 N L) z.1) *
        ((Paths.symmetrizedKernel N L a ⟨t, ht⟩ z.1 z.2).toReal : ℂ) *
          scalarTransport N L (f : TorusL2 N L) z.2
        ∂((torusLaw N L).prod (torusLaw N L)) :=
      symmetrizedKernel_pairs_formHeat N L a ⟨t, ht⟩ _ _ (scalarTransport_bosonic N L a f)
    _ = _ := by
      have hg := (Measure.quasiMeasurePreserving_fst
        (μ := torusLaw N L) (ν := torusLaw N L)).ae_eq_comp
          (scalarTransport_ae N L (g : TorusL2 N L))
      have hf := (Measure.quasiMeasurePreserving_snd
        (μ := torusLaw N L) (ν := torusLaw N L)).ae_eq_comp
          (scalarTransport_ae N L (f : TorusL2 N L))
      apply integral_congr_ae
      filter_upwards [hg, hf] with z hgz hfz
      change scalarTransport N L (g : TorusL2 N L) z.1 = (g : TorusL2 N L) z.1 at hgz
      change scalarTransport N L (f : TorusL2 N L) z.2 = (f : TorusL2 N L) z.2 at hfz
      rw [hgz, hfz]
      simp only [SFLean.Full.Fix2.OP.torusKernel, dite_eq_left ht]

end SFLean.Full.W.F2OP007
