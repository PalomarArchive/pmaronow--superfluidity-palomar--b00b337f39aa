module

public import SFLean.Full.Slabs.Assembly
public import SFLean.Full.Slabs.Targets
public import SFLean.Full.Slabs.Elementary
public import SFLean.Full.Slabs.KernelProofs
public import SFLean.Full.Slabs.Foundations
public import SFLean.Full.Slabs.ObservableProofs

@[expose] public section

/-! Package targets and the physical variance adapter.
All remaining analytic nodes occur as named explicit arguments in the assembly.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal ProbabilityTheory
namespace SFLean.Full.Slabs
open SFLean.Full.Defs.Paths
open SFLean.Variance

theorem assemble_variance (hinputs : PhysicalInputsStatement) : PhysicalVarianceStatement := by
  constructor
  · intro N L a hs hm β δ hlt v M _ _ marking hmark Q g h hQ
    obtain ⟨hcut, hsingle, hslab⟩ := physical_spaces.1 N L a hs
    haveI := hcut
    haveI := hsingle
    haveI := hslab
    exact physical_variance _ hm β δ hlt v marking
      (hinputs.1 N L a hs hm β δ hlt v M marking hmark) Q g h hQ
  · intro N L a Ω x₀ hs hm β δ hlt v M _ _ marking hmark Q g h hQ
    obtain ⟨hcut, hsingle, hslab⟩ := physical_spaces.2 N L a Ω x₀ hs
    haveI := hcut
    haveI := hsingle
    haveI := hslab
    exact physical_variance _ hm β δ hlt v marking
      (hinputs.2 N L a Ω x₀ hs hm β δ hlt v M marking hmark) Q g h hQ

theorem assemble_package (hP : DecomposedProbabilityStatement) (hρ : CutDensityIntegralStatement)
    (hcut : CutProjectionStatement) (hν : SlabKernelStatement) (hnull : NullCutsStatement)
    (hdis : ProductDisintegrationStatement)
    (hCat : CatMeasurableStatement) (hpairs : PairFactorizationStatement)
    (hcat : CatLawStatement) (hmarg : FullSlabMarginalStatement)
    (hmeas : PieceMeasurableStatement) (hadd : PieceAdditivityStatement)
    (hL2 : PieceMomentsStatement)
    (hμ : NormalizerStatement) (hOrd : OrdinaryPathMarginalStatement)
    (hPur : PurifiedPathMarginalStatement) :
    PropIdSlabsPhysicalStatement ∧ PhysicalInputsStatement ∧
      PhysicalVarianceStatement ∧ ThermalIdentificationStatement := by
  have hδ := one_slab_probability_of_marginal hP hmarg
  have hinputs := assemble_inputs hP hδ hμ hν (coordinate_node hmeas) hCat hpairs hcat hmarg
    (assemble_scalar_additivity hadd sum_split) (scalar_moment_node hL2)
  exact ⟨⟨hP, hρ, hcut, hν, hnull, hdis, hCat, hcat, hmarg, hmeas, hadd, hL2⟩,
    hinputs, assemble_variance hinputs, assemble_thermal hδ hOrd hPur⟩

end SFLean.Full.Slabs
