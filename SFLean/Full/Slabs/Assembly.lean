module

public import SFLean.Full.Slabs.Adapter
public import SFLean.Full.Slabs.Thermal
public import SFLean.Full.Slabs.Refinements
public import SFLean.Full.Slabs.AreaRefinements

@[expose] public section

/-! Proved package assembly. All unproved nodes are explicit arguments.
They are proof obligations for the concrete constructors, not final gas hypotheses.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace SFLean.Full.Slabs
open SFLean.Full.Defs.Paths

theorem assemble_inputs (hP : DecomposedProbabilityStatement)
    (hδ : OneSlabProbabilityStatement) (hμ : NormalizerStatement)
    (hν : SlabKernelStatement) (hcoords : CoordinateMeasurableStatement)
    (hCat : CatMeasurableStatement) (hpairs : PairFactorizationStatement)
    (hcat : CatLawStatement) (hmarg : FullSlabMarginalStatement)
    (hadd : ScalarAdditivityStatement) (hL2 : ScalarMomentsStatement) : PhysicalInputsStatement := by
  constructor
  · intro N L a hs hm β δ hlt v M _ marking hmark
    obtain ⟨hD, hR, hc, hscalar⟩ := hcoords.1 N L a hs β δ hlt
    exact inputs_of_nodes _ hm β δ v marking hmark
      (hP.1 N L a hs β δ hlt.le) (hδ.1 N L a hs β δ hlt)
      (hμ.1 N L a hs β).2.2 ((hν.1 N L a hs).2 δ)
      hD hR hc (hCat.1 N L a hs β δ hlt.le) (hscalar v).1 (hscalar v).2
      (hpairs.1 N L a hs hm β δ hlt hc) (hcat.1 N L a hs β δ hlt.le)
      (hmarg.1 N L a hs β δ hlt) (hadd.1 N L a hs β δ hlt v) (hL2.1 N L a hs β δ hlt v)
  · intro N L a Ω x₀ hs hm β δ hlt v M _ marking hmark
    obtain ⟨hD, hR, hc, hscalar⟩ := hcoords.2 N L a Ω x₀ hs β δ hlt
    exact inputs_of_nodes _ hm β δ v marking hmark
      (hP.2 N L a Ω x₀ hs β δ hlt.le) (hδ.2 N L a Ω x₀ hs β δ hlt)
      (hμ.2 N L a Ω x₀ hs β).2.2 ((hν.2 N L a Ω x₀ hs).2 δ)
      hD hR hc (hCat.2 N L a Ω x₀ hs β δ hlt.le) (hscalar v).1 (hscalar v).2
      (hpairs.2 N L a Ω x₀ hs hm β δ hlt hc) (hcat.2 N L a Ω x₀ hs β δ hlt.le)
      (hmarg.2 N L a Ω x₀ hs β δ hlt) (hadd.2 N L a Ω x₀ hs β δ hlt v)
      (hL2.2 N L a Ω x₀ hs β δ hlt v)

theorem assemble_scalar_additivity (hadd : PieceAdditivityStatement) (hsplit : SumSplitStatement) :
    ScalarAdditivityStatement := by
  constructor
  · intro N L a hs β δ hlt v
    exact scalar_additivity_of_vector _ β δ v hsplit (hadd.1 N L a hs β δ hlt.le)
  · intro N L a Ω x₀ hs β δ hlt v
    exact scalar_additivity_of_vector _ β δ v hsplit (hadd.2 N L a Ω x₀ hs β δ hlt.le)

theorem assemble_full_marginal (hsched : ScheduleStatement) (hall : EverySlabMarginalStatement) :
    FullSlabMarginalStatement := by
  constructor
  · intro N L a hs β δ hlt j
    have hd := (hsched β δ hlt.le).2.2.2.2.1 j
    simpa only [fullCuts, fullPiece, hd] using
      hall.1 N L a hs β δ hlt.le (fullIndex β δ j) (by simpa only [hd] using hlt)
  · intro N L a Ω x₀ hs β δ hlt j
    have hd := (hsched β δ hlt.le).2.2.2.2.1 j
    simpa only [fullCuts, fullPiece, hd] using
      hall.2 N L a Ω x₀ hs β δ hlt.le (fullIndex β δ j) (by simpa only [hd] using hlt)

/-- The complete law branch is assembled from second-level nodes. -/
theorem assemble_laws (hsched : ScheduleStatement)
    (hraw : RawSlabMeasurableStatement) (hfinite : RawSlabFiniteStatement)
    (hnorm : NormalizerStatement) (hcomp : KernelCompositionStatement)
    (htrace : DiagonalTraceStatement) (hsym : KernelSymmetryStatement)
    (hnormalize : NormalizeKernelNodeStatement) (hcycle : CyclicIntegralNodeStatement)
    (hcut : CutProjectionNodeStatement) (hnull : NullCutsNodeStatement)
    (hscale : ProductScalingNodeStatement) (hprob : ProbabilityNodeStatement)
    (hpairs : PairProjectionNodeStatement) (hmarg : MarginalIntegrationNodeStatement) :
    SlabKernelStatement ∧ DecomposedProbabilityStatement ∧ PairFactorizationStatement ∧
      FullSlabMarginalStatement ∧ NullCutsStatement ∧ ProductDisintegrationStatement := by
  have hν := hnormalize hraw hfinite
  have hρ := hcycle hsched hraw hfinite hcomp htrace hnorm
  have hπ := hcut hraw hfinite
  have hzero := hnull hraw hfinite hρ
  have hdis := hscale hraw hfinite hnorm hzero
  exact ⟨hν, hprob hρ hπ, hpairs hsched hν hdis,
    assemble_full_marginal hsched (hmarg hsched hraw hfinite hcomp hsym), hzero, hdis⟩

end SFLean.Full.Slabs
