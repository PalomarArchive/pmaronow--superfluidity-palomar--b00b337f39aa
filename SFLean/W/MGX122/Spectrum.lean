module

public import SFLean.Full.Magnetic.WeightedTraceNodes
public import SFLean.Full.Operators.Fix.Generic
public import SFLean.Full.Operators.Fix.Reuse.OPW006.ContainerTestLinearity
public import SFLean.Full.Operators.Fix.Reuse.OPW008.ScalarInjective
public import SFLean.Full.Operators.Fix.Reuse.OPW012.InfiniteDimension
public import SFLean.W.OPW020.CubeCompactEmbedding
public import SFLean.W.OPW021.CompactEmbeddingRestriction

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX122

open SFLean.Full.Magnetic SFLean.Full.Operators

theorem container_open (g : Gas) (hg : ValidGas g) : IsOpen (container g) :=
  isOpenMap_smul₀ g.L.property.ne' g.shape hg.2.2.1

theorem container_bounded (g : Gas) (hg : ValidGas g) :
    Bornology.IsBounded (container g) := hg.2.2.2.1.smul₀ g.L.val

theorem container_allowed_nonempty (g : Gas) (hg : ValidGas g) :
    (containerAllowed g.N (container g) g.exclusion).Nonempty := by
  obtain ⟨X, hX⟩ := hg.2.2.2.2.2
  refine ⟨startAmbient X, ?_, ?_⟩
  · intro i
    exact hX.1 i
  · intro i j hij
    simpa only [position, startAmbient, WithLp.toLp_ofLp, dist_eq_norm] using hX.2 i j hij

theorem kinetic_closed (N : ℕ) (U : Set SFLean.Full.Operators.R3) (a : ℝ) :
    IsClosedForm (containerFormDomain N U a) kinetic :=
  kineticClosedTransfer (containerSmoothJets N U a)
    (Fix.Reuse.OPW006.ContainerTestLinearityStatement_holds N U a)
    (Fix.Reuse.OPW008.ContainerScalarInjectiveStatement_holds N U a)

theorem kinetic_compact (N : ℕ) (U : Set SFLean.Full.Operators.R3) (a : ℝ)
    (hU : Bornology.IsBounded U) :
    HasCompactFormEmbedding (containerFormDomain N U a) :=
  containerCompactEmbedding Fix.Reuse.OPW006.ContainerTestLinearityStatement_holds
    containingCube containerDomainMonotonicity
    SFLean.Full.W.OPW020.CubeCompactEmbeddingStatement_holds
    (fun _ => SFLean.Full.W.OPW021.CompactEmbeddingRestrictionStatement_holds) N U a hU

theorem kinetic_eigenfamily (g : Gas) (hg : ValidGas g) :
    IsMinmaxEigenfamily (gasDomain g) kinetic kineticPair
      (spectralJets (gasDomain g) kinetic kineticPair) := by
  apply spectralJets_spec
  apply Fix.minmaxSpectrum_v2 inferInstance
  · exact kinetic_closed g.N (container g) g.exclusion
  · exact kineticPairLaws _
  · exact kinetic_compact g.N (container g) g.exclusion (container_bounded g hg)
  · exact Fix.Reuse.OPW012.ContainerInfiniteDimensionStatement_holds g.N
      (lt_of_lt_of_le Nat.zero_lt_one hg.1) (container g) g.exclusion
      (container_open g hg) hg.2.1 (container_allowed_nonempty g hg)

end SFLean.Full.W.MGX122
