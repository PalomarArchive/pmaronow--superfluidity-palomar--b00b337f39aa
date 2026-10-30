module

public import SFLean.W.CFD31.Domain
public import SFLean.Full.Contrib.CFD30.CoreSlices
public import SFLean.Full.Contrib.RESID12.Residuals
public import SFLean.W.RESID223.InsideDomain
public import SFLean.W.RESID10.MaskSlicing
public import SFLean.W.RESID05.Weighted

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID3
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem OutsideCoreSlicesStatement_holds :
    SFLean.Full.Contrib.CFD30.OutsideCoreSlicesStatement := by
  intro g _ r J O _ m hm j u hu
  exact SFLean.Full.W.CFD31.right_mask_slice_mem_formDomain_cast
    (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)) hm (subset_closure hu)

theorem SlicedColorFormStatement_holds :
    SFLean.Full.Contrib.RESID12.SlicedColorFormStatement := by
  intro q hp J i hi O m hm u hu
  constructor
  · exact SFLean.Full.W.CFD31.left_mask_slice_mem_formDomain_cast
      (Nat.add_sub_of_le hi) hm hu
  · exact SFLean.Full.W.CFD31.right_mask_slice_mem_formDomain_cast
      (Nat.add_sub_of_le hi) hm hu

theorem InsideCoreSlicesStatement_of_InsideMaskCoreApproximationStatement
    (h : SFLean.Full.Contrib.RESID223.InsideMaskCoreApproximationStatement) :
    SFLean.Full.Contrib.CFD30.InsideCoreSlicesStatement := by
  intro g hg r J O hO m hm j u hu
  exact SFLean.Full.W.RESID223.InsideSliceDomainStatement_of_residuals h
    g hg r J O hO m hm j u (subset_closure hu)

theorem InsideMaskMultiplierStatement_of_InsideMaskCoreApproximationStatement
    (h : SFLean.Full.Contrib.RESID223.InsideMaskCoreApproximationStatement) :
    SFLean.Full.Contrib.RESID10.InsideMaskMultiplierStatement := by
  intro q hp O m hO hm i _hi
  refine ⟨SFLean.Full.W.AFD27.colorJet hm Finset.univ, ?_, ?_⟩
  · intro u hu
    exact SFLean.Full.W.RESID223.all_inside_domain_of_coreApproximation
      h hp.1 _ hO hm i hu
  · intro u _
    filter_upwards [SFLean.Full.W.THW071.colorMultiplier_coe hm Finset.univ u.1]
      with X hX
    change (SFLean.Full.W.THW071.colorMultiplier hm Finset.univ u.1) X = _
    simpa only [SFLean.Full.W.THW071.colorFactor, Finset.mem_univ, ↓reduceIte,
      SFLean.Full.W.AFD27.choice] using hX

theorem InsideMaskSliceStatement_of_InsideMaskCoreApproximationStatement
    (h : SFLean.Full.Contrib.RESID223.InsideMaskCoreApproximationStatement) :
    SFLean.Full.Contrib.RESID10.InsideMaskSliceStatement :=
  SFLean.Full.W.RESID10.InsideMaskSliceStatement_of_multiplier
    (InsideMaskMultiplierStatement_of_InsideMaskCoreApproximationStatement h)

theorem HalfKernelColumnsStatementV3_of_GibbsRootJetSummabilityStatement
    (h : SFLean.Full.Contrib.RESID05.GibbsRootJetSummabilityStatement) :
    SFLean.Full.Contrib.RESID05.HalfKernelColumnsStatementV3 :=
  SFLean.Full.W.RESID05.HalfKernelColumnsStatementV3_of_summability h

end SFLean.Full.W.RESID3
