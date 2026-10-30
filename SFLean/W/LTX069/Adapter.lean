module

public import SFLean.W.LTX069.Normalization
public import SFLean.Full.Slabs.Adapter
public import SFLean.Full.Slabs.Elementary

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory

namespace SFLean.Full.W.LTX069

open SFLean.Full.Defs.Paths SFLean.Full.Torus

def coordinateDirection : R3 := EuclideanSpace.single 0 1

theorem scalarPiece_coordinate (p : SlabParams) (s : Sample p.N (side p)) :
    SFLean.Full.Slabs.scalarPiece (SFLean.Full.Slabs.torusGas p.N (side p) (r p))
      coordinateDirection s = winding p.N (side p) s 0 := by
  simp [SFLean.Full.Slabs.scalarPiece, SFLean.Full.Slabs.torusGas,
    coordinateDirection, EuclideanSpace.inner_single_left]

theorem phi_coordinate (p : SlabParams) (z : Marked p) :
    phi p z = winding p.N (side p) z.1.2 0 := rfl

theorem allocation_standardBorel (p : SlabParams) : StandardBorelSpace (Allocation p) := by
  have : Countable (LabelList p) := Function.Injective.countable
    (f := fun L : LabelList p => L.entries) (by rintro ⟨L⟩ ⟨L'⟩ h; cases h; rfl)
  have : StandardBorelSpace (LabelList p) := inferInstance
  infer_instance

theorem torusStanding_of_positive_gain (p : SlabParams) (hp : standing p)
    (Q : ProbabilityTheory.Kernel (Marked p) (Marked p))
    {g : ℝ} (hg : 0 < g)
    (hgain : g ≤ SFLean.Variance.meanGain (markedSlab p) Q (phi p)) :
    SFLean.Full.Slabs.TorusStanding p.N (side p) (r p) := by
  have hD : 0 < D p := by linarith [hp.2.2.2.1]
  have hα : 0 < p.α := by linarith [hp.1.1, hp.2.2.2.2.1.1]
  exact ⟨Nat.succ_le_of_lt hp.2.1, div_pos hα hD,
    allowed_nonempty_of_positive_gain p Q hg hgain⟩

def allocationKernel (p : SlabParams) (hm : Measurable (allocationLaw p)) :
    ProbabilityTheory.Kernel (SlabSample p) (Allocation p) := ⟨allocationLaw p, hm⟩

theorem allocationKernel_markov (p : SlabParams) (hm : Measurable (allocationLaw p))
    (hp : ∀ s, IsProbabilityMeasure (allocationLaw p s)) :
    ProbabilityTheory.IsMarkovKernel (allocationKernel p hm) := ⟨hp⟩

theorem allocationLaw_measurable (ha : AllocationBorelStatement)
    (p : SlabParams) (hp : standing p) : Measurable (allocationLaw p) :=
  Measure.measurable_of_measurable_coe _ (ha p hp).1

def physicalData (p : SlabParams)
    (hm : SFLean.Full.Slabs.SlabKernelMeasurable
      (SFLean.Full.Slabs.torusGas p.N (side p) (r p)))
    (ha : Measurable (allocationLaw p)) :=
  SFLean.Full.Slabs.oneSlabData (SFLean.Full.Slabs.torusGas p.N (side p) (r p)) hm
    p.β (slabDuration p) coordinateDirection (allocationKernel p ha)

theorem physicalData_observable (p : SlabParams)
    (hm : SFLean.Full.Slabs.SlabKernelMeasurable
      (SFLean.Full.Slabs.torusGas p.N (side p) (r p)))
    (ha : Measurable (allocationLaw p)) :
    (physicalData p hm ha).O = fun s => winding p.N (side p) s 0 := by
  funext s
  exact scalarPiece_coordinate p s

theorem physicalData_contribution (p : SlabParams)
    (hm : SFLean.Full.Slabs.SlabKernelMeasurable
      (SFLean.Full.Slabs.torusGas p.N (side p) (r p)))
    (ha : Measurable (allocationLaw p)) :
    (fun z : Marked p => (physicalData p hm ha).φ z.1) = phi p := by
  funext z
  exact (scalarPiece_coordinate p z.1.2).trans (phi_coordinate p z).symm

theorem physicalData_markedLaw (p : SlabParams)
    (hm : SFLean.Full.Slabs.SlabKernelMeasurable
      (SFLean.Full.Slabs.torusGas p.N (side p) (r p)))
    (ha : Measurable (allocationLaw p))
    (hp : ∀ s, IsProbabilityMeasure (allocationLaw p s))
    (hprob : IsProbabilityMeasure (ordinarySlab p))
    (hlaw : SFLean.Full.Slabs.oneSlabLaw
      (SFLean.Full.Slabs.torusGas p.N (side p) (r p)) p.β (slabDuration p) =
        ordinarySlab p) :
    SFLean.Variance.markedLaw (physicalData p hm ha) = markedSlab p := by
  have := hprob
  have := allocationKernel_markov p ha hp
  change (SFLean.Full.Slabs.oneSlabLaw _ _ _) ⊗ₘ allocationKernel p ha = _
  rw [hlaw, Measure.compProd_eq_comp_prod]
  congr 1
  funext s
  rw [ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.id_apply,
    Measure.dirac_prod]
  rfl

theorem physicalData_move (p : SlabParams)
    (hm : SFLean.Full.Slabs.SlabKernelMeasurable
      (SFLean.Full.Slabs.torusGas p.N (side p) (r p)))
    (ha : Measurable (allocationLaw p))
    (hlaw : SFLean.Variance.markedLaw (physicalData p hm ha) = markedSlab p)
    (Q : ProbabilityTheory.Kernel (Marked p) (Marked p))
    (hQ : ProbabilityTheory.IsMarkovKernel Q)
    (hcuts : SFLean.Variance.Preserves (markedSlab p) (cuts p) Q)
    (hac : (markedSlab p).bind Q ≪ markedSlab p)
    (g h : ℝ) (hg : 0 < g)
    (hgain : g ≤ SFLean.Variance.meanGain (markedSlab p) Q (phi p))
    (hchi : SFLean.Variance.chiSq ((markedSlab p).bind Q) (markedSlab p) ≤
      ENNReal.ofReal h) :
    SFLean.Variance.OneSlabMove (physicalData p hm ha) Q g h := by
  unfold SFLean.Variance.OneSlabMove
  rw [hlaw, physicalData_contribution]
  exact ⟨hQ, hcuts, hac, hg, hgain, hchi⟩

theorem amplification_of_physical_inputs (p : SlabParams) (hp : standing p)
    (hm : SFLean.Full.Slabs.SlabKernelMeasurable
      (SFLean.Full.Slabs.torusGas p.N (side p) (r p)))
    (ha : Measurable (allocationLaw p))
    (hinputs : SFLean.Variance.OneSlabInputs (physicalData p hm ha))
    (hlaw : SFLean.Variance.markedLaw (physicalData p hm ha) = markedSlab p)
    (Q : ProbabilityTheory.Kernel (Marked p) (Marked p))
    (hQ : ProbabilityTheory.IsMarkovKernel Q)
    (hcuts : SFLean.Variance.Preserves (markedSlab p) (cuts p) Q)
    (hac : (markedSlab p).bind Q ≪ markedSlab p)
    (g h : ℝ) (hg : 0 < g)
    (hgain : g ≤ SFLean.Variance.meanGain (markedSlab p) Q (phi p))
    (hchi : SFLean.Variance.chiSq ((markedSlab p).bind Q) (markedSlab p) ≤
      ENNReal.ofReal h) :
    MemLp (fun s => winding p.N (side p) s 0) 2 (bose p.N (side p) (r p) p.β) ∧
      (⌊p.β.val/(2*p.t.val)⌋₊ : ℝ)*g^2/h ≤
        variance (bose p.N (side p) (r p) p.β) (fun s => winding p.N (side p) s 0) := by
  have := allocation_standardBorel p
  have hs := torusStanding_of_positive_gain p hp Q hg hgain
  have hspaces := SFLean.Full.Slabs.physical_spaces.1 p.N (side p) (r p) hs
  have := hspaces.1
  have := hspaces.2.1
  have := hspaces.2.2
  have hmove := physicalData_move p hm ha hlaw Q hQ hcuts hac g h hg hgain hchi
  have hv := SFLean.Full.Slabs.physical_variance
    (SFLean.Full.Slabs.torusGas p.N (side p) (r p)) hm p.β (slabDuration p)
    hp.2.2.2.2.2.2.1 coordinateDirection (allocationKernel p ha) hinputs Q g h hmove
  have hO : SFLean.Full.Slabs.scalarPiece
      (SFLean.Full.Slabs.torusGas p.N (side p) (r p)) coordinateDirection =
        fun s => winding p.N (side p) s 0 := funext (scalarPiece_coordinate p)
  rw [hO] at hv
  exact ⟨hv.1, hv.2.2.2.2⟩

theorem amplification_adapter_of_physical
    (hphysical : SFLean.Full.Slabs.PhysicalInputsStatement)
    (hkernel : SFLean.Full.Slabs.SlabKernelStatement)
    (ha : AllocationBorelStatement)
    (hlaw : ∀ p, standing p → SFLean.Full.Slabs.oneSlabLaw
      (SFLean.Full.Slabs.torusGas p.N (side p) (r p)) p.β (slabDuration p) =
        ordinarySlab p) :
    OneSlabAmplificationAdapterStatement := by
  intro _hL2 p hp Q hQ hcuts hac g h hg _hh _hint _hint' hgain hchi
  have hs := torusStanding_of_positive_gain p hp Q hg hgain
  let hm := (hkernel.1 p.N (side p) (r p) hs).1
  let halloc := allocationLaw_measurable ha p hp
  have hmark := allocationKernel_markov p halloc (ha p hp).2
  have hinputs : SFLean.Variance.OneSlabInputs (physicalData p hm halloc) :=
    hphysical.1 p.N (side p) (r p) hs hm p.β (slabDuration p)
      hp.2.2.2.2.2.2.1 coordinateDirection (Allocation p)
      (allocationKernel p halloc) hmark
  have hprob : IsProbabilityMeasure (ordinarySlab p) := by
    rw [← hlaw p hp]
    exact hinputs.1.2.1
  have hmarked := physicalData_markedLaw p hm halloc (ha p hp).2 hprob (hlaw p hp)
  exact amplification_of_physical_inputs p hp hm halloc hinputs hmarked Q hQ hcuts hac
    g h hg hgain hchi

end SFLean.Full.W.LTX069
