module

public import SFLean.Full.Contrib.AMM.TraceLeaves

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.Contrib.AMM25
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab

def loopMeasure (q : Parameters) (J : ℕ) : Measure (Path J) :=
  (J.factorial : ℝ≥0∞)⁻¹ • Measure.sum (fun π : Equiv.Perm (Fin J) =>
    (positionLaw q.geometry J).bind (fun X =>
      (freeBridge q.geometry J (beta q) X (fun i => X (π i))).restrict
        (survival q.geometry J (radius q))))

def LoopInsertionStatement : Prop :=
  ∀ q : SFLean.Full.Contrib.SUPT.Job, basicRanges (SFLean.Full.Contrib.SUPT.native q) →
    ∀ J, 0 < J → J ≤ q.N →
    ∀ W, boundedField (SFLean.Full.Contrib.SUPT.native q).geometry W →
    ∀ u ∈ Icc (0 : ℝ) 1,
      (∫⁻ x, ENNReal.ofReal (timePotential W x) *
          ENNReal.ofReal (Real.exp
            (beta (SFLean.Full.Contrib.SUPT.native q) * u * timePotential W x))
        ∂loopMeasure (SFLean.Full.Contrib.SUPT.native q) J) =
      ∫⁻ X, ENNReal.ofReal (∑ i : Fin J, W (X i)) * (J.factorial : ℝ≥0∞)⁻¹ *
        ∑ π : Equiv.Perm (Fin J),
          fieldKernel (SFLean.Full.Contrib.SUPT.native q).geometry J
            (radius (SFLean.Full.Contrib.SUPT.native q))
            (beta (SFLean.Full.Contrib.SUPT.native q)) (fun x => u * W x)
            X (fun i => X (π i))
        ∂positionLaw (SFLean.Full.Contrib.SUPT.native q).geometry J

end SFLean.Full.Contrib.AMM25
