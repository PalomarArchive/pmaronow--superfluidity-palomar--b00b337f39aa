module

public import SFLean.Full.Thermal.Slab.ColoredTraces
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

/-! Proposition 5.7 with the raw temperature remainder retained. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Thermal.Slab

def RawMomentStatement (s : Spatial) (k : KernelConstants) (C C0 : ℝ) : Prop :=
  ∀ q E lam A, basicRanges q → alphaWindow s q → scaleRanges s q →
    k.floor q.t ≤ density q → A.Nonempty → latticeSet q.geometry A → 0 < lam →
    PositivePartitionStatement q → ThermalInputsStatement s k C q → smallness k q E lam C0 →
    markedMoment s q E A lam ≤ ENNReal.ofReal (Real.exp (momentCost k q E lam C A))

theorem rawMoment_assembly (s : Spatial) (k : KernelConstants) (C C0 : ℝ)
    (hkernel : MarkedKernelStatement s k) (hcolor : ColoredComparisonStatement s k)
    (htrace : ColoredPartitionEstimateStatement s k C C0)
    (hlimit : MomentTruncationStatement s) : RawMomentStatement s k C C0 := by
  intro q E lam A hq ha hs hf hA hl hL hZ hthermal hsmall
  rw [hlimit q E A lam hL]
  apply iSup_le
  intro nstar
  exact (hcolor hkernel q E lam A nstar hq ha hs hf hA hl hL hZ).trans
    (htrace q E lam A nstar hq ha hs hf hA hl hL hZ hthermal hsmall)

def MomentLogStatement (s : Spatial) (k : KernelConstants) (C C0 : ℝ) : Prop :=
  ∀ q E lam A, basicRanges q → alphaWindow s q → scaleRanges s q →
    k.floor q.t ≤ density q → A.Nonempty → latticeSet q.geometry A → 0 < lam →
    PositivePartitionStatement q → ThermalInputsStatement s k C q → smallness k q E lam C0 →
    0 < markedMoment s q E A lam ∧ markedMoment s q E A lam < ⊤ ∧
    Real.log (markedMoment s q E A lam).toReal ≤ momentCost k q E lam C A
def MomentLowerStatement (s : Spatial) : Prop :=
  ∀ q E A lam, IsProbabilityMeasure (purifiedPaths q) → 0 < lam →
    1 ≤ markedMoment s q E A lam

theorem momentLog_assembly (s : Spatial) (k : KernelConstants) (C C0 : ℝ)
    (hraw : RawMomentStatement s k C C0) (hlower : MomentLowerStatement s)
    (hprob : ∀ q, basicRanges q → PositivePartitionStatement q →
      IsProbabilityMeasure (purifiedPaths q)) : MomentLogStatement s k C C0 := by
  intro q E lam A hq ha hs hf hA hl hL hZ hthermal hsmall
  have hu := hraw q E lam A hq ha hs hf hA hl hL hZ hthermal hsmall
  have hlo := hlower q E A lam (hprob q hq hZ) hL
  have hpos : 0 < markedMoment s q E A lam := lt_of_lt_of_le (by norm_num) hlo
  have hfinite : markedMoment s q E A lam < ⊤ := hu.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hpos, hfinite, (Real.log_le_iff_le_exp
    (ENNReal.toReal_pos hpos.ne' hfinite.ne)).mpr ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using hreal

def ExponentialMarkovStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (mu : Measure X) (Q : X → ℝ), Measurable Q →
    ∀ (B : Set X) (lam a L : ℝ), (∀ x ∈ B, 0 ≤ lam*(Q x-a)) →
    (∫⁻ x, ENNReal.ofReal (Real.exp (lam*Q x)) ∂mu) ≤ ENNReal.ofReal (Real.exp L) →
    mu B ≤ ENNReal.ofReal (Real.exp (L-lam*a))

theorem exponentialMarkov : ExponentialMarkovStatement := by
  intro X m mu Q hQ B lam a L hB hM
  have hf : Measurable (fun x => ENNReal.ofReal (Real.exp (lam*(Q x-a)))) :=
    ((measurable_const.mul (hQ.sub_const a)).exp).ennreal_ofReal
  have hfirst : mu B ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (lam*(Q x-a))) ∂mu := by
    apply meas_le_lintegral₀ hf.aemeasurable
    intro x hx
    exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr (hB x hx))
  have hfun : (fun x => ENNReal.ofReal (Real.exp (lam*(Q x-a)))) =
      (fun x => ENNReal.ofReal (Real.exp (-lam*a))*ENNReal.ofReal (Real.exp (lam*Q x))) := by
    funext x
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (lam*(Q x-a))) ∂mu := hfirst
    _ = ENNReal.ofReal (Real.exp (-lam*a)) *
        (∫⁻ x, ENNReal.ofReal (Real.exp (lam*Q x)) ∂mu) := by
      rw [hfun, lintegral_const_mul _ ((hQ.const_mul lam).exp.ennreal_ofReal)]
    _ ≤ ENNReal.ofReal (Real.exp (-lam*a))*ENNReal.ofReal (Real.exp L) :=
      mul_le_mul_right hM _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring

end SFLean.Full.Thermal.Slab
