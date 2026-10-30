module

public import SFLean.W.RESID15.KernelCoefficients
public import SFLean.W.AFD25.ColorSpectral

@[expose] public section

noncomputable section
open Classical MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID15
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem normalizedSector_stronglyMeasurable {g : Geometry} {J : ℕ}
    {O : Set Point} {m : Masks} (σ : State g J) (hm : masksValid g O m)
    (j : Fin (J+1)) (hw : 0 < THW072.sectorWeight σ m j) (n : ℕ) :
    StronglyMeasurable (AFD25.normalizedSector σ m j hw n) := by
  unfold AFD25.normalizedSector
  exact ((stronglyMeasurable_const.mul stronglyMeasurable_const).mul
    (Complex.continuous_ofReal.comp (THW072.sectorFactor_continuous hm j.val)).stronglyMeasurable).mul
      (Lp.stronglyMeasurable (σ.vector n).1)

variable {A : Type*} [MeasurableSpace A] {μ : Measure A}

def sectorFamily {g : Geometry} {J : ℕ} (σ : State g J) (m : Masks) (j : Fin (J+1))
    (hw : 0 < THW072.sectorWeight σ m j) (F : A → Config J) (n : ℕ) (X : A) : ℂ :=
  AFD25.normalizedSector σ m j hw n (F X)

theorem sectorFamily_stronglyMeasurable {g : Geometry} {J : ℕ}
    {O : Set Point} {m : Masks} (σ : State g J) (hm : masksValid g O m)
    (j : Fin (J+1)) (hw : 0 < THW072.sectorWeight σ m j)
    (F : A → Config J) (hF : MeasurePreserving F μ (configLaw g J)) (n : ℕ) :
    StronglyMeasurable (sectorFamily σ m j hw F n) :=
  (normalizedSector_stronglyMeasurable σ hm j hw n).comp_measurable hF.measurable

theorem sectorFamily_memLp {g : Geometry} {J : ℕ} {O : Set Point} {m : Masks}
    (σ : State g J) (hm : masksValid g O m) (j : Fin (J+1))
    (hw : 0 < THW072.sectorWeight σ m j)
    (F : A → Config J) (hF : MeasurePreserving F μ (configLaw g J)) (n : ℕ) :
    MemLp (sectorFamily σ m j hw F n) 2 μ :=
  (AFD25.normalizedSector_memLp σ hm j hw n).comp_measurePreserving hF

theorem sectorFamily_hasSum {g : Geometry} {J : ℕ} {r : ℝ} {O : Set Point} {m : Masks}
    (σ : State g J) (hσ : stateValid r univ σ) (hm : masksValid g O m) (j : Fin (J+1))
    (hw : 0 < THW072.sectorWeight σ m j)
    (F : A → Config J) (hF : MeasurePreserving F μ (configLaw g J)) :
    HasSum (fun n => ‖(sectorFamily_memLp σ hm j hw F hF n).toLp
      (sectorFamily σ m j hw F n)‖ ^ 2) 1 := by
  have hn (n : ℕ) : ‖(sectorFamily_memLp σ hm j hw F hF n).toLp
      (sectorFamily σ m j hw F n)‖ =
      ‖(AFD25.normalizedSector_memLp σ hm j hw n).toLp
        (AFD25.normalizedSector σ m j hw n)‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving (p := 2)
      (AFD25.normalizedSector_memLp σ hm j hw n).aestronglyMeasurable hF)
  simpa only [hn] using AFD25.normalizedSector_hasSum σ hσ hm j hw

omit [MeasurableSpace A] in
theorem sectorFamily_kernel {g : Geometry} {J : ℕ} {r : ℝ} {m : Masks}
    (σ : State g J) (hσ : stateValid r univ σ) (j : Fin (J+1))
    (hw : 0 < THW072.sectorWeight σ m j) (F : A → Config J) (X Y : A) :
    (∑' n, sectorFamily σ m j hw F n X * star (sectorFamily σ m j hw F n Y)) =
      sectorKernel σ m j.val (F X) (F Y) / (THW072.sectorWeight σ m j : ℂ) :=
  AFD25.normalizedSector_kernel σ hσ j hw (F X) (F Y)

end SFLean.Full.W.RESID15
