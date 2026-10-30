module

public import SFLean.W.NIX003.FiberL2

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.NIX003
open SFLean.Full.Operators SFLean.Full.Normal

def insertionWeight (n : ℕ) (L : Length) (a : ℝ) (p : Fin 3 → ℤ)
    (z : Configuration n L × Torus L) : ℂ :=
  (orbital n L a z.1 z.2 : ℂ) * character L p z.2

theorem insertionWeight_measurable (n : ℕ) (L : Length) (a : ℝ) (p : Fin 3 → ℤ) :
    Measurable (insertionWeight n L a p) :=
  (Complex.measurable_ofReal.comp (orbital_measurable n L a)).mul
    ((character_measurable L p).comp measurable_snd)

theorem insertionWeight_memLp (n : ℕ) (L : Length) (a : ℝ) (p : Fin 3 → ℤ)
    (X : Configuration n L) :
    MemLp (fun y => insertionWeight n L a p (X, y)) 2 (singleLaw L) := by
  apply (orbital_memLp n L a X).congr_norm
    (((insertionWeight_measurable n L a p).comp measurable_prodMk_left
      ).aestronglyMeasurable)
  filter_upwards with y
  simp [insertionWeight, norm_mul, character_norm]

theorem insertionWeight_sq_integral_le (n : ℕ) (L : Length) (a : ℝ)
    (p : Fin 3 → ℤ) (X : Configuration n L) :
    (∫ y, ‖insertionWeight n L a p (X, y)‖ ^ 2 ∂singleLaw L) ≤ 1 := by
  simpa only [insertionWeight, norm_mul, character_norm, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs] using orbital_sq_integral_le n L a X

theorem coefficient_integral (n : ℕ) (L : Length) (a : ℝ) (p : Fin 3 → ℤ)
    (u : TorusL2 (n + 1) L) (X : Configuration n L) :
    coefficient n L a p u X =
      ∫ y, star (insertionWeight n L a p (X, y)) * u (insert X y) ∂singleLaw L := by
  simp only [coefficient, insertionWeight, star_mul, Complex.star_def, Complex.conj_ofReal]
  apply integral_congr_ae
  filter_upwards with y
  ring

theorem coefficient_memLp (n : ℕ) (L : Length) (a : ℝ) (p : Fin 3 → ℤ)
    (u : TorusL2 (n + 1) L) :
    MemLp (coefficient n L a p u) 2 (torusLaw n L) := by
  letI := singleLaw_finite L
  letI := SFLean.Full.W.OPW009.torusLaw_finite n L
  have hU := (Lp.memLp u).comp_measurePreserving (insert_measurePreserving n L)
  have h := fiberIntegral_memLp (insertionWeight_measurable n L a p)
    (insertionWeight_memLp n L a p) (insertionWeight_sq_integral_le n L a p) hU
  change MemLp (fun X => coefficient n L a p u X) 2 (torusLaw n L)
  simpa only [Function.comp_apply, ← coefficient_integral] using h

theorem split_measurePreserving (n : ℕ) (L : Length) :
    MeasurePreserving
      (fun Z : Configuration (n + 1) L => (tailConfiguration Z, Z 0))
      (torusLaw (n + 1) L) ((torusLaw n L).prod (singleLaw L)) := by
  letI := singleLaw_finite L
  have h := measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => singleLaw L) 0
  change MeasurePreserving (fun Z : Configuration (n + 1) L => (Fin.tail Z, Z 0))
    (torusLaw (n + 1) L) ((torusLaw n L).prod (singleLaw L))
  simpa [torusLaw, singleLaw, MeasurableEquiv.piFinSuccAbove,
    Fin.insertNthEquiv, Function.comp_def] using Measure.measurePreserving_swap.comp h

def insertEquiv (n : ℕ) (L : Length) :
    (Configuration n L × Torus L) ≃ᵐ Configuration (n + 1) L where
  toFun z := insert z.1 z.2
  invFun Z := (tailConfiguration Z, Z 0)
  left_inv z := by rfl
  right_inv Z := by
    funext i
    cases i using Fin.cases <;> rfl
  measurable_toFun := (insert_measurePreserving n L).measurable
  measurable_invFun := (split_measurePreserving n L).measurable

def insertionFunction (n : ℕ) (L : Length) (a : ℝ) (p : Fin 3 → ℤ)
    (f : TorusL2 n L) (Z : Configuration (n + 1) L) : ℂ :=
  f (tailConfiguration Z) * orbitalFunction n L a Z * character L p (Z 0)

theorem insertionFunction_memLp (n : ℕ) (L : Length) (a : ℝ) (p : Fin 3 → ℤ)
    (f : TorusL2 n L) :
    MemLp (insertionFunction n L a p f) 2 (torusLaw (n + 1) L) := by
  letI := singleLaw_finite L
  letI := SFLean.Full.W.OPW009.torusLaw_finite n L
  have h := synthesis_memLp (insertionWeight_measurable n L a p)
    (insertionWeight_memLp n L a p) (insertionWeight_sq_integral_le n L a p)
    (Lp.memLp f)
  have h' := h.comp_measurePreserving (split_measurePreserving n L)
  change MemLp (fun Z => f (tailConfiguration Z) *
    (orbital n L a (tailConfiguration Z) (Z 0) : ℂ) * character L p (Z 0))
    2 (torusLaw (n + 1) L)
  simpa only [Function.comp_def, insertionWeight, mul_assoc]
    using h'

theorem trialFunction_memLp (n : ℕ) (L : Length) (a : ℝ) (k : ℕ) (p : Fin 3 → ℤ) :
    MemLp (trialFunction n L a k p) 2 (torusLaw (n + 1) L) :=
  insertionFunction_memLp n L a p (scalar (eigenJet n L a k))

theorem asL2_eq_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : MemLp f 2 μ) : asL2 μ f = hf.toLp f := by
  simp only [asL2, dif_pos hf]

end SFLean.Full.W.NIX003
