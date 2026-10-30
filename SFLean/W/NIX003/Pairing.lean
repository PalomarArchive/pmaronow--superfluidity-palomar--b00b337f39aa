module

public import SFLean.W.NIX003.Analysis

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.NIX003
open SFLean.Full.Operators SFLean.Full.Normal

theorem asL2_inner_left {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) (g : Lp ℂ 2 μ) :
    inner ℂ (asL2 μ f) g = ∫ x, star (f x) * g x ∂μ := by
  rw [asL2_eq_toLp hf]
  simpa only [Lp.toLp_coeFn] using toLp_inner hf (Lp.memLp g)

theorem asL2_inner_right {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) {g : α → ℂ} (hg : MemLp g 2 μ) :
    inner ℂ f (asL2 μ g) = ∫ x, star (f x) * g x ∂μ := by
  rw [asL2_eq_toLp hg]
  simpa only [Lp.toLp_coeFn] using toLp_inner (Lp.memLp f) hg

theorem insertionFunction_insert (n : ℕ) (L : Length) (a : ℝ) (p : Fin 3 → ℤ)
    (f : TorusL2 n L) (X : Configuration n L) (y : Torus L) :
    insertionFunction n L a p f (insert X y) = f X * insertionWeight n L a p (X, y) := by
  unfold insertionFunction orbitalFunction insertionWeight
  have ht : tailConfiguration (insert X y) = X := rfl
  rw [ht]
  simp only [SFLean.Full.Normal.insert, Fin.cons_zero, mul_assoc]

theorem insertion_pairing_product (n : ℕ) (L : Length) (a : ℝ) (p : Fin 3 → ℤ)
    (f : TorusL2 n L) (u : TorusL2 (n + 1) L) :
    (∫ z : Configuration n L × Torus L,
      star (f z.1 * insertionWeight n L a p z) * u (insert z.1 z.2)
        ∂(torusLaw n L).prod (singleLaw L)) =
      ∫ X, star (f X) * coefficient n L a p u X ∂torusLaw n L := by
  letI := singleLaw_finite L
  letI := SFLean.Full.W.OPW009.torusLaw_finite n L
  have h := fiber_pairing (insertionWeight_measurable n L a p)
    (insertionWeight_memLp n L a p) (insertionWeight_sq_integral_le n L a p)
    (Lp.memLp f) ((Lp.memLp u).comp_measurePreserving (insert_measurePreserving n L))
  refine h.trans ?_
  apply integral_congr_ae
  filter_upwards with X
  rw [coefficient_integral]
  rfl

theorem insertion_pairing (n : ℕ) (L : Length) (a : ℝ) (p : Fin 3 → ℤ)
    (f : TorusL2 n L) (u : TorusL2 (n + 1) L) :
    (∫ Z, star (insertionFunction n L a p f Z) * u Z ∂torusLaw (n + 1) L) =
      ∫ X, star (f X) * coefficient n L a p u X ∂torusLaw n L := by
  calc
    (∫ Z, star (insertionFunction n L a p f Z) * u Z ∂torusLaw (n + 1) L) =
        ∫ z : Configuration n L × Torus L,
          star (insertionFunction n L a p f (insert z.1 z.2)) * u (insert z.1 z.2)
            ∂(torusLaw n L).prod (singleLaw L) :=
      ((insert_measurePreserving n L).integral_comp (insertEquiv n L).measurableEmbedding
        (fun Z => star (insertionFunction n L a p f Z) * u Z)).symm
    _ = ∫ z : Configuration n L × Torus L,
        star (f z.1 * insertionWeight n L a p z) * u (insert z.1 z.2)
          ∂(torusLaw n L).prod (singleLaw L) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [insertionFunction_insert]
    _ = _ := insertion_pairing_product n L a p f u

theorem insertion_inner (n : ℕ) (L : Length) (a : ℝ) (p : Fin 3 → ℤ)
    (f : TorusL2 n L) (u : TorusL2 (n + 1) L) :
    inner ℂ (asL2 (torusLaw (n + 1) L) (insertionFunction n L a p f)) u =
      inner ℂ f (asL2 (torusLaw n L) (coefficient n L a p u)) :=
  (asL2_inner_left (insertionFunction_memLp n L a p f) u).trans
    ((insertion_pairing n L a p f u).trans
      (asL2_inner_right f (coefficient_memLp n L a p u)).symm)

end SFLean.Full.W.NIX003
