module

public import SFLean.W.RESID15.Marginal

@[expose] public section

noncomputable section
open Classical MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID15
open SFLean.Full.Entropy

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SigmaFinite μ] [SigmaFinite ν]

theorem coefficients_of_gram (u : ℕ → Lp ℂ 2 μ) (v : ℕ → Lp ℂ 2 ν)
    (f : ℕ → A × B → ℂ) (hLp : ∀ n, MemLp (f n) 2 (μ.prod ν))
    (hs : Summable (fun n => ‖(hLp n).toLp (f n)‖ ^ 2))
    (K : A × B → A × B → ℂ) (w : ℝ) (_hw : 0 < w)
    (hgram : ∀ X Y, (∑' n, f n X * star (f n Y)) = (w : ℂ)⁻¹ * K X Y)
    (T : Operator (ℕ × ℕ)) (e : (ℕ × ℕ) ≃ (ℕ × ℕ))
    (hrep : ∀ a b : ℕ × ℕ,
      inner ℂ (coordinateBasis _ (e.symm a)) (T (coordinateBasis _ (e.symm b))) =
        (w : ℂ)⁻¹ * ∫ Z : (A × B) × (A × B),
          star (u a.1 Z.1.1 * v a.2 Z.1.2) * K Z.1 Z.2 *
            (u b.1 Z.2.1 * v b.2 Z.2.2) ∂(μ.prod ν).prod (μ.prod ν)) :
    ∀ a b : ℕ × ℕ,
      inner ℂ (coordinateBasis _ (e.symm a)) (T (coordinateBasis _ (e.symm b))) =
        ∑' n, inner ℂ (productVector μ ν (u a.1) (v a.2)) ((hLp n).toLp (f n)) *
          inner ℂ ((hLp n).toLp (f n)) (productVector μ ν (u b.1) (v b.2)) := by
  intro a b
  rw [hrep, rawGram_pair (μ.prod ν) f hLp hs, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (productVector_coe μ ν (u a.1) (v a.2)),
    Measure.quasiMeasurePreserving_snd.ae (productVector_coe μ ν (u b.1) (v b.2))]
    with Z hZ hY
  rw [hZ, hY, hgram]
  ring

theorem integral_swap_pairs (F : ((A × B) × (A × B)) → ℂ)
    (_hF : Integrable F ((μ.prod ν).prod (μ.prod ν))) :
    (∫ Z : (B × A) × (B × A), F ((Z.1.2,Z.1.1),(Z.2.2,Z.2.1))
      ∂(ν.prod μ).prod (ν.prod μ)) =
      ∫ Z, F Z ∂(μ.prod ν).prod (μ.prod ν) := by
  have h := (Measure.measurePreserving_swap (μ := ν) (ν := μ)).prod
    (Measure.measurePreserving_swap (μ := ν) (ν := μ))
  let e : (B × A) ≃ᵐ (A × B) := MeasurableEquiv.prodComm
  exact h.integral_comp (e.prodCongr e).measurableEmbedding F

end SFLean.Full.W.RESID15
