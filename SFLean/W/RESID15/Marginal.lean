module

public import SFLean.W.RESID15.ProductVectors

@[expose] public section

noncomputable section
open Classical MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID15
open SFLean.Full.Entropy SFLean.Full.Thermal.Energy

theorem rawGram_pair {A : Type*} [MeasurableSpace A] (μ : Measure A) [SigmaFinite μ]
    (f : ℕ → A → ℂ) (hLp : ∀ n, MemLp (f n) 2 μ)
    (hs : Summable (fun n => ‖(hLp n).toLp (f n)‖ ^ 2)) (u z : Lp ℂ 2 μ) :
    (∑' n, inner ℂ u ((hLp n).toLp (f n)) * inner ℂ ((hLp n).toLp (f n)) z) =
      ∫ X : A × A, star (u X.1) * (∑' n, f n X.1 * star (f n X.2)) * z X.2
        ∂μ.prod μ := by
  rw [gramPair_integral _ hs]
  have hc := ae_all_iff.mpr (fun n => (hLp n).coeFn_toLp)
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc,
    Measure.quasiMeasurePreserving_snd.ae hc] with X hX hY
  rw [show (∑' n, (hLp n).toLp (f n) X.1 * star ((hLp n).toLp (f n) X.2)) =
      ∑' n, f n X.1 * star (f n X.2) from tsum_congr (fun n => by rw [hX n, hY n])]

theorem gramPair_summable {A I : Type*} [MeasurableSpace A] {μ : Measure A}
    (v : I → Lp ℂ 2 μ) (hv : Summable (fun i => ‖v i‖ ^ 2)) (u z : Lp ℂ 2 μ) :
    Summable (fun i => inner ℂ u (v i) * inner ℂ (v i) z) := by
  apply Summable.of_norm_bounded (hv.mul_left (‖u‖ * ‖z‖))
  intro i
  rw [norm_mul]
  calc
    _ ≤ (‖u‖ * ‖v i‖) * (‖v i‖ * ‖z‖) :=
      mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
theorem marginal_of_gram_coefficients {g : Geometry} {i : ℕ}
    [SigmaFinite (configLaw g i)]
    {B : Type*} [MeasurableSpace B] (ν : Measure B) [SigmaFinite ν]
    [MeasureTheory.IsSeparable ν]
    (U : Scalar g i →ₗᵢ[ℂ] Hilbert ℕ) (V : Lp ℂ 2 ν →ₗᵢ[ℂ] Hilbert ℕ)
    (f : ℕ → Config i × B → ℂ) (hf : ∀ n, StronglyMeasurable (f n))
    (hLp : ∀ n, MemLp (f n) 2 ((configLaw g i).prod ν))
    (hs : HasSum (fun n => ‖(hLp n).toLp (f n)‖ ^ 2) 1)
    {ρ : State g i} (hρ : spectralStateValid ρ)
    (hker : ∀ᵐ X ∂configLaw g i, ∀ᵐ Y ∂configLaw g i,
      stateKernel ρ X Y = ∫ Z, ∑' n, f n (X,Z) * star (f n (Y,Z)) ∂ν)
    (T : Operator (ℕ × ℕ)) (e : (ℕ × ℕ) ≃ (ℕ × ℕ))
    (hT : ∀ a b : ℕ × ℕ,
      inner ℂ (coordinateBasis _ (e.symm a)) (T (coordinateBasis _ (e.symm b))) =
        ∑' n, inner ℂ (productVector (configLaw g i) ν (frame U a.1) (frame V a.2))
          ((hLp n).toLp (f n)) *
          inner ℂ ((hLp n).toLp (f n))
            (productVector (configLaw g i) ν (frame U b.1) (frame V b.2))) :
    Marginal e T (isometricImage U (THX002.stateOperator ρ)) := by
  let w : ℕ × ℕ → Scalar g i := fun t =>
    component (configLaw g i) ν V (f t.1) (hf t.1) (hLp t.1) t.2
  have hw : HasSum (fun t => ‖w t‖ ^ 2) 1 :=
    components_square (configLaw g i) ν V f hf hLp hs
  have hk : ∀ᵐ X ∂configLaw g i, ∀ᵐ Y ∂configLaw g i,
      stateKernel ρ X Y = ∑' t, w t X * star (w t Y) := by
    filter_upwards [hker, components_kernel (configLaw g i) ν V f hf hLp hs]
      with X hX hcX
    filter_upwards [hX, hcX] with Y hY hcY
    exact hY.trans hcY.symm
  intro a b
  rw [image_coefficient, THX002.stateOperator_pair hρ,
    statePair_eq_gramPair w hw.summable hρ hk]
  have ht := gramPair_summable w hw.summable (frame U a) (frame U b)
  rw [ht.tsum_prod]
  rw [← ht.tsum_comm]
  apply tsum_congr
  intro k
  rw [hT (a,k) (b,k)]
  apply tsum_congr
  intro n
  have hl := component_pair (configLaw g i) ν V (hf n) (hLp n) (frame U a) k
  have hr := component_pair (configLaw g i) ν V (hf n) (hLp n) (frame U b) k
  change inner ℂ (frame U a) (w (n,k)) * inner ℂ (w (n,k)) (frame U b) = _
  rw [hl, ← inner_conj_symm (w (n,k)) (frame U b), hr, inner_conj_symm]

end SFLean.Full.W.RESID15
