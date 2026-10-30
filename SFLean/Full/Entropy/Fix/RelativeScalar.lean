module

public import SFLean.Full.Entropy.Mixture
public import SFLean.Full.Entropy.Vendor.GibbsVariational
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

/- Reuses the finite regularization work of ENW016. -/
namespace SFLean.Full.Entropy.Fix.Regularization

noncomputable section

open SFLean.Full.Entropy Filter
open scoped Topology ENNReal

theorem scalarRelative_self (p : ℝ) : scalarRelative p p = 0 := by
  by_cases hp : p = 0
  · simp [scalarRelative, hp]
  · simp [scalarRelative, hp]

theorem scalarRelative_of_pos_right {p q : ℝ} (hq : 0 < q) :
    scalarRelative p q = ENNReal.ofReal (p * Real.log p - p * Real.log q + q - p) := by
  by_cases hp : p = 0
  · simp [scalarRelative, hp]
  · simp only [scalarRelative, hp, hq.ne', ↓reduceIte, Real.log_div hp hq.ne']
    congr 1
    ring

theorem scalarRelative_real_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    0 ≤ p * Real.log p - p * Real.log q + q - p := by
  have h := Vendor.QuantumTrace.negMulLog_le_crossEntropy hp hq
  dsimp only [Real.negMulLog] at h
  linarith

theorem tendsto_scalarRelative_add_pos {α : Type*} {l : Filter α}
    {e : α → ℝ} (he : Tendsto e l (𝓝 0)) {p q : ℝ} (hq : 0 < q)
    (hepos : ∀ᶠ i in l, 0 < e i) :
    Tendsto (fun i => scalarRelative (p + e i) (q + e i)) l
      (𝓝 (scalarRelative p q)) := by
  have hp : Tendsto (fun i => p + e i) l (𝓝 p) := by
    simpa using tendsto_const_nhds.add he
  have hq' : Tendsto (fun i => q + e i) l (𝓝 q) := by
    simpa using tendsto_const_nhds.add he
  have hlog := (Real.continuousAt_log hq.ne').tendsto.comp hq'
  have hmul := Real.continuous_mul_log.continuousAt.tendsto.comp hp
  rw [scalarRelative_of_pos_right hq]
  apply (ENNReal.tendsto_ofReal (((hmul.sub (hp.mul hlog)).add hq').sub hp)).congr'
  filter_upwards [hepos] with i hi
  exact (scalarRelative_of_pos_right (add_pos hq hi)).symm

theorem tendsto_scalarRelative_add_zero {α : Type*} {l : Filter α}
    {e : α → ℝ} (he : Tendsto e l (𝓝 0)) (hepos : ∀ᶠ i in l, 0 < e i)
    {p : ℝ} (hp : 0 < p) :
    Tendsto (fun i => scalarRelative (p + e i) (0 + e i)) l (𝓝 ⊤) := by
  have hp' : Tendsto (fun i => p + e i) l (𝓝 p) := by
    simpa using tendsto_const_nhds.add he
  have hlog : Tendsto (fun i => Real.log (e i)) l atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨he, hepos⟩)
  have hcross : Tendsto (fun i => -(p + e i) * Real.log (e i)) l atTop :=
    hp'.neg.neg_mul_atBot (neg_lt_zero.mpr hp) hlog
  have hfinite := ((Real.continuous_mul_log.continuousAt.tendsto.comp hp').add he).sub hp'
  apply (ENNReal.tendsto_ofReal_atTop.comp (hfinite.add_atTop hcross)).congr'
  filter_upwards [hepos] with i hi
  rw [zero_add, scalarRelative_of_pos_right hi]
  dsimp only [Function.comp_def]
  congr 1
  ring

theorem tendsto_scalarRelative_add {α : Type*} {l : Filter α}
    {e : α → ℝ} (he : Tendsto e l (𝓝 0)) (hepos : ∀ᶠ i in l, 0 < e i)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Tendsto (fun i => scalarRelative (p + e i) (q + e i)) l
      (𝓝 (scalarRelative p q)) := by
  by_cases hq0 : q = 0
  · subst q
    by_cases hp0 : p = 0
    · subst p
      simpa only [scalarRelative_self] using
        (tendsto_const_nhds : Tendsto (fun _ : α => (0 : ℝ≥0∞)) l (𝓝 0))
    · simpa only [scalarRelative, hp0, ↓reduceIte] using
        tendsto_scalarRelative_add_zero he hepos (lt_of_le_of_ne hp (Ne.symm hp0))
  · exact tendsto_scalarRelative_add_pos he (lt_of_le_of_ne hq (Ne.symm hq0)) hepos

end

end SFLean.Full.Entropy.Fix.Regularization
