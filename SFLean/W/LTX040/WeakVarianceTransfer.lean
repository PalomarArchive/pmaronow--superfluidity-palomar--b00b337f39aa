module

public import SFLean.Full.Torus.LimitAssembly
public import SFLean.W.LTX040.MomentTransfer

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.LTX040

open SFLean.Full.Defs.Paths

/-- The two normalizations agree on the physical parameter range. -/
theorem normalizedLaw_eq_scaledLaw
    (N : ℕ) (L a T ρ : ℝ) (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ)
    (hW : Measurable (winding N ⟨L, hL⟩)) :
    SFLean.Full.Torus.normalizedLaw N L a T ρ =
      SFLean.Full.Winding.scaledLaw N ⟨L, hL⟩ a ⟨T⁻¹, inv_pos.mpr hT⟩
        (Real.sqrt (T⁻¹ * ρ * L))⁻¹ := by
  have hq : 0 ≤ T⁻¹ * ρ * L := (mul_pos (mul_pos (inv_pos.mpr hT) hρ) hL).le
  have he : ((1 / T) * ρ * L) ^ (-(1 / 2 : ℝ)) =
      (Real.sqrt (T⁻¹ * ρ * L))⁻¹ := by
    rw [one_div, Real.rpow_neg hq, ← Real.sqrt_eq_rpow]
  rw [SFLean.Full.Torus.normalizedLaw, SFLean.Full.Torus.physicalLaw,
    dite_eq_left ⟨hL, hT⟩, Measure.map_map (by fun_prop) hW]
  simp only [he, SFLean.Full.Winding.scaledLaw, Function.comp_def]
  rfl

/-- The frozen thermodynamic transfer statement, including every strict subsequence. -/
theorem WeakVarianceTransferStatement_holds :
    SFLean.Full.Torus.WeakVarianceTransferStatement := by
  intro hupper hmain a T ρ ha hT hρ N L htherm hgood φ ν hφ hν hc u
  let : IsProbabilityMeasure ν := hν
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hφ.tendsto_atTop.eventually hgood)
  have hphysical (k : ℕ) := hK (k + K) (Nat.le_add_left K k)
  let Ns : ℕ → ℕ := fun k => N (φ (k + K))
  let Ls : ℕ → Length := fun k => ⟨L (φ (k + K)), (hphysical k).2.1⟩
  let β : Duration := ⟨T⁻¹, inv_pos.mpr hT⟩
  have hstd (k : ℕ) : SFLean.Full.Winding.Std (Ns k) (Ls k) a := by
    refine ⟨(hphysical k).1, ha, ?_⟩
    obtain ⟨_, hcfg⟩ := (hphysical k).2.2
    exact hcfg
  have hindex : Tendsto (fun k => φ (k + K)) atTop atTop :=
    hφ.tendsto_atTop.comp (tendsto_add_atTop_nat K)
  have htherm' : SFLean.Full.Winding.thermodynamic Ns Ls ρ :=
    ⟨(tendsto_natCast_atTop_iff.mp htherm.1).comp hindex,
      htherm.2.1.comp hindex,
      (SFLean.Full.Torus.thermodynamic_density htherm).comp hindex⟩
  obtain ⟨C, hC, hbound⟩ := (hupper a ρ β hρ Ns Ls hstd htherm').2 4 (by norm_num)
  have hreg (k : ℕ) := (hmain (Ns k) (Ls k) a β (hstd k)).1
  let r : ℕ → ℝ := fun k => (Real.sqrt (β.val * ρ * (Ls k).val))⁻¹
  have hsm (k : ℕ) : Measurable (SFLean.Full.Winding.scaledWinding (Ns k) (Ls k) (r k)) := by
    unfold SFLean.Full.Winding.scaledWinding
    exact (measurable_const : Measurable (fun _ : Sample (Ns k) (Ls k) => r k)).smul
      (hreg k).2.2.2.1
  let μ : ℕ → Measure R3 :=
    fun k => SFLean.Full.Torus.normalizedLaw (Ns k) (Ls k).val a T ρ
  have heq (k : ℕ) : μ k =
      SFLean.Full.Winding.scaledLaw (Ns k) (Ls k) a β (r k) :=
    normalizedLaw_eq_scaledLaw (Ns k) (Ls k).val a T ρ (Ls k).property hT hρ
      (hreg k).2.2.2.1
  have hprob (k : ℕ) : IsProbabilityMeasure (μ k) := by
    rw [heq k, SFLean.Full.Winding.scaledLaw]
    let := (hreg k).2.2.1
    infer_instance
  let : ∀ k, IsProbabilityMeasure (μ k) := hprob
  have hb (k : ℕ) : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 4) ∂μ k ≤ ENNReal.ofReal C := by
    rw [heq k, SFLean.Full.Winding.scaledLaw, lintegral_map (by fun_prop) (hsm k)]
    simpa only [SFLean.Full.Winding.radialMoment, Real.rpow_ofNat] using hbound k
  have hc' : SFLean.Full.Winding.weaklyConverges μ ν := by
    intro f
    exact (hc f).comp (tendsto_add_atTop_nat K)
  obtain ⟨hmem, hvar⟩ := directional_variance_tendsto μ ν hc' C hC hb u
  exact ⟨hmem, (tendsto_add_atTop_iff_nat K).mp hvar⟩

end SFLean.Full.W.LTX040
