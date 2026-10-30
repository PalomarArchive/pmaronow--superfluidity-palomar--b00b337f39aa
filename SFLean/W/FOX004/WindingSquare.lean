module

public import SFLean.Full.Operators.Fix.PathSplits
public import SFLean.W.SLW004.Torus
public import SFLean.W.PATH024.Geometry
public import SFLean.W.PATH030.TorusBridge

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.FOX004
open SFLean.Full.Defs.Paths

/-- The Gaussian bridge bound remains finite after integrating the initial configuration. -/
theorem rawBose_winding_norm_sq_integrable (N : ℕ) (L : Length) (a : ℝ)
    (β : Duration) :
    Integrable (fun s => ‖winding N L s‖ ^ 2) (rawBose N L a β) := by
  let F : Sample N L → ℝ≥0∞ := fun s => ENNReal.ofReal (‖winding N L s‖ ^ 2)
  have hF : Measurable F :=
    ((SLW004.measurable_winding N L).norm.pow_const 2).ennreal_ofReal
  obtain ⟨B, hB, hb⟩ := SLW004.torus_bridge_moment N L β
  have hπ (π : Equiv.Perm (Fin N)) :
      (∫⁻ s, F s ∂Measure.sum (fun k : Sector N => sectorLaw N L β π k)) ≤
        B * startLaw N L univ := by
    rw [PATH030.sector_sum_bind,
      Measure.lintegral_bind (PATH030.measurable_permutationKernel N L β π).aemeasurable
        hF.aemeasurable]
    calc
      _ = ∫⁻ X, ∫⁻ x, F (⟨π, π.bijective⟩, x)
          ∂torusBridge N L β X (fun i => X (π i)) ∂startLaw N L := by
        apply lintegral_congr
        intro X
        exact lintegral_map hF (measurable_const.prodMk measurable_id)
      _ ≤ ∫⁻ _X : Start N, B ∂startLaw N L :=
        lintegral_mono fun X => hb X (fun i => X (π i)) ⟨π, π.bijective⟩
      _ = _ := lintegral_const _
  have htotal :
      (∫⁻ s, F s ∂Measure.sum (fun π : Equiv.Perm (Fin N) =>
        Measure.sum (fun k : Sector N => sectorLaw N L β π k))) < ⊤ := by
    rw [lintegral_sum_measure, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun π _ => (hπ π).trans_lt
      (ENNReal.mul_lt_top hB.lt_top (PATH024.startLaw_finite N L))
  have hfinite : (∫⁻ s, F s ∂rawBose N L a β) < ⊤ := by
    rw [rawBose, lintegral_smul_measure]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by positivity))
      ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt htotal)
  exact (lintegral_ofReal_ne_top_iff_integrable
    ((SLW004.measurable_winding N L).norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun s => sq_nonneg _)).mp hfinite.ne

theorem TorusWindingSquareStatementV2_holds :
    SFLean.Full.Operators.Fix.TorusWindingSquareStatementV2 := by
  intro N _hN L a T _ha _hne
  change Integrable (fun s => winding N L s 0 ^ 2)
    (rawBose N L a (SFLean.Full.Operators.Fix.duration T))
  have hm : Measurable (fun s : Sample N L => winding N L s 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable.comp
      (SLW004.measurable_winding N L)
  apply (rawBose_winding_norm_sq_integrable N L a
    (SFLean.Full.Operators.Fix.duration T)).mono_nonneg
      (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun s => sq_nonneg _)
  apply ae_of_all
  intro s
  simpa only [Real.norm_eq_abs, sq_abs] using
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (PiLp.norm_apply_le (winding N L s) 0)

end SFLean.Full.W.FOX004
