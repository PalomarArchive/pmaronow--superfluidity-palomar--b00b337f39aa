module

public import SFLean.W.DEDUP07.Basic
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP07
open SFLean.Full.Thermal.Energy

def insertEquiv (n : ℕ) : Config n × Point ≃ᵐ Config (n+1) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Point) 0).symm

theorem insertEquiv_apply (n : ℕ) (z : Config n × Point) :
    insertEquiv n z = Fin.cons z.2 z.1 := by
  simp [insertEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, Fin.insertNth_zero']
  exact ⟨rfl, rfl⟩

theorem insert_preserving (g : Geometry) (n : ℕ) :
    MeasurePreserving (insertEquiv n) ((configLaw g n).prod (pointLaw g))
      (configLaw g (n+1)) := by
  let := SFLean.Full.W.THW008.pointLaw_sigmaFinite g
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g n
  exact (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n+1) => pointLaw g) 0).symm.comp Measure.measurePreserving_swap

theorem integrable_cons {g : Geometry} {n : ℕ} {f : Config (n+1) → ℝ}
    (hf : Integrable f (configLaw g (n+1))) :
    Integrable (fun z : Config n × Point => f (Fin.cons z.2 z.1))
      ((configLaw g n).prod (pointLaw g)) := by
  simpa only [Function.comp_def, insertEquiv_apply] using
    ((insert_preserving g n).integrable_comp_emb (insertEquiv n).measurableEmbedding).mpr hf

theorem integral_cons {g : Geometry} {n : ℕ} {f : Config (n+1) → ℝ}
    (hf : Integrable f (configLaw g (n+1))) :
    (∫ Y, f Y ∂configLaw g (n+1)) =
      ∫ X, ∫ y, f (Fin.cons y X) ∂pointLaw g ∂configLaw g n := by
  let := SFLean.Full.W.THW008.pointLaw_sigmaFinite g
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g n
  rw [← (insert_preserving g n).integral_comp (insertEquiv n).measurableEmbedding]
  simpa only [insertEquiv_apply] using integral_prod
    (fun z : Config n × Point => f (Fin.cons z.2 z.1)) (integrable_cons hf)

theorem scalar_norm_sq_integral {g : Geometry} {n : ℕ} (u : Scalar g n) :
    (∫ X, ‖u X‖^2 ∂configLaw g n) = ‖u‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner u u)]
  exact integral_congr_ae (Eventually.of_forall fun X =>
    norm_sq_eq_re_inner (𝕜 := ℂ) (u X))

theorem potential_congr {g : Geometry} {n : ℕ} {u v : Jet g n}
    (h : ∀ᵐ X ∂configLaw g n, ‖u.1 X‖ = ‖v.1 X‖) (W : Point → ℝ) :
    potential W u = potential W v :=
  integral_congr_ae (h.mono fun X hX => by dsimp only; rw [hX])

theorem potential_mono_of_marginal {g : Geometry} {n : ℕ}
    {u : Jet g n} {v : Jet g (n+1)} {W : Point → ℝ} (hW : boundedField W)
    (hmarg : ∀ᵐ X ∂configLaw g n,
      Integrable (fun y => ‖v.1 (Fin.cons y X)‖^2) (pointLaw g) ∧
      (∫ y, ‖v.1 (Fin.cons y X)‖^2 ∂pointLaw g) = ‖u.1 X‖^2) :
    potential W u ≤ potential W v := by
  obtain ⟨M, hM, hb⟩ := hW.2
  have hmeas : Measurable (fun Y : Config (n+1) => particleSum W (Fin.tail Y)) := by
    apply Finset.measurable_sum
    intro i _
    exact hW.1.comp (measurable_pi_apply i.succ)
  have hold : Integrable (fun Y : Config (n+1) =>
      particleSum W (Fin.tail Y)*‖v.1 Y‖^2) (configLaw g (n+1)) := by
    apply (Lp.memLp v.1).norm.integrable_sq.bdd_mul (c := (n : ℝ)*M)
      hmeas.aestronglyMeasurable
    exact Eventually.of_forall fun Y => by
      unfold particleSum
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => (hb _).1)]
      exact (Finset.sum_le_sum fun i _ => (hb (Fin.tail Y i)).2).trans_eq (by simp)
  have he : (∫ Y, particleSum W (Fin.tail Y)*‖v.1 Y‖^2 ∂configLaw g (n+1)) =
      potential W u := by
    rw [integral_cons hold]
    apply integral_congr_ae
    filter_upwards [hmarg] with X hX
    simp only [Fin.tail_cons]
    rw [integral_const_mul, hX.2]
  rw [← he]
  apply integral_mono hold (SFLean.Full.W.THW021.PotentialIntegrabilityStatement_holds
    g (n+1) W hW v)
  intro Y
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  change (∑ i : Fin n, W (Y i.succ)) ≤ ∑ i : Fin (n+1), W (Y i)
  rw [Fin.sum_univ_succ]
  exact le_add_of_nonneg_left (hb (Y 0)).1

end SFLean.Full.W.DEDUP07
