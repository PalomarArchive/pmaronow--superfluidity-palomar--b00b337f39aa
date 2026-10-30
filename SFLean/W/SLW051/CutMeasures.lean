module

public import SFLean.Full.Slabs.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace SFLean.Full.W.SLW051
open SFLean.Full.Slabs SFLean.Full.Defs.Paths

lemma configurationLebesgue_sigmaFinite (N : ℕ) : SigmaFinite (configurationLebesgue N) := by
  unfold configurationLebesgue euclideanLebesgue
  infer_instance

lemma startLaw_finite (N : ℕ) (L : Length) : IsFiniteMeasure (startLaw N L) := by
  have : IsLocallyFiniteMeasure (configurationLebesgue N) := by
    unfold configurationLebesgue euclideanLebesgue
    infer_instance
  unfold startLaw
  apply isFiniteMeasure_restrict.mpr
  apply ne_of_lt
  apply Bornology.IsBounded.measure_lt_top
  rw [isBounded_iff_forall_norm_le]
  refine ⟨3 * L.val, fun x hx => ?_⟩
  have hL := L.property
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · calc
      ∑ c, ‖x i c‖ ^ 2 ≤ ∑ _ : Fin 3, L.val ^ 2 := by
        gcongr with c
        rw [Real.norm_eq_abs, abs_of_nonneg (hx i c).1]
        exact (hx i c).2.le
      _ ≤ (3 * L.val) ^ 2 := by simp; nlinarith [sq_nonneg L.val]

lemma torus_cutLaw_sFinite (N : ℕ) (L : Length) (a : ℝ) (β δ : Duration) :
    SFinite (cutLaw (torusGas N L a) β δ) := by
  have := startLaw_finite N L
  have : IsFiniteMeasure (torusLebesgue N L) := by
    unfold torusLebesgue
    infer_instance
  unfold cutLaw cutBase cutMeasure
  change SFinite ((Measure.pi (fun _ : Fin (slabCount β δ) =>
    (torusLebesgue N L).restrict (allowed N L a))).withDensity _)
  infer_instance

lemma container_cutLaw_sFinite (N : ℕ) (L : Length) (a : ℝ)
    (Ω : Set R3) (x₀ : R3) (β δ : Duration) :
    SFinite (cutLaw (containerGas N L a Ω x₀) β δ) := by
  have := configurationLebesgue_sigmaFinite N
  unfold cutLaw cutBase cutMeasure
  change SFinite ((Measure.pi (fun _ : Fin (slabCount β δ) =>
    (configurationLebesgue N).restrict (containerAllowed N L a Ω))).withDensity _)
  infer_instance

end SFLean.Full.W.SLW051
