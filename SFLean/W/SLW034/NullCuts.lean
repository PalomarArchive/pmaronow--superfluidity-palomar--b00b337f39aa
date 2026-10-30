module

public import SFLean.Full.Slabs.LawNodes

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW034

open SFLean.Full.Slabs SFLean.Full.Defs.Paths

theorem nullCuts_of_sFinite {N : ℕ} {X : Type} [TopologicalSpace X]
    [MeasurableSpace X] (G : Gas N X) (β δ : Duration)
    [SFinite (cutBase G β δ)] :
    (cutLaw G β δ) {c | ∃ j, kernelMass G (slabDuration β δ j)
      (adjacentCuts β δ j c) = 0} = 0 := by
  classical
  rw [cutLaw, withDensity_apply']
  apply le_antisymm _ bot_le
  calc
    _ ≤ ∫⁻ _ in {c | ∃ j, kernelMass G (slabDuration β δ j)
        (adjacentCuts β δ j c) = 0}, (0 : ℝ≥0∞) ∂cutBase G β δ := by
      apply setLIntegral_mono measurable_const
      rintro c ⟨j, hj⟩
      have hp : (∏ k, kernelMass G (slabDuration β δ k)
          (adjacentCuts β δ k c)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) hj
      simp [cutDensity, hp]
    _ = 0 := by simp

theorem startLaw_finite (N : ℕ) (L : Length) : IsFiniteMeasure (startLaw N L) := by
  let : IsFiniteMeasureOnCompacts euclideanLebesgue := by
    unfold euclideanLebesgue
    infer_instance
  let : IsFiniteMeasureOnCompacts (configurationLebesgue N) := by
    unfold configurationLebesgue
    infer_instance
  let box : Set R3 := (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm ''
    Set.pi Set.univ (fun _ : Fin 3 => Icc (0 : ℝ) L.val)
  have hbox : IsCompact box :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).image
      (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.continuous
  have hK : IsCompact (Set.pi Set.univ (fun _ : Fin N => box)) :=
    isCompact_univ_pi (fun _ => hbox)
  have hs : fundamentalCube N L ⊆ Set.pi Set.univ (fun _ : Fin N => box) := by
    intro X hX i _
    refine ⟨fun c => X i c, ?_, ?_⟩
    · intro c _
      exact ⟨(hX i c).1, (hX i c).2.le⟩
    · rfl
  apply isFiniteMeasure_restrict.mpr
  exact ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono hs)

theorem torus_cutMeasure_finite (N : ℕ) (L : Length) (a : ℝ) :
    IsFiniteMeasure (cutMeasure (torusGas N L a)) := by
  let := startLaw_finite N L
  let : IsFiniteMeasure (torusLebesgue N L) := by
    unfold torusLebesgue
    infer_instance
  unfold cutMeasure torusGas
  infer_instance

theorem container_cutMeasure_sigmaFinite (N : ℕ) (L : Length) (a : ℝ)
    (Ω : Set R3) (x₀ : R3) : SigmaFinite (cutMeasure (containerGas N L a Ω x₀)) := by
  let : SigmaFinite euclideanLebesgue := by
    unfold euclideanLebesgue
    infer_instance
  unfold cutMeasure containerGas configurationLebesgue
  infer_instance

theorem NullCutsStatement_holds : SFLean.Full.Slabs.NullCutsStatement := by
  constructor
  · intro N L a _ β δ _
    let := torus_cutMeasure_finite N L a
    let : SigmaFinite (cutBase (torusGas N L a) β δ) := by
      unfold cutBase
      infer_instance
    exact nullCuts_of_sFinite _ β δ
  · intro N L a Ω x₀ _ β δ _
    let := container_cutMeasure_sigmaFinite N L a Ω x₀
    let : SigmaFinite (cutBase (containerGas N L a Ω x₀) β δ) := by
      unfold cutBase
      infer_instance
    exact nullCuts_of_sFinite _ β δ

end SFLean.Full.W.SLW034
