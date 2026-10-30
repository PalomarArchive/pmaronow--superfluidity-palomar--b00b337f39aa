module

public import SFLean.Full.Cycles.DeletionNodes
public import SFLean.W.CYW005.FiniteLaws

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.CYW005
open SFLean.Full.Defs.Paths SFLean.Full.Cycles

theorem delete_path_continuous {N : ℕ} (L : Length)
    (π : Equiv.Perm (Fin N)) (i : Fin N) : Continuous (deletePath L π i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ConfigurationPath N L × Time =>
    fun j => p.1 p.2 (complementLabels π i j).val)
  fun_prop

theorem MarkedDeletionStatement_holds : MarkedDeletionStatement := by
  intro horbit hlabels hstart heuclidean htorus hkernel hsplit hrepresentative
    hjoin hconcat hproduct hdomain hdelete N L a β π i F hF
  let ν := permutationPathLaw (N - cycleLength π i) L β (complementPermutation π i)
  let T := survives (N - cycleLength π i) L a
  let P : ConfigurationPath N L → Loop L × ConfigurationPath (N - cycleLength π i) L :=
    fun x => (cycleLoop L π i x, deletePath L π i x)
  let G : Loop L × ConfigurationPath (N - cycleLength π i) L → ℝ≥0∞ :=
    fun p => F p.1 * T.indicator (fun _ => 1) p.2
  have hT : MeasurableSet T := (hdomain.1 _ L a).2.measurableSet
  have hG : Measurable G :=
    (hF.comp measurable_fst).mul ((measurable_const.indicator hT).comp measurable_snd)
  have hP : Measurable P := (cycle_loop_measurable hjoin L π i).prodMk
    (delete_path_continuous L π i).measurable
  have : SFinite ν := permutation_path_sfinite hkernel _ L β _
  calc
    markedIntegral N L a β π i F =
        ∫⁻ x in survives N L a, G (P x) ∂permutationPathLaw N L β π := by
      apply setLIntegral_congr_fun (hdomain.1 N L a).2.measurableSet
      intro x hx
      have hd : deletePath L π i x ∈ T := hdelete N L a π i x hx
      simp only [G, P, Set.indicator_of_mem hd, mul_one]
    _ ≤ ∫⁻ x, G (P x) ∂permutationPathLaw N L β π :=
      setLIntegral_le_lintegral _ _
    _ = ∫⁻ p, G p ∂(permutationPathLaw N L β π).map P :=
      (lintegral_map hG hP).symm
    _ = ∫⁻ p, G p
        ∂(loopBridge L (multipleDuration (cycleLength π i) (cycle_length_pos π i) β)).prod ν := by
      rw [hproduct horbit hlabels hstart heuclidean htorus hkernel hsplit hrepresentative
        hjoin hconcat N L β π i]
    _ = (∫⁻ γ, F γ
        ∂loopBridge L (multipleDuration (cycleLength π i) (cycle_length_pos π i) β)) * ν T := by
      rw [lintegral_prod_mul hF.aemeasurable (measurable_const.indicator hT).aemeasurable]
      rw [lintegral_indicator hT]
      simp only [lintegral_one, Measure.restrict_apply_univ]
    _ = _ := by rw [survivingPermutationLaw, Measure.restrict_apply_univ]

end SFLean.Full.W.CYW005
