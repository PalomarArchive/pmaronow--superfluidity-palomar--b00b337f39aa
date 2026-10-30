module

public import SFLean.Full.Cycles.DeletionNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CYW004
open SFLean.Full.Defs.Paths SFLean.Full.Cycles

theorem projectedPath_measurable (N : ℕ) (L : Length) :
    Measurable (projectedPath N L) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time =>
    projectConfiguration N L (p.1 p.2))
  unfold projectConfiguration project
  fun_prop

theorem kernel_map_graph_measurable {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (K : A × A → Measure B) (g : A → A) (f : B → C)
    (hK : Measurable K) (hg : Measurable g) (hf : Measurable f) :
    Measurable (fun X => (K (X, g X)).map f) :=
  (Measure.measurable_map f hf).comp (hK.comp (measurable_id.prodMk hg))

theorem sector_kernel_measurable (hj : EuclideanKernelMeasurableStatement)
    (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N)) (k : Sector N) :
    Measurable (fun X : Start N =>
      (euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)).map
        (fun x => ((⟨π, π.bijective⟩ : PermCode N), projectedPath N L x))) := by
  have hy : Continuous (fun X : Start N => liftedEndpoint N L (fun i => X (π i)) k) := by
    unfold liftedEndpoint
    fun_prop
  have hm : Measurable (fun x : ContainerPath N =>
      ((⟨π, π.bijective⟩ : PermCode N), projectedPath N L x)) :=
    measurable_const.prodMk (projectedPath_measurable N L)
  exact kernel_map_graph_measurable
    (fun p : Start N × Start N => euclideanBridge N β p.1 p.2)
    (fun X => liftedEndpoint N L (fun i => X (π i)) k)
    (fun x => ((⟨π, π.bijective⟩ : PermCode N), projectedPath N L x))
    (hj N β) hy.measurable hm

theorem sector_permutation (hj : EuclideanKernelMeasurableStatement)
    (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N)) (k : Sector N) :
    ∀ᵐ s ∂sectorLaw N L β π k, s.1 = (⟨π, π.bijective⟩ : PermCode N) := by
  have hp : MeasurableSet {s : Sample N L | s.1 ≠ (⟨π, π.bijective⟩ : PermCode N)} :=
    (measurableSet_eq_fun measurable_fst measurable_const).compl
  rw [ae_iff]
  unfold sectorLaw
  rw [Measure.bind_apply hp (sector_kernel_measurable hj N L β π k).aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply Filter.Eventually.of_forall
  intro X
  have hm : Measurable (fun x : ContainerPath N =>
      ((⟨π, π.bijective⟩ : PermCode N), projectedPath N L x)) :=
    measurable_const.prodMk (projectedPath_measurable N L)
  dsimp only
  rw [Measure.map_apply hm hp]
  simp

theorem permutationLaw_permutation (hj : EuclideanKernelMeasurableStatement)
    (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N)) :
    ∀ᵐ s ∂permutationLaw N L β π, permutation s.1 = π := by
  apply Measure.ae_sum_iff.mpr
  intro k
  filter_upwards [sector_permutation hj N L β π k] with s hs
  rw [hs]
  exact Equiv.ext fun _ => rfl

theorem markedIntegral_pullback (hc : JoinContinuityStatement)
    (hd : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (π : Equiv.Perm (Fin N)) (i : Fin N) (F : Loop L → ℝ≥0∞) (hF : Measurable F) :
    markedIntegral N L a β π i F =
      ∫⁻ s, F (cycleLoop L π i s.2)
        ∂(permutationLaw N L β π).restrict {s | s.2 ∈ survives N L a} := by
  unfold markedIntegral survivingPermutationLaw permutationPathLaw
  rw [Measure.restrict_map measurable_snd (hd.1 N L a).2.measurableSet]
  exact lintegral_map (hF.comp (cycle_loop_measurable hc L π i)) measurable_snd

theorem RawCycleExpansionStatement_holds : SFLean.Full.Cycles.RawCycleExpansionStatement := by
  intro hc hd hj N L a β F hF
  have hs : MeasurableSet {s : Sample N L | s.2 ∈ survives N L a} :=
    (hd.1 N L a).2.measurableSet.preimage measurable_snd
  change (∫⁻ s, cycleSum N L F s
    ∂((N.factorial : ℝ≥0∞)⁻¹ •
      (Measure.sum (fun π : Equiv.Perm (Fin N) => permutationLaw N L β π)).restrict
        {s | s.2 ∈ survives N L a})) = _
  rw [lintegral_smul_measure, smul_eq_mul, Measure.restrict_sum _ hs,
    lintegral_sum_measure, tsum_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  have hp := ae_restrict_of_ae (s := {s : Sample N L | s.2 ∈ survives N L a})
    (permutationLaw_permutation hj N L β π)
  calc
    (∫⁻ s, cycleSum N L F s
      ∂(permutationLaw N L β π).restrict {s | s.2 ∈ survives N L a}) =
      ∫⁻ s, ∑ i ∈ roots π,
        F (cycleLength π i) (cycleLoop L π i s.2)
        ∂(permutationLaw N L β π).restrict {s | s.2 ∈ survives N L a} := by
          apply lintegral_congr_ae
          filter_upwards [hp] with s hπ
          rw [cycleSum_eq, hπ]
    _ = ∑ i ∈ roots π, ∫⁻ s, F (cycleLength π i) (cycleLoop L π i s.2)
        ∂(permutationLaw N L β π).restrict {s | s.2 ∈ survives N L a} :=
      lintegral_finsetSum (roots π) (fun i _ =>
        ((hF _).comp (cycle_loop_measurable hc L π i)).comp measurable_snd)
    _ = ∑ i ∈ roots π, markedIntegral N L a β π i (F (cycleLength π i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (markedIntegral_pullback hc hd N L a β π i _ (hF _)).symm

end SFLean.Full.W.CYW004
