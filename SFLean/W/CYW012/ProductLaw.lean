module

public import SFLean.W.CYW012.FiniteLaws

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace SFLean.Full.W.CYW012
open SFLean.Full.Defs.Paths SFLean.Full.Cycles

theorem splitTorusPath_continuous {N m r : ℕ} (L : Length) (e : SplitLabels N m r) :
    Continuous (splitTorusPath L e) := by
  apply Continuous.prodMk
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ConfigurationPath N L × Time =>
      fun j => p.1 p.2 (e.symm (.inl j)))
    fun_prop
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ConfigurationPath N L × Time =>
      fun j => p.1 p.2 (e.symm (.inr j)))
    fun_prop

theorem splitTorusPath_cycle {N : ℕ} (L : Length) (π : Equiv.Perm (Fin N)) (i : Fin N)
    (e : SplitLabels N (cycleLength π i) (N - cycleLength π i))
    (hl : ∀ j, e.symm (.inl j) = cycleLabels π i j)
    (hr : ∀ j, e.symm (.inr j) = (complementLabels π i j).val)
    (x : ConfigurationPath N L) :
    splitTorusPath L e x = (cyclePath L π i x, deletePath L π i x) := by
  apply Prod.ext <;> ext u j c <;> simp [splitTorusPath, cyclePath, deletePath, hl, hr]

theorem CycleProductLawStatement_holds : CycleProductLawStatement := by
  intro ho hs hstart heuc hprod hk hsplit hrep hc hconcat N L β π i
  obtain ⟨e, hl, hr, he⟩ := hs ho N π i
  have hp := hprod hstart heuc hk N (cycleLength π i) (N - cycleLength π i)
    e L β π (finRotate (cycleLength π i)) (complementPermutation π i) he
  have hm := cycle_length_pos π i
  have hj := join_measurable hc (cycleLength π i) L
  have hsp := (splitTorusPath_continuous L e).measurable
  let := permutationPathLaw_sfinite hk (cycleLength π i) L β (finRotate (cycleLength π i))
  let := permutationPathLaw_sfinite hk (N - cycleLength π i) L β (complementPermutation π i)
  calc
    _ = ((permutationPathLaw N L β π).map (splitTorusPath L e)).map
        (Prod.map (joinLoop (cycleLength π i) L) id) := by
      rw [Measure.map_map (hj.prodMap measurable_id) hsp]
      congr 1
      funext x
      rw [Function.comp_apply, splitTorusPath_cycle L π i e hl hr]
      rfl
    _ = ((permutationPathLaw (cycleLength π i) L β (finRotate (cycleLength π i))).prod
        (permutationPathLaw (N - cycleLength π i) L β (complementPermutation π i))).map
          (Prod.map (joinLoop (cycleLength π i) L) id) := by rw [hp]
    _ = ((permutationPathLaw (cycleLength π i) L β (finRotate (cycleLength π i))).map
        (joinLoop (cycleLength π i) L)).prod
          (permutationPathLaw (N - cycleLength π i) L β (complementPermutation π i)) := by
      rw [← Measure.map_prod_map _ _ hj measurable_id, Measure.map_id]
    _ = _ := by rw [hconcat hsplit hrep hk hc (cycleLength π i) hm L β]

end SFLean.Full.W.CYW012
