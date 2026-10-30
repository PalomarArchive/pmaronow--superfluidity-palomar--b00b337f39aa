module

public import SFLean.W.CYW010.Sectors

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CYW010
open SFLean.Full.Defs.Paths SFLean.Full.Cycles

theorem pathSector_split (hstart : StartProductSplitStatement)
    (hprod : EuclideanProductSplitStatement) (hj : EuclideanKernelMeasurableStatement)
    {N m r : ℕ} (e : SplitLabels N m r) (L : Length) (β : Duration)
    (π : Equiv.Perm (Fin N)) (ρ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin r))
    (hπ : ∀ i, e (π i) = Sum.map ρ σ (e i)) (k : Sector N) :
    (pathSector N L β π k).map (splitTorusPath L e) =
      (pathSector m L β ρ (splitSector e k).1).prod
        (pathSector r L β σ (splitSector e k).2) := by
  letI := start_finite r L
  letI : IsFiniteMeasure ((startLaw m L).bind (pathKernel m L β ρ (splitSector e k).1)) :=
    pathSector_finite hj m L β ρ (splitSector e k).1
  letI : IsFiniteMeasure ((startLaw r L).bind (pathKernel r L β σ (splitSector e k).2)) :=
    pathSector_finite hj r L β σ (splitSector e k).2
  have hp : Measurable (fun p : Start m × Start r =>
      (pathKernel m L β ρ (splitSector e k).1 p.1).prod
        (pathKernel r L β σ (splitSector e k).2 p.2)) :=
    measurable_product
      ((measurable_pathKernel hj m L β ρ (splitSector e k).1).comp measurable_fst)
      ((measurable_pathKernel hj r L β σ (splitSector e k).2).comp measurable_snd)
      (fun p => pathKernel_finite m L β ρ (splitSector e k).1 p.1)
      (fun p => pathKernel_finite r L β σ (splitSector e k).2 p.2)
  calc
    _ = (startLaw N L).bind (fun X =>
        (pathKernel m L β ρ (splitSector e k).1 (splitStart e X).1).prod
          (pathKernel r L β σ (splitSector e k).2 (splitStart e X).2)) := by
      rw [pathSector, map_bind _ (measurable_pathKernel hj N L β π k)
        (continuous_split_torus L e).measurable]
      congr 1
      funext X
      exact pathKernel_split hprod e L β π ρ σ hπ k X
    _ = ((startLaw N L).map (splitStart e)).bind (fun p : Start m × Start r =>
        (pathKernel m L β ρ (splitSector e k).1 p.1).prod
          (pathKernel r L β σ (splitSector e k).2 p.2)) :=
      (bind_map (startLaw N L) (continuous_split_start e).measurable hp).symm
    _ = _ := by
      rw [hstart N m r e L]
      exact bind_product (startLaw m L) (startLaw r L)
        (measurable_pathKernel hj m L β ρ (splitSector e k).1)
        (measurable_pathKernel hj r L β σ (splitSector e k).2)
        (pathKernel_finite m L β ρ (splitSector e k).1)
        (pathKernel_finite r L β σ (splitSector e k).2)

theorem TorusPermutationProductStatement_holds :
    SFLean.Full.Cycles.TorusPermutationProductStatement := by
  intro hstart hprod hj N m r e L β π ρ σ hπ
  letI : ∀ k : Sector r, IsFiniteMeasure (pathSector r L β σ k) :=
    fun k => pathSector_finite hj r L β σ k
  rw [permutationPathLaw_eq_sum hj N L β π,
    permutationPathLaw_eq_sum hj m L β ρ, permutationPathLaw_eq_sum hj r L β σ,
    Measure.map_sum (continuous_split_torus L e).measurable.aemeasurable,
    Measure.prod_sum]
  calc
    _ = Measure.sum (fun k : Sector N =>
        (pathSector m L β ρ (splitSector e k).1).prod
          (pathSector r L β σ (splitSector e k).2)) := by
      congr 1
      funext k
      exact pathSector_split hstart hprod hj e L β π ρ σ hπ k
    _ = _ := Measure.sum_comp_equiv (splitSector e)
      (fun p : Sector m × Sector r => (pathSector m L β ρ p.1).prod
        (pathSector r L β σ p.2))

end SFLean.Full.W.CYW010
