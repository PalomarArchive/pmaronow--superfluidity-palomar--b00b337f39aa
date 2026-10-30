module

public import SFLean.W.CYW010.Measures

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CYW010
open SFLean.Full.Defs.Paths SFLean.Full.Cycles

def pathKernel (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N))
    (k : Sector N) (X : Start N) : Measure (ConfigurationPath N L) :=
  (euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)).map
    (projectedPath N L)

def pathSector (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N))
    (k : Sector N) : Measure (ConfigurationPath N L) :=
  (startLaw N L).bind (pathKernel N L β π k)

theorem measurable_sector_bridge (hj : EuclideanKernelMeasurableStatement)
    (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N)) (k : Sector N) :
    Measurable (fun X : Start N =>
      euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)) := by
  exact (hj N β).comp
    (f := fun X : Start N => (X, liftedEndpoint N L (fun i => X (π i)) k))
    (by unfold liftedEndpoint; fun_prop)

theorem measurable_pathKernel (hj : EuclideanKernelMeasurableStatement)
    (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N)) (k : Sector N) :
    Measurable (pathKernel N L β π k) :=
  (Measure.measurable_map _ (continuous_projected N L).measurable).comp
    (measurable_sector_bridge hj N L β π k)

theorem pathKernel_finite (N : ℕ) (L : Length) (β : Duration)
    (π : Equiv.Perm (Fin N)) (k : Sector N) (X : Start N) :
    IsFiniteMeasure (pathKernel N L β π k X) := by
  letI := bridge_finite N β X (liftedEndpoint N L (fun i => X (π i)) k)
  unfold pathKernel
  infer_instance

theorem pathSector_finite (hj : EuclideanKernelMeasurableStatement)
    (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N)) (k : Sector N) :
    IsFiniteMeasure (pathSector N L β π k) := by
  letI := start_finite N L
  refine ⟨?_⟩
  rw [pathSector, Measure.bind_apply MeasurableSet.univ
    (measurable_pathKernel hj N L β π k).aemeasurable]
  calc
    _ ≤ ∫⁻ _ : Start N, endpointWeight N β 0 0 ∂startLaw N L := by
      apply lintegral_mono
      intro X
      change pathKernel N L β π k X univ ≤ endpointWeight N β 0 0
      rw [pathKernel, Measure.map_apply (continuous_projected N L).measurable
        MeasurableSet.univ, preimage_univ, bridge_mass]
      exact weight_bound N β X _
    _ < ∞ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (weight_finite N β 0 0))
        (measure_lt_top _ _)

theorem permutationPathLaw_eq_sum (hj : EuclideanKernelMeasurableStatement)
    (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N)) :
    permutationPathLaw N L β π = Measure.sum (pathSector N L β π) := by
  unfold permutationPathLaw permutationLaw
  rw [Measure.map_sum measurable_snd.aemeasurable]
  congr 1
  funext k
  have hm : Measurable (fun X : Start N =>
      (euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)).map
        (fun x => (⟨π, π.bijective⟩, projectedPath N L x) : ContainerPath N → Sample N L)) :=
    (Measure.measurable_map _
      (measurable_const.prodMk (continuous_projected N L).measurable)).comp
        (measurable_sector_bridge hj N L β π k)
  rw [sectorLaw, map_bind _ hm measurable_snd]
  unfold pathSector pathKernel
  congr 1
  funext X
  rw [Measure.map_map measurable_snd
    (measurable_const.prodMk (continuous_projected N L).measurable)]
  rfl

def splitSector {N m r : ℕ} (e : SplitLabels N m r) : Sector N ≃ Sector m × Sector r :=
  (Equiv.arrowCongr e (Equiv.refl (Fin 3 → ℤ))).trans
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin r) (Fin 3 → ℤ))

theorem split_projected {N m r : ℕ} (L : Length) (e : SplitLabels N m r)
    (x : ContainerPath N) :
    splitTorusPath L e (projectedPath N L x) =
      Prod.map (projectedPath m L) (projectedPath r L) (splitEuclideanPath e x) := rfl

theorem split_lifted_left {N m r : ℕ} (e : SplitLabels N m r) (L : Length)
    (π : Equiv.Perm (Fin N)) (ρ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin r))
    (hπ : ∀ i, e (π i) = Sum.map ρ σ (e i)) (k : Sector N) (X : Start N) :
    (splitStart e (liftedEndpoint N L (fun i => X (π i)) k)).1 =
      liftedEndpoint m L (fun i => (splitStart e X).1 (ρ i)) (splitSector e k).1 := by
  have he (i : Fin m) : π (e.symm (.inl i)) = e.symm (.inl (ρ i)) := by
    apply e.injective
    simpa using hπ (e.symm (.inl i))
  funext i
  change X (π (e.symm (.inl i))) + L.val • integerVector (k (e.symm (.inl i))) =
    X (e.symm (.inl (ρ i))) + L.val • integerVector (k (e.symm (.inl i)))
  rw [he]

theorem split_lifted_right {N m r : ℕ} (e : SplitLabels N m r) (L : Length)
    (π : Equiv.Perm (Fin N)) (ρ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin r))
    (hπ : ∀ i, e (π i) = Sum.map ρ σ (e i)) (k : Sector N) (X : Start N) :
    (splitStart e (liftedEndpoint N L (fun i => X (π i)) k)).2 =
      liftedEndpoint r L (fun i => (splitStart e X).2 (σ i)) (splitSector e k).2 := by
  have he (i : Fin r) : π (e.symm (.inr i)) = e.symm (.inr (σ i)) := by
    apply e.injective
    simpa using hπ (e.symm (.inr i))
  funext i
  change X (π (e.symm (.inr i))) + L.val • integerVector (k (e.symm (.inr i))) =
    X (e.symm (.inr (σ i))) + L.val • integerVector (k (e.symm (.inr i)))
  rw [he]

theorem pathKernel_split (hprod : EuclideanProductSplitStatement)
    {N m r : ℕ} (e : SplitLabels N m r) (L : Length) (β : Duration)
    (π : Equiv.Perm (Fin N)) (ρ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin r))
    (hπ : ∀ i, e (π i) = Sum.map ρ σ (e i)) (k : Sector N) (X : Start N) :
    (pathKernel N L β π k X).map (splitTorusPath L e) =
      (pathKernel m L β ρ (splitSector e k).1 (splitStart e X).1).prod
        (pathKernel r L β σ (splitSector e k).2 (splitStart e X).2) := by
  let Y := liftedEndpoint N L (fun i => X (π i)) k
  letI := bridge_finite m β (splitStart e X).1 (splitStart e Y).1
  letI := bridge_finite r β (splitStart e X).2 (splitStart e Y).2
  calc
    _ = ((euclideanBridge N β X Y).map (splitEuclideanPath e)).map
        (Prod.map (projectedPath m L) (projectedPath r L)) := by
      rw [pathKernel, Measure.map_map (continuous_split_torus L e).measurable
        (continuous_projected N L).measurable,
        Measure.map_map ((continuous_projected m L).measurable.prodMap
          (continuous_projected r L).measurable) (continuous_split_euclidean e).measurable]
      rfl
    _ = ((euclideanBridge m β (splitStart e X).1 (splitStart e Y).1).map
          (projectedPath m L)).prod
        ((euclideanBridge r β (splitStart e X).2 (splitStart e Y).2).map
          (projectedPath r L)) := by
      rw [hprod N m r e β X Y, Measure.map_prod_map _ _
        (continuous_projected m L).measurable (continuous_projected r L).measurable]
    _ = _ := by
      dsimp [Y]
      rw [split_lifted_left e L π ρ σ hπ, split_lifted_right e L π ρ σ hπ]
      rfl

end SFLean.Full.W.CYW010
