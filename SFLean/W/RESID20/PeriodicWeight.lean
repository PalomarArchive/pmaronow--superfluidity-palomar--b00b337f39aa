module

public import SFLean.W.RESID20.Euclidean

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID20
open SFLean.Full.Contrib.AMM
open SFLean.Full.Thermal.Slab SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths
open SFLean.Full.W.F2SAN005 (assemblePaths)

theorem continuous_shiftPath (N : ℕ) (L : Length) (k : Sector N) :
    Continuous (SFLean.Full.W.AFD09.shiftPath (N := N) L k) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Path N × Time => liftedEndpoint N L (p.1 p.2) k)
  unfold liftedEndpoint
  fun_prop

theorem euclideanBridge_shift (N : ℕ) (L : Length) (k : Sector N)
    (u : Duration) (X Y : Start N) :
    (euclideanBridge N u X Y).map (SFLean.Full.W.AFD09.shiftPath L k) =
      euclideanBridge N u (liftedEndpoint N L X k) (liftedEndpoint N L Y k) := by
  have he : endpointWeight N u (liftedEndpoint N L X k) (liftedEndpoint N L Y k) =
      endpointWeight N u X Y := by
    unfold endpointWeight
    apply Finset.prod_congr rfl
    intro i _
    congr 2
    ext c
    change Y i c + L.val * (k i c : ℝ) - (X i c + L.val * (k i c : ℝ)) = Y i c - X i c
    ring
  unfold euclideanBridge normalizedEuclideanBridge
  rw [Measure.map_smul _ (continuous_shiftPath N L k).measurable.aemeasurable,
    Measure.map_map (continuous_shiftPath N L k).measurable (measurable_euclideanPaths N u X Y), he]
  congr 2
  funext w
  ext t i c
  change X i c + t.val * (Y i c - X i c) + Real.sqrt (2 * u.val) * bridge (w (i,c)) t +
      L.val * (k i c : ℝ) =
    X i c + L.val * (k i c : ℝ) +
      t.val * (Y i c + L.val * (k i c : ℝ) - (X i c + L.val * (k i c : ℝ))) +
      Real.sqrt (2 * u.val) * bridge (w (i,c)) t
  ring

theorem colorAllowed_liftedEndpoint (a : Application)
    (σ : Assignment a.q.N (a.nstar + 1)) (k : Sector a.q.N) (X : Start a.q.N) :
    liftedEndpoint a.q.N (SFLean.Full.Contrib.SUPT.length a.q) X k ∈
        @colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ ↔
      X ∈ @colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ := by
  have hc : (fun i => canonical (SFLean.Full.Contrib.SUPT.native a.q).geometry
      (liftedEndpoint a.q.N (SFLean.Full.Contrib.SUPT.length a.q) X k i)) =
      (fun i => canonical (SFLean.Full.Contrib.SUPT.native a.q).geometry (X i)) :=
    congrArg (representative a.q.N (SFLean.Full.Contrib.SUPT.length a.q))
      (SFLean.Full.W.PATH012.project_liftedEndpoint a.q.N
        (SFLean.Full.Contrib.SUPT.length a.q) X k)
  exact (SFLean.Full.W.F2SAN005.colorAllowed_canonical a.pathJob σ _).symm.trans
    ((Iff.of_eq (congrArg (fun Q : Start a.q.N => Q ∈
      @colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ) hc)).trans
      (SFLean.Full.W.F2SAN005.colorAllowed_canonical a.pathJob σ X))

theorem sectorWeight_shift (a : Application) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (σ : Assignment a.q.N (a.nstar + 1)) (k : Sector a.q.N)
    (w : Fin a.q.N → Path 1) :
    sectorWeight a W u σ (fun i => SFLean.Full.W.AFD09.shiftPath
      (SFLean.Full.Contrib.SUPT.length a.q) (fun _ => k i) (w i)) = sectorWeight a W u σ w := by
  classical
  have he : assemblePaths a.q.N (fun i => SFLean.Full.W.AFD09.shiftPath
      (SFLean.Full.Contrib.SUPT.length a.q) (fun _ => k i) (w i)) =
      SFLean.Full.W.AFD09.shiftPath (SFLean.Full.Contrib.SUPT.length a.q) k
        (assemblePaths a.q.N w) := rfl
  have hs : (∀ t : Time, assemblePaths a.q.N (fun i => SFLean.Full.W.AFD09.shiftPath
      (SFLean.Full.Contrib.SUPT.length a.q) (fun _ => k i) (w i)) t ∈
        @colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ) ↔
      ∀ t : Time, assemblePaths a.q.N w t ∈
        @colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ :=
    forall_congr' (fun t => colorAllowed_liftedEndpoint a σ k _)
  simp only [sectorWeight, Set.indicator_apply, Set.mem_ofPred_eq]
  simp only [hs]
  simp only [he, SFLean.Full.W.AFD09.timePotential_shift _ W hW.1 hW.2.1 hW.2.2]

attribute [local irreducible] mixedEuclidean sectorWeight euclideanBridge

theorem mixedEuclidean_shift (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : Duration) (σ : Assignment a.q.N (a.nstar + 1)) (k : Sector a.q.N)
    (X Y : Start a.q.N) :
    mixedEuclidean a W u σ
      (liftedEndpoint a.q.N (SFLean.Full.Contrib.SUPT.length a.q) X k)
      (liftedEndpoint a.q.N (SFLean.Full.Contrib.SUPT.length a.q) Y k) =
        mixedEuclidean a W u σ X Y := by
  let μ (i : Fin a.q.N) := euclideanBridge 1 (kineticTime a σ u i) (fun _ => X i) (fun _ => Y i)
  let f (i : Fin a.q.N) : Path 1 → Path 1 := SFLean.Full.W.AFD09.shiftPath
    (SFLean.Full.Contrib.SUPT.length a.q) (fun _ => k i)
  have (i : Fin a.q.N) : IsFiniteMeasure (μ i) := SFLean.Full.W.PATH012.euclideanBridge_finite 1 _ _ _
  have (i : Fin a.q.N) : IsFiniteMeasure ((μ i).map (f i)) := inferInstance
  have hm : Measurable (fun w : Fin a.q.N → Path 1 => fun i => f i (w i)) :=
    Measurable.of_eval fun i => (continuous_shiftPath 1 _ _).measurable.comp (measurable_pi_apply i)
  have hh := Measure.pi_map_pi (μ := μ) (f := f) (fun i =>
    (continuous_shiftPath 1 _ _).measurable.aemeasurable)
  simp only [f, μ, euclideanBridge_shift] at hh
  change (Measure.pi μ).map (fun w => fun i => f i (w i)) =
    Measure.pi (fun i => euclideanBridge 1 (kineticTime a σ u i)
      (fun _ => liftedEndpoint a.q.N (SFLean.Full.Contrib.SUPT.length a.q) X k i)
      (fun _ => liftedEndpoint a.q.N (SFLean.Full.Contrib.SUPT.length a.q) Y k i)) at hh
  unfold mixedEuclidean
  rw [← hh]
  calc
    _ = ∫⁻ w, sectorWeight a W u.val σ (fun i => f i (w i)) ∂Measure.pi μ :=
      lintegral_map (measurable_sectorWeight a ha W hW u.val σ) hm
    _ = _ := lintegral_congr (sectorWeight_shift a W hW u.val σ k)

end SFLean.Full.W.RESID20
