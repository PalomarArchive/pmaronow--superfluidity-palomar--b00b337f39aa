module

public import SFLean.W.RESID312.Euclidean
public import SFLean.W.RESID20.PeriodicWeight

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID312
open SFLean.Full.Contrib.CMM
open SFLean.Full.Thermal.Slab SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths
open SFLean.Full.W.F2SAN005 (assemblePaths)

theorem colorAllowed_liftedEndpoint (a : Application) (L : Length) (hg : a.q.geometry = .torus L)
    (σ : Assignment a.q.N (a.nstar + 1)) (k : Sector a.q.N) (X : Start a.q.N) :
    liftedEndpoint a.q.N L X k ∈
        @colorAllowed R3 _ a.q.N (a.nstar + 1) a.geometry σ ↔
      X ∈ @colorAllowed R3 _ a.q.N (a.nstar + 1) a.geometry σ := by
  have hc : (fun i => canonical a.q.geometry
      (liftedEndpoint a.q.N L X k i)) =
      (fun i => canonical a.q.geometry (X i)) := by
    rw [hg]
    exact congrArg (representative a.q.N L)
      (SFLean.Full.W.PATH012.project_liftedEndpoint a.q.N
        L X k)
  exact (SFLean.Full.W.F2SAN005.colorAllowed_canonical a σ _).symm.trans
    ((Iff.of_eq (congrArg (fun Q : Start a.q.N => Q ∈
      @colorAllowed R3 _ a.q.N (a.nstar + 1) a.geometry σ) hc)).trans
      (SFLean.Full.W.F2SAN005.colorAllowed_canonical a σ X))

theorem sectorWeight_shift (a : Application) (L : Length) (hg : a.q.geometry = .torus L) (W : R3 → ℝ)
    (hW : boundedField a.q.geometry W)
    (u : ℝ) (σ : Assignment a.q.N (a.nstar + 1)) (k : Sector a.q.N)
    (w : Fin a.q.N → Path 1) :
    sectorWeight a W u σ (fun i => SFLean.Full.W.AFD09.shiftPath
      L (fun _ => k i) (w i)) = sectorWeight a W u σ w := by
  classical
  have he : assemblePaths a.q.N (fun i => SFLean.Full.W.AFD09.shiftPath
      L (fun _ => k i) (w i)) =
      SFLean.Full.W.AFD09.shiftPath L k
        (assemblePaths a.q.N w) := rfl
  have hs : (∀ t : Time, assemblePaths a.q.N (fun i => SFLean.Full.W.AFD09.shiftPath
      L (fun _ => k i) (w i)) t ∈
        @colorAllowed R3 _ a.q.N (a.nstar + 1) a.geometry σ) ↔
      ∀ t : Time, assemblePaths a.q.N w t ∈
        @colorAllowed R3 _ a.q.N (a.nstar + 1) a.geometry σ :=
    forall_congr' (fun t => colorAllowed_liftedEndpoint a L hg σ k _)
  simp only [sectorWeight, Set.indicator_apply, Set.mem_ofPred_eq]
  simp only [hs]
  have hper : ∀ x : R3, ∀ k : Fin 3 → ℤ,
      W (x + L.val • integerVector k) = W x := by
    simpa only [boundedField, hg] using hW.2.2
  simp only [he, SFLean.Full.W.AFD09.timePotential_shift _ W hW.1 hW.2.1 hper]

attribute [local irreducible] mixedEuclidean sectorWeight euclideanBridge

theorem mixedEuclidean_shift (a : Application) (L : Length) (hg : a.q.geometry = .torus L) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField a.q.geometry W)
    (u : Duration) (σ : Assignment a.q.N (a.nstar + 1)) (k : Sector a.q.N)
    (X Y : Start a.q.N) :
    mixedEuclidean a W u σ
      (liftedEndpoint a.q.N L X k)
      (liftedEndpoint a.q.N L Y k) =
        mixedEuclidean a W u σ X Y := by
  let μ (i : Fin a.q.N) := euclideanBridge 1 (kineticTime a σ u i) (fun _ => X i) (fun _ => Y i)
  let f (i : Fin a.q.N) : Path 1 → Path 1 := SFLean.Full.W.AFD09.shiftPath
    L (fun _ => k i)
  have (i : Fin a.q.N) : IsFiniteMeasure (μ i) := SFLean.Full.W.PATH012.euclideanBridge_finite 1 _ _ _
  have (i : Fin a.q.N) : IsFiniteMeasure ((μ i).map (f i)) := inferInstance
  have hm : Measurable (fun w : Fin a.q.N → Path 1 => fun i => f i (w i)) :=
    Measurable.of_eval fun i => (SFLean.Full.W.RESID20.continuous_shiftPath 1 _ _).measurable.comp (measurable_pi_apply i)
  have hh := Measure.pi_map_pi (μ := μ) (f := f) (fun i =>
    (SFLean.Full.W.RESID20.continuous_shiftPath 1 _ _).measurable.aemeasurable)
  simp only [f, μ, SFLean.Full.W.RESID20.euclideanBridge_shift] at hh
  change (Measure.pi μ).map (fun w => fun i => f i (w i)) =
    Measure.pi (fun i => euclideanBridge 1 (kineticTime a σ u i)
      (fun _ => liftedEndpoint a.q.N L X k i)
      (fun _ => liftedEndpoint a.q.N L Y k i)) at hh
  unfold mixedEuclidean
  rw [← hh]
  calc
    _ = ∫⁻ w, sectorWeight a W u.val σ (fun i => f i (w i)) ∂Measure.pi μ :=
      lintegral_map (measurable_sectorWeight a ha W hW u.val σ) hm
    _ = _ := lintegral_congr (sectorWeight_shift a L hg W hW u.val σ k)

end SFLean.Full.W.RESID312
