module

public import SFLean.W.SLW011.Diagonal
public import SFLean.Full.Slabs.DetailedNodes
public import SFLean.Full.Defs.Paths.OAIBridge
public import SFLean.W.PATH010.Representative
public import SFLean.W.PATH013.Domains
public import SFLean.W.PATH039.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

namespace SFLean.Full.W.SLW011
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

attribute [local irreducible] euclideanBridge torusBridge

theorem measurable_torusGas_bridge (N : ℕ) (L : Length) (a : ℝ) (β : Duration) :
    Measurable (fun c : Configuration N L × Configuration N L =>
      (torusGas N L a).bridge β c.1 c.2) := by
  dsimp only [torusGas]
  have hr : Measurable (fun c : Configuration N L × Configuration N L =>
      (representative N L c.1, representative N L c.2)) :=
    (((PATH039.measurable_representative N L).comp measurable_fst).prodMk
      ((PATH039.measurable_representative N L).comp measurable_snd))
  exact Measurable.comp (f := fun c : Configuration N L × Configuration N L =>
    (representative N L c.1, representative N L c.2))
    (g := fun p : Start N × Start N => torusBridge N L β p.1 p.2)
    (PATH030.measurable_torusBridge N L β) hr

theorem diagonalBridgeSum_project (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (X : Start N) :
    diagonalBridgeSum (torusGas N L a) β (projectConfiguration N L X) =
      Measure.sum (fun π : Equiv.Perm (Fin N) => PATH030.permutationKernel N L β π X) := by
  unfold diagonalBridgeSum PATH030.permutationKernel
  congr 1
  funext π
  congr 1
  exact PATH010.BridgeRepresentativeStatement_holds N L β _ _ X (fun i => X (π i))
    (PATH039.project_representative N L _) (PATH039.project_representative N L _)

theorem torus_unrestricted_mixture (N : ℕ) (L : Length) (a : ℝ) (β : Duration) :
    (torusLebesgue N L).bind (diagonalBridgeSum (torusGas N L a) β) =
      Measure.sum (fun π : Equiv.Perm (Fin N) =>
        Measure.sum (fun k : Sector N => sectorLaw N L β π k)) := by
  unfold torusLebesgue
  rw [PATH030.bind_map_eq _ _ (PATH039.continuous_projectConfiguration N L).measurable _
    (measurable_diagonalBridgeSum _ _ (measurable_torusGas_bridge N L a β))]
  simp_rw [diagonalBridgeSum_project]
  rw [PATH030.bind_sum_right _ _ (PATH030.measurable_permutationKernel N L β)]
  simp_rw [PATH030.sector_sum_bind]

theorem torus_rawSlab_zero (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (Y : Configuration N L) (hY : Y ∉ allowed N L a) :
    rawSlab (torusGas N L a) β (Y,Y) = 0 := by
  apply rawSlab_diagonal_zero
  intro π
  apply PATH039.torus_survival_zero OAIBridge.euclidean_endpoint
    PATH013.DomainMeasurableStatement_holds
  simpa only [PATH039.project_representative] using hY

theorem torus_raw_loop (N : ℕ) (L : Length) (a : ℝ) (β : Duration) :
    rawBose N L a β = (cutMeasure (torusGas N L a)).bind
      (fun Y => rawSlab (torusGas N L a) β (Y,Y)) := by
  have hD := (PATH013.DomainMeasurableStatement_holds.1 N L a).1.measurableSet
  have hS := (PATH013.DomainMeasurableStatement_holds.1 N L a).2.measurableSet
  change rawBose N L a β = ((torusLebesgue N L).restrict (allowed N L a)).bind _
  rw [bind_restrict_domain _ _
    (measurable_rawSlab_diagonal _ _ (measurable_torusGas_bridge N L a β) hS)
    _ hD (torus_rawSlab_zero N L a β)]
  rw [diagonal_mixture _ _ _ (measurable_torusGas_bridge N L a β) hS,
    torus_unrestricted_mixture]
  rfl

theorem container_unrestricted_mixture (N : ℕ) (L : Length) (a : ℝ)
    (Ω : Set R3) (x₀ : R3) (β : Duration) :
    (cutMeasure (containerGas N L a Ω x₀)).bind
      (diagonalBridgeSum (containerGas N L a Ω x₀) β) =
      Measure.sum (fun π : Equiv.Perm (Fin N) => containerSectorLaw N L a Ω β π) := by
  dsimp only [cutMeasure, containerGas, diagonalBridgeSum]
  unfold containerSectorLaw
  apply PATH030.bind_sum_right
  intro π
  have hY : Measurable (fun Y : Start N => (Y, fun i => Y (π i))) :=
    measurable_id.prodMk (Measurable.of_eval fun i => measurable_pi_apply (π i))
  exact (Measure.measurable_map _ (measurable_const.prodMk measurable_id)).comp
    ((PATH030.measurable_euclideanBridge N β).comp hY)

theorem container_raw_loop (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (x₀ : R3) (β : Duration) :
    rawContainerBose N L a Ω β = (cutMeasure (containerGas N L a Ω x₀)).bind
      (fun Y => rawSlab (containerGas N L a Ω x₀) β (Y,Y)) := by
  have hS := (PATH013.DomainMeasurableStatement_holds.2 N L a Ω hΩ).2.measurableSet
  rw [diagonal_mixture _ _ _ (PATH030.measurable_euclideanBridge N β) hS,
    container_unrestricted_mixture]
  rfl

theorem RawLoopFormulaStatement_holds : SFLean.Full.Slabs.RawLoopFormulaStatement := by
  constructor
  · intro N L a _ β
    exact torus_raw_loop N L a β
  · intro N L a Ω hΩ x₀ β
    exact container_raw_loop N L a Ω hΩ.2.2.1 x₀ β

end SFLean.Full.W.SLW011
