module

public import SFLean.W.SLX007.AreaFacts
public import SFLean.W.SLX007.Schedule
public import SFLean.W.SLW010.CatMeasurable
public import SFLean.W.PATH006.BridgeMarginal

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.SLX007
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

def partitionArea (N : ℕ) {J : ℕ} (p : Fin (J+1) → Time)
    (x₀ : R3) (x : ContainerPath N) : R3 :=
  ∑ j : Fin J, vectorArea N x₀ (cutPath N (p j.castSucc) (p j.succ) x)

theorem measurable_partitionArea (N : ℕ) {J : ℕ} (p : Fin (J+1) → Time) (x₀ : R3) :
    Measurable (partitionArea N p x₀) := by
  exact Finset.measurable_sum _ fun j _ =>
    (SFLean.Full.W.SLW006.measurable_vectorArea N x₀).comp
      (continuous_cutPath N (p j.castSucc) (p j.succ)).measurable

theorem measurableSet_partition_additivity (N : ℕ) {J : ℕ}
    (p : Fin (J+1) → Time) (x₀ : R3) :
    MeasurableSet {x | vectorArea N x₀ x = partitionArea N p x₀ x} :=
  measurableSet_eq_fun (SFLean.Full.W.SLW006.measurable_vectorArea N x₀)
    (measurable_partitionArea N p x₀)

theorem ae_bridge_partition (N : ℕ) (β : Duration) (Y Z : Start N)
    {J : ℕ} (p : Fin (J+1) → Time) (hp : SFLean.Full.Area.validPartition p) (x₀ : R3) :
    ∀ᵐ x ∂euclideanBridge N β Y Z, vectorArea N x₀ x = partitionArea N p x₀ x := by
  apply Measure.ae_smul_measure
  have hi : ∀ᵐ x ∂normalizedEuclideanBridge N β Y Z, ∀ i : Fin N,
      singleArea x₀ (containerParticlePath N x i) =
        ∑ j : Fin J, singleArea x₀ (SFLean.Full.Area.segment (p j.castSucc) (p j.succ)
          (containerParticlePath N x i)) := by
    rw [ae_all_iff]
    intro i
    exact (PATH006.particle_ae N β Y Z i _
      (bridge_partition_facts β (Y i) (Z i) J p hp)).mono fun x hx => (hx x₀).2.2
  filter_upwards [hi] with x hx
  calc
    vectorArea N x₀ x = ∑ i, ∑ j : Fin J,
        singleArea x₀ (SFLean.Full.Area.segment (p j.castSucc) (p j.succ)
          (containerParticlePath N x i)) := Finset.sum_congr rfl fun i _ => hx i
    _ = ∑ j : Fin J, ∑ i,
        singleArea x₀ (SFLean.Full.Area.segment (p j.castSucc) (p j.succ)
          (containerParticlePath N x i)) := Finset.sum_comm
    _ = partitionArea N p x₀ x := rfl

theorem ae_container_partition (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (β : Duration) {J : ℕ} (p : Fin (J+1) → Time)
    (hp : SFLean.Full.Area.validPartition p) (x₀ : R3) :
    ∀ᵐ s ∂containerBose N L a Ω β,
      vectorArea N x₀ s.2 = partitionArea N p x₀ s.2 := by
  have hP : MeasurableSet {s : ContainerSample N |
      vectorArea N x₀ s.2 = partitionArea N p x₀ s.2} :=
    (measurableSet_partition_additivity N p x₀).preimage measurable_snd
  apply Measure.ae_smul_measure
  apply Measure.ae_smul_measure
  apply ae_restrict_of_ae
  apply Measure.ae_sum_iff.2
  intro π
  apply PATH006.ae_bind_of_ae _ _ (PATH006.measurable_sector_kernel N β π).aemeasurable _ hP
  apply ae_of_all
  intro Y
  apply (ae_map_iff measurable_prodMk_left.aemeasurable hP).2
  exact ae_bridge_partition N β Y (fun i => Y (π i)) p hp x₀

theorem container_piece_additivity_of_law
    (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (x₀ : R3)
    (hs : ContainerStanding N L a Ω) (β δ : Duration) (hle : δ.val ≤ β.val)
    (hlaw : (decomposedLaw (containerGas N L a Ω x₀) β δ).map
      (Cat (containerGas N L a Ω x₀) β δ) = containerBose N L a Ω β) :
    ∀ᵐ w ∂decomposedLaw (containerGas N L a Ω x₀) β δ,
      (containerGas N L a Ω x₀).piece (Cat (containerGas N L a Ω x₀) β δ w) =
        ∑ j, (containerGas N L a Ω x₀).piece (w.2 j) := by
  have hfull := ae_container_partition N L a Ω β (schedulePartition β δ)
    (schedulePartition_valid β δ hle) x₀
  rw [← hlaw] at hfull
  have hcat := ae_of_ae_map
    (SFLean.Full.W.SLW010.CatMeasurableStatement_holds.2 N L a Ω x₀ hs β δ hle).aemeasurable hfull
  filter_upwards [hcat,
    SFLean.Full.W.SLW010.EndpointSupportStatement_holds.2 N L a Ω x₀ hs β δ hle]
    with w hw hcomp
  change vectorArea N x₀ (catPath (containerGas N L a Ω x₀) β δ w) =
    ∑ j, vectorArea N x₀ (w.2 j).2
  change vectorArea N x₀ (catPath (containerGas N L a Ω x₀) β δ w) =
    partitionArea N (schedulePartition β δ) x₀
      (catPath (containerGas N L a Ω x₀) β δ w) at hw
  rw [hw]
  apply Finset.sum_congr rfl
  intro j _
  rw [cutPath_cat N (containerGas N L a Ω x₀) β δ hle w hcomp j]
  exact SFLean.Full.W.SLW006.vectorArea_relabel N x₀ _ _

theorem piece_additivity_of_cat_law (hlaw : CatLawStatement) : PieceAdditivityStatement := by
  constructor
  · exact torus_piece_additivity
  · intro N L a Ω x₀ hs β δ hle
    exact container_piece_additivity_of_law N L a Ω x₀ hs β δ hle
      (hlaw.2 N L a Ω x₀ hs β δ hle)

end SFLean.Full.W.SLX007
