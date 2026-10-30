module

public import SFLean.W.SLW011.MeasureTools
public import SFLean.Full.Slabs.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.SLW011
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

def diagonalBridgeSum {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (G : Gas N X) (β : Duration) (Y : Config N X) : Measure (Slab N X) :=
  Measure.sum (fun π : Equiv.Perm (Fin N) =>
    (G.bridge β Y (fun i => Y (π i))).map (fun x => (⟨π, π.bijective⟩, x)))

theorem measurable_diagonalBridgeSum {N : ℕ} {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] (G : Gas N X) (β : Duration)
    (hG : Measurable (fun c : Config N X × Config N X => G.bridge β c.1 c.2)) :
    Measurable (diagonalBridgeSum G β) := by
  apply PATH030.measurable_measure_sum
  intro π
  have hY : Measurable (fun Y : Config N X => (Y, fun i => Y (π i))) :=
    measurable_id.prodMk (Measurable.of_eval fun i => measurable_pi_apply (π i))
  exact (Measure.measurable_map _ (measurable_const.prodMk measurable_id)).comp (hG.comp hY)

theorem rawSlab_diagonal {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (G : Gas N X) (β : Duration) (Y : Config N X) (hs : MeasurableSet G.survival) :
    rawSlab G β (Y,Y) = (N.factorial : ℝ≥0∞)⁻¹ •
      (diagonalBridgeSum G β Y).restrict {s | s.2 ∈ G.survival} := by
  have hS : MeasurableSet {s : Slab N X | s.2 ∈ G.survival} := hs.preimage measurable_snd
  unfold rawSlab diagonalBridgeSum
  rw [Measure.restrict_sum _ hS]
  congr 2
  funext π
  exact (Measure.restrict_map (measurable_const.prodMk measurable_id) hS).symm

theorem measurable_rawSlab_diagonal {N : ℕ} {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] (G : Gas N X) (β : Duration)
    (hG : Measurable (fun c : Config N X × Config N X => G.bridge β c.1 c.2))
    (hs : MeasurableSet G.survival) : Measurable (fun Y => rawSlab G β (Y,Y)) := by
  simp_rw [rawSlab_diagonal G β _ hs]
  exact measurable_scale_family _ _
    (measurable_restrict_family _ (measurable_diagonalBridgeSum G β hG) _
      (hs.preimage measurable_snd))

theorem diagonal_mixture {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (G : Gas N X) (β : Duration) (μ : Measure (Config N X))
    (hG : Measurable (fun c : Config N X × Config N X => G.bridge β c.1 c.2))
    (hs : MeasurableSet G.survival) :
    μ.bind (fun Y => rawSlab G β (Y,Y)) = (N.factorial : ℝ≥0∞)⁻¹ •
      (μ.bind (diagonalBridgeSum G β)).restrict {s | s.2 ∈ G.survival} := by
  simp_rw [rawSlab_diagonal G β _ hs]
  rw [bind_scale_right μ ((N.factorial : ℝ≥0∞)⁻¹)
    (fun Y => (diagonalBridgeSum G β Y).restrict {s : Slab N X | s.2 ∈ G.survival})
    (measurable_restrict_family _ (measurable_diagonalBridgeSum G β hG) _
      (hs.preimage measurable_snd))]
  congr 1
  exact (restrict_bind μ _ (measurable_diagonalBridgeSum G β hG) _
    (hs.preimage measurable_snd)).symm

theorem rawSlab_diagonal_zero {N : ℕ} {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] (G : Gas N X) (β : Duration)
    (Y : Config N X) (hz : ∀ π : Equiv.Perm (Fin N),
      G.bridge β Y (fun i => Y (π i)) G.survival = 0) : rawSlab G β (Y,Y) = 0 := by
  unfold rawSlab
  have he : ∀ π : Equiv.Perm (Fin N),
      (G.bridge β Y (fun i => Y (π i))).restrict G.survival = 0 :=
    fun π => Measure.restrict_eq_zero.2 (hz π)
  simp only [he, Measure.map_zero, Measure.sum_zero, smul_zero]

end SFLean.Full.W.SLW011
