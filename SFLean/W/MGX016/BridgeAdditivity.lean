module

public import SFLean.W.MGX016.AreaFacts
public import SFLean.Full.Magnetic.AreaInputs
public import SFLean.W.PATH006.BridgeMarginal

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX016
open SFLean.Full.Defs SFLean.Full.Defs.Paths SFLean.Full.Area

def cutPartition (s : Time) : Fin 3 → Time := ![zeroTime, s, oneTime]

theorem cutPartition_valid (s : Time) (h₀ : 0 < s.val) (h₁ : s.val < 1) :
    validPartition (cutPartition s) := by
  refine ⟨rfl, rfl, ?_⟩
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

theorem particle_piece {N : ℕ} (x : ContainerPath N) (u v : Time) (i : Fin N) :
    containerParticlePath N (Magnetic.piece x u v) i =
      segment u v (containerParticlePath N x i) := by
  have hclamp (r : Time) : Magnetic.clampTime r.val = r := by
    apply Subtype.ext
    simp [Magnetic.clampTime, min_eq_right r.property.2, max_eq_right r.property.1]
  apply ContinuousMap.ext
  intro t
  change x (Magnetic.clampTime (segmentTime u v t).val) i = x (segmentTime u v t) i
  rw [hclamp]

theorem pieceArea_cutPartition (s : Time) (a : R3) (x : Path) :
    pieceArea (cutPartition s) a x =
      singleArea a (segment zeroTime s x) + singleArea a (segment s oneTime x) := by
  simp [pieceArea, cutPartition, Fin.sum_univ_two]

theorem single_bridge_cut (β : Paths.Duration) (X Y a : R3) (s : Time)
    (h₀ : 0 < s.val) (h₁ : s.val < 1) :
    ∀ᵐ x ∂singleBridge β X Y,
      converges 0 x ∧ singleArea a x =
        singleArea a (segment zeroTime s x) + singleArea a (segment s oneTime x) := by
  filter_upwards [bridge_partition_facts β X Y 2 (cutPartition s)
    (cutPartition_valid s h₀ h₁)] with x hx
  exact ⟨(hx 0).1, (hx a).2.2.trans (pieceArea_cutPartition s a x)⟩

theorem N5BridgeAdditivityStatement_holds :
    SFLean.Full.Magnetic.N5BridgeAdditivityStatement := by
  intro N β X Y a s h₀ h₁
  have hp : ∀ᵐ x ∂normalizedEuclideanBridge N β X Y, ∀ i : Fin N,
      converges 0 (containerParticlePath N x i) ∧
        singleArea a (containerParticlePath N x i) =
          singleArea a (segment zeroTime s (containerParticlePath N x i)) +
            singleArea a (segment s oneTime (containerParticlePath N x i)) := by
    rw [ae_all_iff]
    intro i
    exact PATH006.particle_ae N β X Y i _ (single_bridge_cut β (X i) (Y i) a s h₀ h₁)
  filter_upwards [hp] with x hx
  refine ⟨fun i => (hx i).1, ?_⟩
  unfold Magnetic.euclideanArea
  simp_rw [particle_piece]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (hx i).2

end SFLean.Full.W.MGX016
