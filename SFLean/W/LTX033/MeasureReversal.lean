module

public import SFLean.Full.Torus.InsertionNodes
public import SFLean.W.PATH011.BridgeSymmetries
public import OAI.Analysis.HardSphere.Conditioning.ReverseConfigurationPath

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.LTX033

open SFLean.Full.Defs.Paths SFLean.Full.Torus
open SFLean.Full.W.PATH011

def reverseConfiguration (N : ℕ) (L : Length)
    (ω : ConfigurationPath N L) : ConfigurationPath N L :=
  ⟨fun s => ω (reverseTime s), by unfold reverseTime; fun_prop⟩

theorem continuous_reverseConfiguration (N : ℕ) (L : Length) :
    Continuous (reverseConfiguration N L) :=
  OAI.HardSphere.reverseConfigurationPath_continuous N L

theorem continuous_particlePath (N : ℕ) (L : Length) (i : Fin N) :
    Continuous (fun ω : ConfigurationPath N L => particlePath N L ω i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : ConfigurationPath N L × Time => z.1 z.2 i)
  fun_prop

theorem continuous_reversePath (p : SlabParams) : Continuous (reversePath p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : RowPath p × Time => z.1 (reverseTime z.2))
  unfold reverseTime
  fun_prop

theorem sector_reversal (N : ℕ) (L : Length) (β : Duration)
    (X Y : Start N) (k : Sector N) :
    (((euclideanBridge N β X (liftedEndpoint N L Y k)).map
      (projectedPath N L)).map (reverseConfiguration N L)) =
    (euclideanBridge N β Y (liftedEndpoint N L X (-k))).map
      (projectedPath N L) := by
  have hP := (continuous_projectedPath N L).measurable
  have hR := (continuous_reverseConfiguration N L).measurable
  simp only [euclideanBridge, normalized_bridge_coordinates]
  rw [Measure.map_smul _ hP.aemeasurable, Measure.map_smul _ hR.aemeasurable,
    Measure.map_smul _ hP.aemeasurable,
    Measure.map_map hP (continuous_affinePaths N β X (liftedEndpoint N L Y k)).measurable,
    Measure.map_map hR (hP.comp (continuous_affinePaths N β X
      (liftedEndpoint N L Y k)).measurable),
    Measure.map_map hP (continuous_affinePaths N β Y (liftedEndpoint N L X (-k))).measurable,
    endpointWeight_reverse]
  congr 1
  have h := congrArg (fun μ => μ.map
    (projectedPath N L ∘ affinePaths N β Y (liftedEndpoint N L X (-k))))
    (reverseCoordinates_preserving N).map_eq
  rw [Measure.map_map
    ((continuous_projectedPath N L).comp
      (continuous_affinePaths N β Y (liftedEndpoint N L X (-k)))).measurable
    (reverseCoordinates_preserving N).measurable] at h
  rw [← h]
  congr 1
  funext b
  apply ContinuousMap.ext
  intro s
  exact (projected_affine_reverse N L β X Y k b s).symm

theorem torusBridge_reversal (N : ℕ) (L : Length) (β : Duration)
    (X Y : Start N) :
    (torusBridge N L β X Y).map (reverseConfiguration N L) =
      torusBridge N L β Y X := by
  unfold torusBridge
  rw [Measure.map_sum (continuous_reverseConfiguration N L).measurable.aemeasurable]
  simp_rw [sector_reversal]
  exact Measure.sum_comp_equiv (Equiv.neg (Sector N))
    (fun k : Sector N => (euclideanBridge N β Y (liftedEndpoint N L X k)).map
      (projectedPath N L))

theorem singleBridge_reversal (p : SlabParams) (E : Exposed p) (i j : Row p) :
    (singleBridge p E i j).map (reversePath p) =
      ((torusBridge 1 (side p) (slabDuration p)
        (fun _ => representative p.N (side p) E.1.2 j)
        (fun _ => representative p.N (side p) E.1.1 i)).map
          (fun ω => particlePath 1 (side p) ω 0)) := by
  unfold singleBridge
  rw [Measure.map_map (continuous_reversePath p).measurable
    (continuous_particlePath 1 (side p) 0).measurable]
  rw [← torusBridge_reversal 1 (side p) (slabDuration p)
    (fun _ => representative p.N (side p) E.1.1 i)
    (fun _ => representative p.N (side p) E.1.2 j)]
  rw [Measure.map_map (continuous_particlePath 1 (side p) 0).measurable
    (continuous_reverseConfiguration 1 (side p)).measurable]
  rfl

end SFLean.Full.W.LTX033
