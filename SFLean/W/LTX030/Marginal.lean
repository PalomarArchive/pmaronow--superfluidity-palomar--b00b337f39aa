module

public import SFLean.W.LTX030.Gaussian
public import SFLean.W.PATH018.Density
public import SFLean.W.PATH010.Representative

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace SFLean.Full.W.LTX030

open SFLean.Full.Defs.Paths SFLean.Full.Torus
open OAI.HardSphere.GaussianPacking

theorem endpoint_weight_sum (L : Length) (hL : 1 ≤ L.val) (β : Duration) (X Y : R3) :
    (∑' k : Sector 1, endpointWeight 1 β (fun _ => X) (liftedEndpoint 1 L (fun _ => Y) k)) ≤
      ENNReal.ofReal (packingConstant*(1+(Real.sqrt ((4*β.val)⁻¹))^3)) := by
  let c : Point := fun j => X j-Y j
  let a (k : Sector 1) : Point := latticePoint L c (-(k 0))
  have hs : ∀ k l : Sector 1, k ≠ l → (1 : ℝ)^2 ≤ square (a k-a l) := by
    intro k l hkl
    have he : -(k 0) ≠ -(l 0) := by
      intro he
      apply hkl
      have h := neg_injective he
      funext i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      simpa only [hi] using h
    exact (by nlinarith : (1 : ℝ)^2 ≤ L.val^2).trans (lattice_separated L c _ _ he)
  have hβ := β.property
  have h := separated_density_tsum a 0
    (show 0 < (4*β.val)⁻¹ by positivity) zero_lt_one hs
  have he (k : Sector 1) : endpointWeight 1 β (fun _ => X)
      (liftedEndpoint 1 L (fun _ => Y) k) =
      ENNReal.ofReal (density ((4*β.val)⁻¹) (0-a k)) := by
    simp only [endpointWeight, Fin.prod_univ_one]
    rw [← SFLean.Full.W.PATH018.density_heat β]
    congr 2
    ext j
    simp only [PiLp.sub_apply, liftedEndpoint, integerVector,
      PiLp.add_apply, PiLp.smul_apply, Pi.zero_apply, Pi.sub_apply, latticePoint,
      Int.cast_neg, Pi.neg_apply, a, c]
    ring
  simpa only [he, inv_one, one_pow] using h

def projectCoordinates (L : Length) (f : C(Time,Point)) : C(Time,Torus L) :=
  ⟨fun s j => (f s j : AddCircle L.val), by fun_prop⟩

theorem continuous_projectCoordinates (L : Length) : Continuous (projectCoordinates L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : C(Time,Point) × Time => fun j => (p.1 p.2 j : AddCircle L.val))
  fun_prop

theorem continuous_particle (N : ℕ) (L : Length) (i : Fin N) :
    Continuous (fun ω => particlePath N L ω i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ConfigurationPath N L × Time => p.1 p.2 i)
  fun_prop

theorem normalized_projected_bridge (L : Length) (β : Duration) (X Y : R3) :
    (normalizedEuclideanBridge 1 β (fun _ => X) (fun _ => Y)).map
      (fun z => particlePath 1 L (projectedPath 1 L z) 0) =
      (OAI.HardSphere.Bridge.law.map
        (OAI.HardSphere.Bridge.leg β.val (fun j => X j) (fun j => Y j))).map
          (projectCoordinates L) := by
  rw [← SFLean.Full.W.PATH016.PhysicalBridgeLawCorrespondenceStatement_holds β X Y,
    Measure.map_map (continuous_projectCoordinates L).measurable
      SFLean.Full.W.PATH016.continuous_forget_particle.measurable]
  rfl

theorem normalized_position_ball (p : SlabParams) (hL : 1 ≤ (side p).val)
    (β : Duration) (X Y : R3) (s : Time) (hs : 0 < s.val) (hs1 : s.val < 1)
    (z : Torus (side p)) (R : ℝ) (hR : 0 ≤ R) :
    ((normalizedEuclideanBridge 1 β (fun _ => X) (fun _ => Y)).map
      (fun ω => particlePath 1 (side p) (projectedPath 1 (side p) ω) 0))
      (positionBall p s z R) ≤
        ENNReal.ofReal (packingConstant*
          (1+(Real.sqrt ((2*(OAI.HardSphere.Bridge.legVariance β.val s : ℝ))⁻¹))^3)*(2*R)^3) := by
  let B : Set Point := {x | torusDistance (side p) (fun j => (x j : AddCircle (side p).val)) z ≤ R}
  have hB : MeasurableSet B := by
    apply IsClosed.measurableSet
    apply isClosed_le _ continuous_const
    unfold torusDistance
    fun_prop
  rw [normalized_projected_bridge,
    Measure.map_apply (continuous_projectCoordinates (side p)).measurable
      (positionBall_measurable p s z R),
    Measure.map_apply (OAI.HardSphere.Bridge.leg_continuous β.val
      (fun j => X j) (fun j => Y j)).measurable
      ((positionBall_measurable p s z R).preimage (continuous_projectCoordinates (side p)).measurable)]
  change OAI.HardSphere.Bridge.law ((fun b =>
    OAI.HardSphere.Bridge.leg β.val (fun j => X j) (fun j => Y j) b s) ⁻¹' B) ≤ _
  rw [← Measure.map_apply (OAI.HardSphere.Bridge.leg_eval_measurable β.val
    (fun j => X j) (fun j => Y j) s) hB, OAI.HardSphere.Bridge.position_law]
  exact periodic_gaussian_ball (side p) hL _ _
    (OAI.HardSphere.Bridge.legVariance_pos β.property hs hs1).ne' z R hR

theorem singleBridge_position_ball (p : SlabParams) (hL : 1 ≤ (side p).val)
    (E : Exposed p) (i j : Row p) (s : Time) (hs : 0 < s.val) (hs1 : s.val < 1)
    (z : Torus (side p)) (R : ℝ) (hR : 0 ≤ R) :
    singleBridge p E i j (positionBall p s z R) ≤
      ENNReal.ofReal (packingConstant*(1+(Real.sqrt ((4*(slabDuration p).val)⁻¹))^3)) *
        ENNReal.ofReal (packingConstant*
          (1+(Real.sqrt ((2*(OAI.HardSphere.Bridge.legVariance (slabDuration p).val s : ℝ))⁻¹))^3)*(2*R)^3) := by
  let X := representative p.N (side p) E.1.1 i
  let Y := representative p.N (side p) E.1.2 j
  let A := positionBall p s z R
  have hA : MeasurableSet A := positionBall_measurable p s z R
  have hp := (continuous_particle 1 (side p) 0).measurable
  have hproj := (SFLean.Full.W.PATH010.continuous_projectedPath 1 (side p)).measurable
  unfold singleBridge torusBridge
  rw [Measure.map_apply hp hA, Measure.sum_apply _ (hA.preimage hp)]
  have he (k : Sector 1) :
      ((euclideanBridge 1 (slabDuration p) (fun _ => X)
        (liftedEndpoint 1 (side p) (fun _ => Y) k)).map (projectedPath 1 (side p)))
          ((fun ω => particlePath 1 (side p) ω 0) ⁻¹' A) =
      endpointWeight 1 (slabDuration p) (fun _ => X)
        (liftedEndpoint 1 (side p) (fun _ => Y) k) *
      ((normalizedEuclideanBridge 1 (slabDuration p) (fun _ => X)
        (liftedEndpoint 1 (side p) (fun _ => Y) k)).map
          (fun ω => particlePath 1 (side p) (projectedPath 1 (side p) ω) 0)) A := by
    rw [Measure.map_apply hproj (hA.preimage hp), euclideanBridge, Measure.smul_apply,
      Measure.map_apply (f := fun ω => particlePath 1 (side p) (projectedPath 1 (side p) ω) 0)
        (hp.comp hproj) hA]
    rfl
  change (∑' k : Sector 1,
    ((euclideanBridge 1 (slabDuration p) (fun _ => X)
      (liftedEndpoint 1 (side p) (fun _ => Y) k)).map (projectedPath 1 (side p)))
        ((fun ω => particlePath 1 (side p) ω 0) ⁻¹' A)) ≤ _
  simp_rw [he]
  have hb (k : Sector 1) :
      ((normalizedEuclideanBridge 1 (slabDuration p) (fun _ => X)
        (liftedEndpoint 1 (side p) (fun _ => Y) k)).map
          (fun ω => particlePath 1 (side p) (projectedPath 1 (side p) ω) 0)) A ≤
      ENNReal.ofReal (packingConstant*
        (1+(Real.sqrt ((2*(OAI.HardSphere.Bridge.legVariance (slabDuration p).val s : ℝ))⁻¹))^3)*(2*R)^3) := by
    have hy : liftedEndpoint 1 (side p) (fun _ => Y) k =
        fun _ => liftedEndpoint 1 (side p) (fun _ => Y) k 0 := by
      funext a
      congr 1
      exact Subsingleton.elim _ _
    rw [hy]
    exact normalized_position_ball p hL (slabDuration p) X _ s hs hs1 z R hR
  apply (ENNReal.tsum_le_tsum (fun k => mul_le_mul le_rfl (hb k) bot_le bot_le)).trans
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul (endpoint_weight_sum (side p) hL (slabDuration p) X Y) le_rfl bot_le bot_le

end SFLean.Full.W.LTX030
