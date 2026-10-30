module

public import SFLean.W.AMM13.Geometry
public import SFLean.W.PATH011.BridgeSymmetries

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.AMM13
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AMM13

def prefixEvent (B : Set SinglePath) : Set (Path 1) :=
  {w | left (particle w 0) ∈ B}

def suffixEvent (B : Set SinglePath) : Set (Path 1) :=
  {w | right (particle w 0) ∈ B}

theorem particle_continuous : Continuous (fun w : Path 1 => particle w 0) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Path 1 × Time => p.1 p.2 0)
  fun_prop

theorem left_continuous : Continuous left := ContinuousMap.continuous_precomp leftTime
theorem right_continuous : Continuous right := ContinuousMap.continuous_precomp rightTime

theorem prefixEvent_measurable {B : Set SinglePath} (hB : MeasurableSet B) :
    MeasurableSet (prefixEvent B) :=
  hB.preimage (left_continuous.comp particle_continuous).measurable

theorem suffixEvent_measurable {B : Set SinglePath} (hB : MeasurableSet B) :
    MeasurableSet (suffixEvent B) :=
  hB.preimage (right_continuous.comp particle_continuous).measurable

theorem reverse_affine_half (β : Duration) (y z v : R3)
    (b : PATH011.BridgeCoordinates 1) :
    left (particle (PATH011.affinePaths 1 β (fun _ => z) (fun _ => y-v)
      (PATH011.reverseCoordinates 1 b)) 0) =
      Contrib.AMM13.translate (-v) (right
        (particle (PATH011.affinePaths 1 β (fun _ => y) (fun _ => z+v) b) 0)) := by
  ext a c
  have he : OAI.HardSphere.Wiener.reverseTime (leftTime a) = rightTime a := by
    apply Subtype.ext
    rfl
  change z c + (a.val/2)*((y c-v c)-z c) + Real.sqrt (2*β.val)*
    b (0,c) (OAI.HardSphere.Wiener.reverseTime (leftTime a)) =
    -v c + (y c+(1-a.val/2)*((z c+v c)-y c) +
      Real.sqrt (2*β.val)*b (0,c) (rightTime a))
  rw [he]
  ring

theorem euclidean_right_prefix (β : Duration) (y z v : R3) (B : Set SinglePath)
    (hB : MeasurableSet B) (hinv : TranslationInvariant B) :
    euclideanBridge 1 β (fun _ => y) (fun _ => z+v) (suffixEvent B) =
      euclideanBridge 1 β (fun _ => z) (fun _ => y-v) (prefixEvent B) := by
  have hw : endpointWeight 1 β (fun _ => y) (fun _ => z+v) =
      endpointWeight 1 β (fun _ => z) (fun _ => y-v) := by
    simp only [endpointWeight, Fin.prod_univ_one, heatDensity]
    rw [show y-v-z = -(z+v-y) by abel, norm_neg]
  have hm := (prefixEvent_measurable hB).preimage
    (PATH011.continuous_affinePaths 1 β (fun _ => z) (fun _ => y-v)).measurable
  have hprob : PATH011.coordinateLaw 1
      {b | PATH011.affinePaths 1 β (fun _ => y) (fun _ => z+v) b ∈ suffixEvent B} =
      PATH011.coordinateLaw 1
        {b | PATH011.affinePaths 1 β (fun _ => z) (fun _ => y-v) b ∈ prefixEvent B} := by
    change PATH011.coordinateLaw 1
      ((PATH011.affinePaths 1 β (fun _ => y) (fun _ => z+v)) ⁻¹' suffixEvent B) =
      PATH011.coordinateLaw 1
        ((PATH011.affinePaths 1 β (fun _ => z) (fun _ => y-v)) ⁻¹' prefixEvent B)
    rw [← (PATH011.reverseCoordinates_preserving 1).measure_preimage hm.nullMeasurableSet]
    congr 1
    ext b
    change _ ∈ B ↔ _ ∈ B
    rw [reverse_affine_half, hinv]
  simp only [euclideanBridge, Measure.smul_apply, smul_eq_mul]
  rw [PATH011.normalized_bridge_coordinates, PATH011.normalized_bridge_coordinates,
    Measure.map_apply (PATH011.continuous_affinePaths _ _ _ _).measurable
      (suffixEvent_measurable hB),
    Measure.map_apply (PATH011.continuous_affinePaths _ _ _ _).measurable
      (prefixEvent_measurable hB), hw]
  exact congrArg (fun x => endpointWeight 1 β (fun _ => z) (fun _ => y-v)*x) hprob

theorem freeBridge_right_prefix (g : Geometry) (u : ℝ) (y z : R3)
    (B : Set SinglePath) (hB : MeasurableSet B) (hinv : TranslationInvariant B) :
    freeBridge g 1 u (fun _ => y) (fun _ => z) (suffixEvent B) =
      freeBridge g 1 u (fun _ => z) (fun _ => y) (prefixEvent B) := by
  cases g with
  | container U =>
    simpa only [freeBridge, add_zero, sub_zero] using
      euclidean_right_prefix (duration u) y z 0 B hB hinv
  | torus L =>
    simp only [freeBridge, Measure.sum_apply _ (suffixEvent_measurable hB),
      Measure.sum_apply _ (prefixEvent_measurable hB)]
    calc
      _ = ∑' k : Sector 1, euclideanBridge 1 (duration u) (fun _ => z)
          (liftedEndpoint 1 L (fun _ => y) (-k)) (prefixEvent B) := by
        apply tsum_congr
        intro k
        have hy : liftedEndpoint 1 L (fun _ => y) (-k) =
            fun _ => y-L.val • integerVector (k 0) := by
          ext i c
          have hi : i = 0 := Subsingleton.elim _ _
          subst i
          change y c + L.val*((-k 0 c:ℤ):ℝ) = y c-L.val*(k 0 c:ℝ)
          rw [Int.cast_neg]
          ring
        have hz : liftedEndpoint 1 L (fun _ => z) k =
            fun _ => z+L.val • integerVector (k 0) := by
          funext i
          have hi : i = 0 := Subsingleton.elim _ _
          subst i
          rfl
        rw [hy, hz]
        exact euclidean_right_prefix (duration u) y z (L.val • integerVector (k 0)) B hB hinv
      _ = _ := (Equiv.neg (Sector 1)).tsum_eq (fun k : Sector 1 =>
        euclideanBridge 1 (duration u) (fun _ => z)
          (liftedEndpoint 1 L (fun _ => y) k) (prefixEvent B))

end SFLean.Full.W.AMM13
