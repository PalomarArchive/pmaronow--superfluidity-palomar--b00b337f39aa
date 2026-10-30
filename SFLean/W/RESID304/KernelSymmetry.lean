module

public import SFLean.W.CFD23.Kernel
public import SFLean.W.HFKA.BridgeWeights
public import SFLean.W.PATH011.BridgeSymmetries
public import SFLean.W.AFD09.WeightSymmetry

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID304
open SFLean.Full.Contrib SFLean.Full.Thermal.Energy


theorem timeLaw_eq : Fix2.OP.timeLaw =
    (MeasureSpace.volume : Measure Defs.Paths.Time) := by
  rw [Fix2.OP.timeLaw, OPW001.realLebesgue_eq,
    ← unitInterval.measurePreserving_coe.map_eq, Measure.map_map]
  · have he : (Fix2.OP.clampTime ∘ ((↑) : Defs.Paths.Time → ℝ)) = id := by
      funext u
      apply Subtype.ext
      simp only [Function.comp_apply, Fix2.OP.clampTime]
      simp [min_eq_right u.2.2, max_eq_right u.2.1]
    rw [he, Measure.map_id]
  · exact (by unfold Fix2.OP.clampTime; fun_prop)
  · exact continuous_subtype_val.measurable

open BHYP
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def pathLaw (ι : Type) [Fintype ι] : Measure (ι → C(Defs.Paths.Time, ℝ)) :=
  Measure.pi (fun _ => OAI.HardSphere.Wiener.bridgeLaw)

def flatBridge (t : Defs.Paths.Duration) (x y : Euclidean ι)
    (b : ι → C(Defs.Paths.Time, ℝ)) : C(Defs.Paths.Time, Euclidean ι) :=
  ⟨fun s => WithLp.toLp 2 (fun i => x i + s.val * (y i - x i) +
    Real.sqrt (2 * t.val) * b i s), by fun_prop⟩

theorem flatBridge_continuous (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    Continuous (flatBridge t x y) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (ι → C(Defs.Paths.Time, ℝ)) × Defs.Paths.Time =>
    WithLp.toLp 2 (fun i => x i + z.2.val * (y i - x i) +
      Real.sqrt (2 * t.val) * z.1 i z.2))
  fun_prop

theorem kernel_paths (G : Set (Euclidean ι)) (hG : IsOpen G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ) (hb : ∀ x, |V x| ≤ M)
    (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    euclideanKernel ι (fun _ => 1) G V t x y =
      (gaussianDensity ι (fun _ => 1) t x y *
        ∫ b, pathWeight G V t (flatBridge t x y b) ∂pathLaw ι : ℝ) := by
  let : IsProbabilityMeasure Defs.Paths.noiseLaw := by
    unfold Defs.Paths.noiseLaw
    infer_instance
  have hm : Measurable (fun ω : ι → Defs.Paths.Noise => fun i => Defs.Paths.bridge (ω i)) :=
    Measurable.of_eval fun i => Defs.Paths.measurable_bridge.comp (measurable_pi_apply i)
  have he : (bridgeNoiseLaw ι).map
      (fun ω i => Defs.Paths.bridge (ω i)) = pathLaw ι := by
    unfold bridgeNoiseLaw pathLaw
    rw [Measure.pi_map_pi (fun _ => Defs.Paths.measurable_bridge.aemeasurable)]
    exact congrArg Measure.pi (funext fun _ => Defs.Paths.OAIBridge.bridge_correspondence.2)
  have hf : Measurable (fun b => pathWeight G V t (flatBridge t x y b)) :=
    (HFKA.measurable_pathWeight G hG V hV M hb t).comp
      (flatBridge_continuous t x y).measurable
  rw [← he, integral_map hm.aemeasurable hf.aestronglyMeasurable]
  simp only [euclideanKernel]
  congr 2
  apply integral_congr_ae
  filter_upwards [] with ω
  congr 1
  funext s
  ext i
  simp [bridgePoint, flatBridge]

def reverseNoise : (ι → C(Defs.Paths.Time, ℝ)) ≃ᵐ (ι → C(Defs.Paths.Time, ℝ)) where
  toFun b i := OAI.HardSphere.Wiener.bridgeReverse (b i)
  invFun b i := OAI.HardSphere.Wiener.bridgeReverse (b i)
  left_inv b := by ext i s; exact congrArg (b i) (OAI.HardSphere.Wiener.reverseTime_reverse s)
  right_inv b := by ext i s; exact congrArg (b i) (OAI.HardSphere.Wiener.reverseTime_reverse s)
  measurable_toFun := Measurable.of_eval fun i =>
    OAI.HardSphere.Wiener.bridgeReverse.continuous.measurable.comp (measurable_pi_apply i)
  measurable_invFun := Measurable.of_eval fun i =>
    OAI.HardSphere.Wiener.bridgeReverse.continuous.measurable.comp (measurable_pi_apply i)

theorem reverseNoise_preserving :
    MeasurePreserving (reverseNoise (ι := ι)) (pathLaw ι) (pathLaw ι) :=
  measurePreserving_pi _ _ (fun _ => OAI.HardSphere.Wiener.bridgeReverse_preserving)

theorem weight_reverse (G : Set (Euclidean ι)) (V : Euclidean ι → ℝ)
    (t : Defs.Paths.Duration) (p : Defs.Paths.Time → Euclidean ι) :
    pathWeight G V t (fun s => p (OAI.HardSphere.Wiener.reverseTime s)) =
      pathWeight G V t p := by
  have hs : (∀ s, p (OAI.HardSphere.Wiener.reverseTime s) ∈ G) ↔ ∀ s, p s ∈ G := by
    constructor
    · intro h s
      simpa only [OAI.HardSphere.Wiener.reverseTime_reverse] using
        h (OAI.HardSphere.Wiener.reverseTime s)
    · intro h s; exact h _
  have hi : (∫ s, V (p (OAI.HardSphere.Wiener.reverseTime s)) ∂Fix2.OP.timeLaw) =
      ∫ s, V (p s) ∂Fix2.OP.timeLaw := by
    rw [timeLaw_eq]
    exact unitInterval.measurePreserving_symm.integral_comp
      unitInterval.symmMeasurableEquiv.measurableEmbedding (fun s => V (p s))
  simp only [pathWeight, hs, hi]

theorem kernel_symmetric (G : Set (Euclidean ι)) (hG : IsOpen G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ) (hb : ∀ x, |V x| ≤ M)
    (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    euclideanKernel ι (fun _ => 1) G V t x y =
      euclideanKernel ι (fun _ => 1) G V t y x := by
  rw [kernel_paths G hG V hV M hb, kernel_paths G hG V hV M hb]
  have hg : gaussianDensity ι (fun _ => 1) t x y =
      gaussianDensity ι (fun _ => 1) t y x := by
    simp only [gaussianDensity, sub_sq_comm]
  rw [hg]
  congr 2
  rw [← reverseNoise_preserving.integral_comp'
    (fun b => pathWeight G V t (flatBridge t y x b))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro b
  have he : (flatBridge t y x (reverseNoise b) : Defs.Paths.Time → Euclidean ι) =
      fun s => flatBridge t x y b (OAI.HardSphere.Wiener.reverseTime s) := by
    funext s
    ext i
    change y i + s.val * (x i - y i) +
      Real.sqrt (2 * t.val) * b i (OAI.HardSphere.Wiener.reverseTime s) =
      x i + (1 - s.val) * (y i - x i) +
      Real.sqrt (2 * t.val) * b i (OAI.HardSphere.Wiener.reverseTime s)
    ring
  dsimp only
  rw [he, weight_reverse]


def flatPerm (e : Equiv.Perm ι) (x : Euclidean ι) : Euclidean ι :=
  WithLp.toLp 2 (fun i => x (e i))

theorem kernel_permute (e : Equiv.Perm ι) (G : Set (Euclidean ι)) (hG : IsOpen G)
    (hGe : ∀ x, flatPerm e x ∈ G ↔ x ∈ G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (hVe : ∀ x, V (flatPerm e x) = V x)
    (M : ℝ) (hb : ∀ x, |V x| ≤ M) (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    euclideanKernel ι (fun _ => 1) G V t (flatPerm e x) (flatPerm e y) =
      euclideanKernel ι (fun _ => 1) G V t x y := by
  rw [kernel_paths G hG V hV M hb, kernel_paths G hG V hV M hb]
  have hg : gaussianDensity ι (fun _ => 1) t (flatPerm e x) (flatPerm e y) =
      gaussianDensity ι (fun _ => 1) t x y :=
    Equiv.prod_comp e (fun i => Real.rpow (4 * Real.pi * 1 * t.val) (-1 / 2 : ℝ) *
      Real.exp (-(y i - x i)^2 / (4 * 1 * t.val)))
  rw [hg]
  congr 2
  have hp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : ι => C(Defs.Paths.Time, ℝ)) e.symm)
      (pathLaw ι) (pathLaw ι) :=
    measurePreserving_piCongrLeft (fun _ : ι => OAI.HardSphere.Wiener.bridgeLaw) e.symm
  rw [← hp.integral_comp' (fun b =>
    pathWeight G V t (flatBridge t (flatPerm e x) (flatPerm e y) b))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro b
  have he : (flatBridge t (flatPerm e x) (flatPerm e y)
      ((MeasurableEquiv.piCongrLeft (fun _ : ι => C(Defs.Paths.Time, ℝ)) e.symm) b) :
        Defs.Paths.Time → Euclidean ι) = fun s => flatPerm e (flatBridge t x y b s) := by
    funext s
    ext i
    simp [flatBridge, flatPerm, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  dsimp only
  rw [he]
  simp only [pathWeight, hGe, hVe]

end SFLean.Full.W.RESID304
