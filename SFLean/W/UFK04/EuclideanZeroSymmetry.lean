module

public import SFLean.Full.Contrib.UFK.EuclideanZeroLeaves
public import SFLean.Full.Defs.Paths.OAIBridge
public import OAI.Analysis.HardSphere.Bridges.BridgeAssemble

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK04

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.UFK
open SFLean.Full.Defs.Paths

abbrev BridgeCoordinates (ι : Type) := ι → C(Time, ℝ)

def bridgeCoordinateLaw (ι : Type) [Fintype ι] : Measure (BridgeCoordinates ι) :=
  Measure.pi (fun _ : ι => OAI.HardSphere.Wiener.bridgeLaw)

def bridgeCoordinatesOfNoise {ι : Type} (ω : ι → Noise) : BridgeCoordinates ι :=
  fun i => bridge (ω i)

def reverseBridgeCoordinates {ι : Type} (b : BridgeCoordinates ι) : BridgeCoordinates ι :=
  fun i => OAI.HardSphere.Wiener.bridgeReverse (b i)

theorem bridgeCoordinatesOfNoise_preserving (ι : Type) [Fintype ι] :
    MeasurePreserving (bridgeCoordinatesOfNoise (ι := ι)) (bridgeNoiseLaw ι)
      (bridgeCoordinateLaw ι) := by
  refine ⟨Measurable.of_eval (fun i => measurable_bridge.comp (measurable_pi_apply i)), ?_⟩
  have hscalar : MeasurePreserving bridge noiseLaw OAI.HardSphere.Wiener.bridgeLaw :=
    ⟨measurable_bridge, SFLean.Full.Defs.Paths.OAIBridge.bridge_correspondence.2⟩
  have hpi := measurePreserving_pi (fun _ : ι => noiseLaw)
    (fun _ : ι => OAI.HardSphere.Wiener.bridgeLaw) (fun _ => hscalar)
  exact hpi.map_eq

theorem reverseBridgeCoordinates_preserving (ι : Type) [Fintype ι] :
    MeasurePreserving (reverseBridgeCoordinates (ι := ι))
      (bridgeCoordinateLaw ι) (bridgeCoordinateLaw ι) :=
  measurePreserving_pi _ _
    (fun _ => OAI.HardSphere.Wiener.bridgeReverse_preserving)

def affineBridgePath {ι : Type} (β : Duration) (x y : Euclidean ι)
    (b : BridgeCoordinates ι) : C(Time, Euclidean ι) :=
  ⟨fun s => WithLp.toLp 2 (fun i => x i + s.val * (y i - x i) +
      Real.sqrt (2 * β.val) * b i s), by fun_prop⟩

theorem affineBridgePath_continuous {ι : Type} (β : Duration) (x y : Euclidean ι) :
    Continuous (affineBridgePath β x y) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (BridgeCoordinates ι) × Time =>
    WithLp.toLp 2 (fun i => x i + p.2.val * (y i - x i) +
      Real.sqrt (2 * β.val) * p.1 i p.2))
  fun_prop

theorem affineBridgePath_reverse {ι : Type} (β : Duration) (x y : Euclidean ι)
    (b : BridgeCoordinates ι) (s : Time) :
    affineBridgePath β y x (reverseBridgeCoordinates b) s =
      affineBridgePath β x y b (OAI.HardSphere.Wiener.reverseTime s) := by
  ext i
  change y i + s.val * (x i - y i) + Real.sqrt (2 * β.val) *
      b i (OAI.HardSphere.Wiener.reverseTime s) =
    x i + (OAI.HardSphere.Wiener.reverseTime s).val * (y i - x i) +
      Real.sqrt (2 * β.val) * b i (OAI.HardSphere.Wiener.reverseTime s)
  have htime : (OAI.HardSphere.Wiener.reverseTime s).val = 1 - s.val := rfl
  rw [htime]
  ring

def pathStaysIn {ι : Type} (G : Set (Euclidean ι))
    (γ : C(Time, Euclidean ι)) : Prop :=
  ∀ s, γ s ∈ G

theorem pathStaysIn_isOpen {ι : Type} {G : Set (Euclidean ι)} (hG : IsOpen G) :
    IsOpen {γ : C(Time, Euclidean ι) | pathStaysIn G γ} := by
  simpa only [Set.range_subset_iff, pathStaysIn] using
    (ContinuousMap.isOpen_setOfPred_range_subset (X := Time) hG)

def bridgeSurvivalEvent {ι : Type} (G : Set (Euclidean ι)) (β : Duration)
    (x y : Euclidean ι) : Set (BridgeCoordinates ι) :=
  {b | pathStaysIn G (affineBridgePath β x y b)}

def bridgeSurvivalMass {ι : Type} [Fintype ι] (G : Set (Euclidean ι))
    (β : Duration) (x y : Euclidean ι) : ℝ :=
  (bridgeCoordinateLaw ι).real (bridgeSurvivalEvent G β x y)

theorem bridgeSurvivalMass_reverse {ι : Type} [Fintype ι] (G : Set (Euclidean ι))
    (hG : IsOpen G) (β : Duration) (x y : Euclidean ι) :
    bridgeSurvivalMass G β x y = bridgeSurvivalMass G β y x := by
  let A := bridgeSurvivalEvent G β x y
  let B := bridgeSurvivalEvent G β y x
  have hB : MeasurableSet B :=
    (pathStaysIn_isOpen hG).measurableSet.preimage
      (affineBridgePath_continuous β y x).measurable
  have hpre : reverseBridgeCoordinates ⁻¹' B = A := by
    ext b
    change (∀ s, affineBridgePath β y x (reverseBridgeCoordinates b) s ∈ G) ↔
      (∀ s, affineBridgePath β x y b s ∈ G)
    simp_rw [affineBridgePath_reverse]
    constructor
    · intro h s
      simpa using h (OAI.HardSphere.Wiener.reverseTime s)
    · intro h s
      exact h (OAI.HardSphere.Wiener.reverseTime s)
  change (bridgeCoordinateLaw ι).real A = (bridgeCoordinateLaw ι).real B
  rw [← hpre]
  change ((bridgeCoordinateLaw ι) (reverseBridgeCoordinates ⁻¹' B)).toReal = _
  exact congrArg ENNReal.toReal
    ((reverseBridgeCoordinates_preserving ι).measure_preimage hB.nullMeasurableSet)

theorem affineBridgePath_noise_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    (β : Duration) (x y : Euclidean ι) (ω : ι → Noise) (s : Time) :
    affineBridgePath β x y (bridgeCoordinatesOfNoise ω) s =
      bridgePoint ι (fun _ => 1) β x y ω s := by
  ext i
  simp [affineBridgePath, bridgeCoordinatesOfNoise, bridgePoint]

theorem bridgePathWeight_integral {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Set (Euclidean ι)) (hG : IsOpen G) (β : Duration)
    (x y : Euclidean ι) :
    (∫ ω, pathWeight G (fun _ => 0) β
        (fun s => bridgePoint ι (fun _ => 1) β x y ω s) ∂bridgeNoiseLaw ι) =
      bridgeSurvivalMass G β x y := by
  let B := bridgeSurvivalEvent G β x y
  let E := bridgeCoordinatesOfNoise (ι := ι) ⁻¹' B
  have hB : MeasurableSet B :=
    (pathStaysIn_isOpen hG).measurableSet.preimage
      (affineBridgePath_continuous β x y).measurable
  have hE : MeasurableSet E :=
    hB.preimage (bridgeCoordinatesOfNoise_preserving ι).measurable
  have hEvent (ω : ι → Noise) :
      (∀ s, bridgePoint ι (fun _ => 1) β x y ω s ∈ G) ↔ ω ∈ E := by
    simp only [E, B, Set.mem_preimage]
    exact forall_congr' (fun s => by rw [← affineBridgePath_noise_eq β x y ω s])
  have hfun :
      (fun ω => pathWeight G (fun _ => 0) β
        (fun s => bridgePoint ι (fun _ => 1) β x y ω s)) =
      E.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases h : ∀ s, bridgePoint ι (fun _ => 1) β x y ω s ∈ G
    · have he : ω ∈ E := (hEvent ω).mp h
      rw [pathWeight, if_pos h]
      simp [he]
    · have hn : ω ∉ E := fun he => h ((hEvent ω).mpr he)
      rw [pathWeight, if_neg h]
      simp [hn]
  calc
    _ = ∫ ω, E.indicator (fun _ => (1 : ℝ)) ω ∂bridgeNoiseLaw ι := by rw [hfun]
    _ = (bridgeNoiseLaw ι).real E := integral_indicator_one hE
    _ = bridgeSurvivalMass G β x y := by
      change ((bridgeNoiseLaw ι) E).toReal = _
      exact congrArg ENNReal.toReal
        ((bridgeCoordinatesOfNoise_preserving ι).measure_preimage hB.nullMeasurableSet)

theorem euclideanZeroKernel_symmetric {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Set (Euclidean ι)) (hG : IsOpen G) (β : Duration) (x y : Euclidean ι) :
    euclideanKernel ι (fun _ => 1) G (fun _ => 0) β x y =
      euclideanKernel ι (fun _ => 1) G (fun _ => 0) β y x := by
  have hden : gaussianDensity ι (fun _ => 1) β x y =
      gaussianDensity ι (fun _ => 1) β y x := by
    unfold gaussianDensity
    apply Finset.prod_congr rfl
    intro i hi
    have hs : (y i - x i) ^ 2 = (x i - y i) ^ 2 := by ring
    rw [hs]
  unfold euclideanKernel
  rw [bridgePathWeight_integral G hG β x y,
    bridgePathWeight_integral G hG β y x, bridgeSurvivalMass_reverse G hG β x y, hden]

theorem EuclideanZeroSymmetryStatement_holds :
    SFLean.Full.Contrib.UFK.EuclideanZeroSymmetryStatement := by
  intro ι _ _ G hG _hb P hpair hzero t ht
  by_cases ht0 : t = 0
  · subst t
    rw [hzero 0 le_rfl]
    exact IsSelfAdjoint.one
      (Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ]
        Operators.physicalSpace (euclideanFormDomain ι G))
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    let β : Duration := ⟨t, htpos⟩
    letI : SFinite (euclideanLaw ι) := by
      change SFinite ((EuclideanSpace.basisFun ι ℝ).toBasis.addHaar)
      infer_instance
    let swapEquiv : Euclidean ι × Euclidean ι ≃ᵐ Euclidean ι × Euclidean ι :=
      MeasurableEquiv.prodComm
    have hkernel (x y : Euclidean ι) :
        star (euclideanKernel ι (fun _ => 1) G (fun _ => 0) β x y) =
          euclideanKernel ι (fun _ => 1) G (fun _ => 0) β y x := by
      rw [euclideanZeroKernel_symmetric G hG β x y]
      simp [euclideanKernel]
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro f g
    change inner ℂ (P t f) g = inner ℂ f (P t g)
    rw [← inner_conj_symm, (hpair t htpos f g).2, (hpair t htpos g f).2,
      ← integral_conj]
    calc
      (∫ z, star (kernelPair (euclideanLaw ι)
        (euclideanKernel ι (fun _ => 1) G (fun _ => 0) β) f g z)
        ∂((euclideanLaw ι).prod (euclideanLaw ι))) =
          ∫ z, kernelPair (euclideanLaw ι)
            (euclideanKernel ι (fun _ => 1) G (fun _ => 0) β) g f z.swap
            ∂((euclideanLaw ι).prod (euclideanLaw ι)) := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall fun z => by
                simp only [kernelPair, Prod.swap, star_mul, star_star, hkernel]
                ring
      _ = ∫ z, kernelPair (euclideanLaw ι)
          (euclideanKernel ι (fun _ => 1) G (fun _ => 0) β) g f z
          ∂((euclideanLaw ι).prod (euclideanLaw ι)) := by
            exact (Measure.measurePreserving_swap
              (μ := euclideanLaw ι) (ν := euclideanLaw ι)).integral_comp
                swapEquiv.measurableEmbedding
                (fun z : Euclidean ι × Euclidean ι => kernelPair (euclideanLaw ι)
                  (euclideanKernel ι (fun _ => 1) G (fun _ => 0) β) g f z)

end SFLean.Full.W.UFK04
