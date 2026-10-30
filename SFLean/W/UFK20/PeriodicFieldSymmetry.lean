module

public import SFLean.Full.Contrib.UFK.PeriodicFieldLeaves
public import SFLean.W.MGX067.BridgeReversal
public import SFLean.W.PATH011.BridgeSymmetries
public import SFLean.W.HFKA.BridgeWeights
public import SFLean.W.HFKA06.KernelIntegrability
public import SFLean.W.OPW001.NamedLaw
public import OAI.Analysis.HardSphere.Bridges.BridgeAssemble

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK20

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA05
open SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def periodicBridgeLaw (ι : Type) [Fintype ι] : Measure (ι → C(Time, ℝ)) :=
  Measure.pi (fun _ : ι => OAI.HardSphere.Wiener.bridgeLaw)

def periodicBridge {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ) (t : Duration)
    (x y : ι → ℝ) (b : ι → C(Time, ℝ)) : C(Time, Periodic ι L) :=
  ⟨fun s => periodicProject ι L (fun i => x i + s.val * (y i - x i) +
    Real.sqrt (2 * κ i * t.val) * b i s), by
    unfold periodicProject
    fun_prop⟩

def reversePeriodicBridge {ι : Type} :
    (ι → C(Time, ℝ)) ≃ᵐ (ι → C(Time, ℝ)) where
  toFun b i := OAI.HardSphere.Wiener.bridgeReverse (b i)
  invFun b i := OAI.HardSphere.Wiener.bridgeReverse (b i)
  left_inv b := by ext i s; exact congrArg (b i) (OAI.HardSphere.Wiener.reverseTime_reverse s)
  right_inv b := by ext i s; exact congrArg (b i) (OAI.HardSphere.Wiener.reverseTime_reverse s)
  measurable_toFun := Measurable.of_eval fun i =>
    OAI.HardSphere.Wiener.bridgeReverse.continuous.measurable.comp (measurable_pi_apply i)
  measurable_invFun := Measurable.of_eval fun i =>
    OAI.HardSphere.Wiener.bridgeReverse.continuous.measurable.comp (measurable_pi_apply i)

theorem opTimeLaw_eq_volume : Fix2.OP.timeLaw = (MeasureSpace.volume : Measure Defs.Paths.Time) := by
  rw [Fix2.OP.timeLaw, SFLean.Full.W.OPW001.realLebesgue_eq,
    ← unitInterval.measurePreserving_coe.map_eq, Measure.map_map]
  · have he : (Fix2.OP.clampTime ∘ ((↑) : Defs.Paths.Time → ℝ)) = id := by
      funext u
      apply Subtype.ext
      simp only [Function.comp_apply, Fix2.OP.clampTime]
      simp [min_eq_right u.2.2, max_eq_right u.2.1]
    rw [he, Measure.map_id]
  · exact (by unfold Fix2.OP.clampTime; fun_prop)
  · exact continuous_subtype_val.measurable

theorem reversePeriodicBridge_preserving (ι : Type) [Fintype ι] :
    MeasurePreserving (reversePeriodicBridge (ι := ι))
      (periodicBridgeLaw ι) (periodicBridgeLaw ι) := by
  unfold reversePeriodicBridge periodicBridgeLaw
  exact measurePreserving_pi _ _ (fun _ => OAI.HardSphere.Wiener.bridgeReverse_preserving)

theorem bridgeNoise_map_periodicBridgeLaw (ι : Type) [Fintype ι] [DecidableEq ι] :
    (bridgeNoiseLaw ι).map (fun ω i => Defs.Paths.bridge (ω i)) = periodicBridgeLaw ι := by
  let : IsProbabilityMeasure Defs.Paths.noiseLaw := by
    unfold Defs.Paths.noiseLaw
    infer_instance
  unfold bridgeNoiseLaw periodicBridgeLaw
  rw [Measure.pi_map_pi (fun _ => Defs.Paths.measurable_bridge.aemeasurable)]
  exact congrArg Measure.pi (funext fun _ => Defs.Paths.OAIBridge.bridge_correspondence.2)

theorem periodicBridge_measurable (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ) (t : Duration) (x y : ι → ℝ) :
    Measurable (periodicBridge (ι := ι) L κ t x y) := by
  let F (b : ι → C(Time, ℝ)) : C(Time, Periodic ι L) := periodicBridge L κ t x y b
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : (ι → C(Time, ℝ)) × Time => fun i =>
      ((x i + z.2.val * (y i - x i) +
        Real.sqrt (2 * κ i * t.val) * z.1 i z.2 : ℝ) : AddCircle L.val))
    fun_prop
  exact hF.measurable

omit [Fintype ι] [DecidableEq ι] in
theorem periodicPathWeight_reverse (L : Operators.Length) (G : Set (Periodic ι L))
    (V : Periodic ι L → ℝ) (t : Duration) (p : C(Time, Periodic ι L)) :
    pathWeight G V t (fun s => p (OAI.HardSphere.Wiener.reverseTime s)) =
      pathWeight G V t p := by
  classical
  have hs : (∀ s, p (OAI.HardSphere.Wiener.reverseTime s) ∈ G) ↔ ∀ s, p s ∈ G := by
    constructor
    · intro h s
      simpa only [OAI.HardSphere.Wiener.reverseTime_reverse] using
        h (OAI.HardSphere.Wiener.reverseTime s)
    · intro h s
      exact h _
  have hi : (∫ s, V (p (OAI.HardSphere.Wiener.reverseTime s)) ∂Fix2.OP.timeLaw) =
      ∫ s, V (p s) ∂Fix2.OP.timeLaw := by
    rw [opTimeLaw_eq_volume]
    exact unitInterval.measurePreserving_symm.integral_comp
      unitInterval.symmMeasurableEquiv.measurableEmbedding (fun s => V (p s))
  have hs' : (∀ s : Time, p (OAI.HardSphere.Wiener.reverseTime s) ∈ G) =
      (∀ s : Time, p s ∈ G) := propext hs
  rw [pathWeight, pathWeight, hs', hi]

theorem periodicBridge_reverse (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ) (t : Duration) (x y : ι → ℝ)
    (k : ι → ℤ) (b : ι → C(Time, ℝ)) :
    periodicBridge L κ t y (fun i => x i + L.val * (k i : ℝ))
        (reversePeriodicBridge b) =
      ⟨fun s => periodicProject ι L (fun i =>
        x i + (OAI.HardSphere.Wiener.reverseTime s).val *
          (y i - L.val * (k i : ℝ) - x i) +
          Real.sqrt (2 * κ i * t.val) * b i (OAI.HardSphere.Wiener.reverseTime s)), by
        unfold periodicProject
        fun_prop⟩ := by
  ext s i
  change ((y i + s.val * (x i + L.val * (k i : ℝ) - y i) +
      Real.sqrt (2 * κ i * t.val) * b i (OAI.HardSphere.Wiener.reverseTime s) : ℝ) :
      AddCircle L.val) =
    ((x i + (OAI.HardSphere.Wiener.reverseTime s).val *
      (y i - L.val * (k i : ℝ) - x i) +
      Real.sqrt (2 * κ i * t.val) * b i (OAI.HardSphere.Wiener.reverseTime s) : ℝ) :
      AddCircle L.val)
  have hs : (OAI.HardSphere.Wiener.reverseTime s).val = 1 - s.val := rfl
  have he : y i + s.val * (x i + L.val * (k i : ℝ) - y i) +
      Real.sqrt (2 * κ i * t.val) * b i (OAI.HardSphere.Wiener.reverseTime s) =
      x i + (OAI.HardSphere.Wiener.reverseTime s).val *
        (y i - L.val * (k i : ℝ) - x i) +
        Real.sqrt (2 * κ i * t.val) * b i (OAI.HardSphere.Wiener.reverseTime s) +
        L.val * (k i : ℝ) := by rw [hs]; ring
  rw [he, AddCircle.coe_add, SFLean.Full.W.PATH011.period_mul_zero, add_zero]

theorem periodicBridgeWeight_integral (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ) (t : Duration) (G : Set (Periodic ι L))
    (hG : IsOpen G) (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ)
    (hbound : ∀ x, |V x| ≤ M) (x y : ι → ℝ) :
    (∫ ω, pathWeight G V t (fun s => periodicProject ι L (fun i =>
      x i + s.val * (y i - x i) + Real.sqrt (2 * κ i * t.val) *
        Defs.Paths.bridge (ω i) s)) ∂bridgeNoiseLaw ι) =
    ∫ b, pathWeight G V t (periodicBridge L κ t x y b) ∂periodicBridgeLaw ι := by
  let q (ω : ι → Defs.Paths.Noise) : ι → C(Time, ℝ) :=
    fun i => Defs.Paths.bridge (ω i)
  have hq : Measurable q := by
    apply Measurable.of_eval
    intro i
    exact Defs.Paths.measurable_bridge.comp (measurable_pi_apply i)
  have hf : Measurable (fun b : ι → C(Time, ℝ) =>
      pathWeight G V t (periodicBridge L κ t x y b)) :=
    (SFLean.Full.W.HFKA.measurable_pathWeight G hG V hV M hbound t).comp
      (periodicBridge_measurable ι L κ t x y)
  rw [← bridgeNoise_map_periodicBridgeLaw ι]
  rw [integral_map hq.aemeasurable hf.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with ω
  rfl

theorem periodicBridgeWeight_integral_reverse (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ) (t : Duration) (G : Set (Periodic ι L))
    (V : Periodic ι L → ℝ) (x y : ι → ℝ) (k : ι → ℤ) :
    (∫ b, pathWeight G V t
      (periodicBridge L κ t y (fun i => x i + L.val * (k i : ℝ)) b)
      ∂periodicBridgeLaw ι) =
    ∫ b, pathWeight G V t
      (periodicBridge L κ t x (fun i => y i - L.val * (k i : ℝ)) b)
      ∂periodicBridgeLaw ι := by
  rw [← (reversePeriodicBridge_preserving (ι := ι)).integral_comp'
    (fun b => pathWeight G V t
      (periodicBridge L κ t y (fun i => x i + L.val * (k i : ℝ)) b))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro b
  change pathWeight G V t (periodicBridge L κ t y
      (fun i => x i + L.val * (k i : ℝ)) (reversePeriodicBridge b)) = _
  rw [periodicBridge_reverse ι L κ t x y k b]
  exact periodicPathWeight_reverse L G V t
    (periodicBridge L κ t x (fun i => y i - L.val * (k i : ℝ)) b)

theorem gaussianDensity_periodic_reverse (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ) (t : Duration)
    (x y : ι → ℝ) (k : ι → ℤ) :
    gaussianDensity ι κ t
      (WithLp.toLp 2 x)
      (WithLp.toLp 2 (fun i => y i - L.val * (k i : ℝ))) =
    gaussianDensity ι κ t
      (WithLp.toLp 2 y)
      (WithLp.toLp 2 (fun i => x i + L.val * (k i : ℝ))) := by
  unfold gaussianDensity
  apply Finset.prod_congr rfl
  intro i hi
  have he : y i - L.val * (k i : ℝ) - x i =
      -((x i + L.val * (k i : ℝ)) - y i) := by ring
  rw [he, neg_sq]

theorem periodicMass_symmetric (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (V : Periodic ι L → ℝ)
    (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (t : Duration) (x y : Periodic ι L) :
    periodicMass ι L κ G V t x y = periodicMass ι L κ G V t y x := by
  let X : Euclidean ι := WithLp.toLp 2 (periodicRepresentative ι L x)
  let Y : Euclidean ι := WithLp.toLp 2 (periodicRepresentative ι L y)
  dsimp only [periodicMass]
  simp only [bridgePoint, WithLp.ofLp_toLp]
  rw [← (Equiv.neg (ι → ℤ)).tsum_eq]
  apply tsum_congr
  intro k
  simp only [Equiv.neg_apply, Pi.neg_apply, Int.cast_neg, mul_neg, ← sub_eq_add_neg]
  have hleft := periodicBridgeWeight_integral ι L κ t G hG V hV M hbound
    (periodicRepresentative ι L x)
    (fun i => periodicRepresentative ι L y i - L.val * (k i : ℝ))
  have hright := periodicBridgeWeight_integral ι L κ t G hG V hV M hbound
    (periodicRepresentative ι L y)
    (fun i => periodicRepresentative ι L x i + L.val * (k i : ℝ))
  have hrev := periodicBridgeWeight_integral_reverse ι L κ t G V
    (periodicRepresentative ι L x) (periodicRepresentative ι L y) k
  rw [hleft, hright, gaussianDensity_periodic_reverse ι L κ t
    (periodicRepresentative ι L x) (periodicRepresentative ι L y) k]
  apply congrArg ENNReal.ofReal
  exact congrArg (fun r : ℝ => gaussianDensity ι κ t
    (WithLp.toLp 2 (periodicRepresentative ι L y))
    (WithLp.toLp 2 (fun i => periodicRepresentative ι L x i + L.val * (k i : ℝ))) * r)
    hrev.symm

theorem periodicKernel_symmetric (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (V : Periodic ι L → ℝ)
    (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (t : Duration) (x y : Periodic ι L) :
    periodicKernel ι L κ G V t x y = periodicKernel ι L κ G V t y x := by
  unfold periodicKernel
  rw [periodicMass_symmetric ι L κ G hG V hV M hbound t x y]

theorem PeriodicFieldSymmetryStatement_holds :
    SFLean.Full.Contrib.UFK.PeriodicFieldSymmetryStatement := by
  intro ι _ _ L κ hκ G hG hzero V hV M hM hbound P hpair hnonpos t ht
  by_cases h0 : t = 0
  · subst t
    rw [hnonpos 0 le_rfl]
    change IsSelfAdjoint
      (1 : Operators.physicalSpace (periodicFormDomain ι L G) →L[ℂ]
        Operators.physicalSpace (periodicFormDomain ι L G))
    exact IsSelfAdjoint.one
      (Operators.physicalSpace (periodicFormDomain ι L G) →L[ℂ]
        Operators.physicalSpace (periodicFormDomain ι L G))
  · have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
    let d : Duration := ⟨t, ht'⟩
    letI : IsFiniteMeasure (periodicLaw ι L) :=
      SFLean.Full.W.HFKA06.periodicLaw_finite ι L
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro f g
    change inner ℂ (P t f) g = inner ℂ f (P t g)
    have hfg := hpair t ht' f g
    have hgf := hpair t ht' g f
    calc
      inner ℂ (P t f) g = starRingEnd ℂ (inner ℂ g (P t f)) := by
        rw [inner_conj_symm]
      _ = starRingEnd ℂ (∫ z, kernelPair (periodicLaw ι L)
          (periodicKernel ι L κ G V d) f g z ∂(periodicLaw ι L).prod (periodicLaw ι L)) :=
        congrArg (starRingEnd ℂ) hfg.2
      _ = ∫ z, starRingEnd ℂ (kernelPair (periodicLaw ι L)
          (periodicKernel ι L κ G V d) f g z) ∂(periodicLaw ι L).prod (periodicLaw ι L) :=
        (integral_conj).symm
      _ = ∫ z, starRingEnd ℂ (kernelPair (periodicLaw ι L)
          (periodicKernel ι L κ G V d) f g z.swap) ∂(periodicLaw ι L).prod (periodicLaw ι L) :=
        (integral_prod_swap (fun z : Periodic ι L × Periodic ι L =>
          starRingEnd ℂ (kernelPair (periodicLaw ι L)
            (periodicKernel ι L κ G V d) f g z))).symm
      _ = ∫ z, kernelPair (periodicLaw ι L) (periodicKernel ι L κ G V d) g f z
          ∂(periodicLaw ι L).prod (periodicLaw ι L) := by
        apply integral_congr_ae
        filter_upwards [] with z
        have hk : starRingEnd ℂ (periodicKernel ι L κ G V d z.2 z.1) =
            periodicKernel ι L κ G V d z.1 z.2 := by
          rw [periodicKernel_symmetric ι L κ G hG V hV M hbound d z.2 z.1]
          unfold periodicKernel
          split <;> simp
        change star (periodicKernel ι L κ G V d z.2 z.1) = _ at hk
        change star (star ((g : Lp ℂ 2 (periodicLaw ι L)) z.2) *
            periodicKernel ι L κ G V d z.2 z.1 *
            ((f : Lp ℂ 2 (periodicLaw ι L)) z.1)) =
          star ((f : Lp ℂ 2 (periodicLaw ι L)) z.1) *
            periodicKernel ι L κ G V d z.1 z.2 *
            ((g : Lp ℂ 2 (periodicLaw ι L)) z.2)
        rw [star_mul, star_mul, star_star, hk]
        ring
      _ = inner ℂ f (P t g) := hgf.2.symm

end SFLean.Full.W.UFK20
