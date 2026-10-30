module

public import SFLean.Full.Torus.MassNodes
public import SFLean.Full.Defs.Paths.LiftNodes
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.LTX048
open SFLean.Full.Defs.Paths SFLean.Full.Torus

def projectRow (L : Length) (x : ContainerPath 1) : C(Time, Torus L) :=
  particlePath 1 L (projectedPath 1 L x) 0

theorem continuous_projectRow (L : Length) : Continuous (projectRow L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath 1 × Time => project L (p.1 p.2 0))
  unfold project
  fun_prop

theorem displacement_projectRow (L : Length) (x : ContainerPath 1) :
    displacement L (projectRow L x) = x oneTime 0 - x zeroTime 0 :=
  displacement_eq_of_lift L _ (containerParticlePath 1 x 0) (fun _ _ => rfl)

theorem measurable_displacement (L : Length) : Measurable (displacement L) := by
  have hsurj : Function.Surjective (projectRow L) := by
    intro ω
    obtain ⟨z, hz⟩ := lift_exists L ω
    refine ⟨⟨fun t _ => z t, by fun_prop⟩, ?_⟩
    ext t c
    exact hz t c
  apply ((continuous_projectRow L).measurable.measurable_comp_iff_of_surjective hsurj).mp
  have he : displacement L ∘ projectRow L =
      fun x => x oneTime 0 - x zeroTime 0 := funext (displacement_projectRow L)
  rw [he]
  exact ((measurable_pi_apply 0).comp (ContinuousMap.measurable_eval oneTime)).sub
    ((measurable_pi_apply 0).comp (ContinuousMap.measurable_eval zeroTime))

def sectorDisplacement (L : Length) (X Y : R3) (k : Sector 1) : R3 :=
  Y + L.val • integerVector (k 0) - X

theorem short_sector_unique (L : Length) (hL : 80 < L.val) (X Y : R3)
    (k l : Sector 1) (hk : ‖sectorDisplacement L X Y k‖ ≤ 40)
    (hl : ‖sectorDisplacement L X Y l‖ ≤ 40) : k = l := by
  have hb : ‖sectorDisplacement L X Y k - sectorDisplacement L X Y l‖ ≤ 80 :=
    (norm_sub_le _ _).trans (by linarith)
  funext i c
  have hc := (PiLp.norm_apply_le
    (sectorDisplacement L X Y k - sectorDisplacement L X Y l) c).trans hb
  change |(Y c + L.val * (k 0 c : ℝ) - X c) -
    (Y c + L.val * (l 0 c : ℝ) - X c)| ≤ 80 at hc
  have he : (Y c + L.val * (k 0 c : ℝ) - X c) -
      (Y c + L.val * (l 0 c : ℝ) - X c) =
      L.val * ((k 0 c : ℝ) - (l 0 c : ℝ)) := by ring
  rw [he, abs_mul, abs_of_pos L.property] at hc
  have hkl : k 0 c = l 0 c := by
    by_contra hn
    have hi : (1 : ℝ) ≤ |((k 0 c - l 0 c : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn)
    simp only [Int.cast_sub] at hi
    nlinarith
  simpa only [Subsingleton.elim i 0] using hkl

def sectorRow (L : Length) (β : Duration) (X Y : R3) (k : Sector 1) :
    Measure C(Time, Torus L) :=
  (euclideanBridge 1 β (fun _ => X)
    (liftedEndpoint 1 L (fun _ => Y) k)).map (projectRow L)

def shortPaths (L : Length) : Set C(Time, Torus L) :=
  {ω | ‖displacement L ω‖ ≤ 40}

theorem measurableSet_shortPaths (L : Length) : MeasurableSet (shortPaths L) :=
  measurableSet_le (measurable_displacement L).norm measurable_const

theorem sectorRow_zero (L : Length) (β : Duration) (X Y : R3) (k : Sector 1)
    (hk : ¬ ‖sectorDisplacement L X Y k‖ ≤ 40) :
    sectorRow L β X Y k (shortPaths L) = 0 := by
  rw [sectorRow, Measure.map_apply (continuous_projectRow L).measurable
    (measurableSet_shortPaths L)]
  apply measure_eq_zero_iff_ae_notMem.mpr
  have he := (OAIBridge.euclidean_endpoint 1 β (fun _ => X)
    (liftedEndpoint 1 L (fun _ => Y) k)).2
  filter_upwards [Measure.ae_smul_measure he (endpointWeight 1 β (fun _ => X)
    (liftedEndpoint 1 L (fun _ => Y) k))] with x hx
  intro hm
  apply hk
  change ‖displacement L (projectRow L x)‖ ≤ 40 at hm
  rw [displacement_projectRow, hx.1, hx.2] at hm
  exact hm

theorem heatDensity_upper (β : Duration) (d : R3) :
    heatDensity β d ≤ (4 * Real.pi * β.val) ^ (-3 / 2 : ℝ) := by
  have hβ := β.property
  unfold heatDensity
  apply mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

theorem sectorRow_upper (L : Length) (β : Duration) (X Y : R3) (k : Sector 1) :
    sectorRow L β X Y k (shortPaths L) ≤
      ENNReal.ofReal ((4 * Real.pi * β.val) ^ (-3 / 2 : ℝ)) := by
  have hprob := (OAIBridge.euclidean_endpoint 1 β (fun _ => X)
    (liftedEndpoint 1 L (fun _ => Y) k)).1
  calc
    _ ≤ sectorRow L β X Y k univ := measure_mono (subset_univ _)
    _ = endpointWeight 1 β (fun _ => X) (liftedEndpoint 1 L (fun _ => Y) k) := by
      rw [sectorRow, Measure.map_apply (continuous_projectRow L).measurable
        MeasurableSet.univ, preimage_univ, euclideanBridge, Measure.smul_apply]
      simp only [measure_univ, smul_eq_mul, mul_one]
    _ = ENNReal.ofReal (heatDensity β (sectorDisplacement L X Y k)) := by
      simp [endpointWeight, sectorDisplacement, liftedEndpoint]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (heatDensity_upper β _)

theorem singleBridge_sum (p : SlabParams) (E : Exposed p) (i j : Row p) :
    singleBridge p E i j = Measure.sum (fun k : Sector 1 =>
      sectorRow (side p) (slabDuration p)
        (representative p.N (side p) E.1.1 i)
        (representative p.N (side p) E.1.2 j) k) := by
  have hparticle : Continuous (fun x : ConfigurationPath 1 (side p) =>
      particlePath 1 (side p) x 0) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ConfigurationPath 1 (side p) × Time => z.1 z.2 0)
    fun_prop
  have hprojection : Continuous (projectedPath 1 (side p)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ContainerPath 1 × Time =>
      projectConfiguration 1 (side p) (z.1 z.2))
    unfold projectConfiguration project
    fun_prop
  unfold singleBridge torusBridge
  rw [Measure.map_sum hparticle.measurable.aemeasurable]
  simp_rw [Measure.map_map hparticle.measurable hprojection.measurable]
  rfl

theorem shortBridge_upper (L : Length) (hL : 80 < L.val) (β : Duration) (X Y : R3) :
    (Measure.sum (sectorRow L β X Y)) (shortPaths L) ≤
      ENNReal.ofReal ((4 * Real.pi * β.val) ^ (-3 / 2 : ℝ)) := by
  classical
  rw [Measure.sum_apply _ (measurableSet_shortPaths L)]
  by_cases hex : ∃ k : Sector 1, ‖sectorDisplacement L X Y k‖ ≤ 40
  · obtain ⟨k, hk⟩ := hex
    rw [tsum_eq_single k]
    · exact sectorRow_upper L β X Y k
    · intro l hl
      apply sectorRow_zero
      intro hls
      exact hl (short_sector_unique L hL X Y l k hls hk)
  · have hz (k : Sector 1) : sectorRow L β X Y k (shortPaths L) = 0 :=
      sectorRow_zero L β X Y k (fun hk => hex ⟨k, hk⟩)
    simp only [hz, tsum_zero, zero_le]

theorem rowKernel_upper (p : SlabParams) (hs : standing p) (E : Exposed p)
    (i j : Row p) : rowKernel p E i j univ ≤ ENNReal.ofReal (zplus p) := by
  have hL : 80 < (side p).val := by
    have hK : 2000 ≤ p.K.val := hs.2.2.1
    change (80 : ℝ) < (p.K.val : ℝ)
    exact_mod_cast (show 80 < p.K.val by omega)
  have hsub : permitted p E i j ⊆ shortPaths (side p) := by
    intro ω hω
    exact (half_range p (E.1.1 i) (E.1.2 j) ω hω.1 hω.2.1).1
  change (singleBridge p E i j).restrict (permitted p E i j) univ ≤ _
  rw [Measure.restrict_apply_univ]
  calc
    _ ≤ singleBridge p E i j (shortPaths (side p)) := measure_mono hsub
    _ ≤ ENNReal.ofReal ((4 * Real.pi * (slabDuration p).val) ^ (-3 / 2 : ℝ)) := by
      rw [singleBridge_sum]
      exact shortBridge_upper (side p) hL (slabDuration p) _ _
    _ = ENNReal.ofReal (zplus p) := by
      congr 1
      unfold zplus slabDuration
      congr 1
      ring

theorem UniversalMassUpperStatement_holds :
    SFLean.Full.Torus.UniversalMassUpperStatement := by
  intro _ _ p hs E _ i _ j _
  exact rowKernel_upper p hs E i j

theorem mass_bounds_iff_crossed_lower : SFLean.Full.Torus.MassBoundsStatement ↔
    ∀ p, standing p → ∀ E, ValidTables p E →
      ∀ i ∈ rows p E, ∀ k ∈ rows p E,
      anchor p E i = anchor p E k ∨ face p (anchor p E i) (anchor p E k) →
      ∀ j ∈ slots p E, ∀ l ∈ slots p E, accessible p E i j → accessible p E k l →
        ENNReal.ofReal (zminus p) ≤ rowKernel p E i l univ := by
  constructor
  · intro h p hs E he
    exact (h p hs E he).2
  · intro h p hs E he
    exact ⟨fun i _ j _ => rowKernel_upper p hs E i j, h p hs E he⟩

end SFLean.Full.W.LTX048
