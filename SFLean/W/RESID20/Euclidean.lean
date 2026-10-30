module

public import SFLean.W.RESID20.EuclideanSplit
public import SFLean.W.RESID20.Weight

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID20
open SFLean.Full.Contrib.AMM
open SFLean.Full.Thermal.Slab SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths

def kineticTime (a : Application) (σ : Assignment a.q.N (a.nstar + 1))
    (u : Duration) (i : Fin a.q.N) : Duration :=
  ⟨kineticCoefficient 3 σ i * u.val, by
    have hc : 0 < kineticCoefficient 3 σ i := by cases hi : σ i <;> norm_num [kineticCoefficient, hi]
    exact mul_pos hc u.property⟩

theorem kineticTime_double (a : Application) (σ : Assignment a.q.N (a.nstar + 1))
    (u : Duration) (i : Fin a.q.N) :
    kineticTime a σ (addDuration u u) i =
      addDuration (kineticTime a σ u i) (kineticTime a σ u i) := by
  apply Subtype.ext
  dsimp [kineticTime, addDuration]
  ring

theorem prefixTime_half (s t : Duration) (v : Time) : prefixTime s s v = prefixTime t t v := by
  apply Subtype.ext
  change s.val / (s.val + s.val) * v.val = t.val / (t.val + t.val) * v.val
  congr 1
  have hs := s.property
  have ht := t.property
  field_simp

theorem suffixTime_half (s t : Duration) (v : Time) : suffixTime s s v = suffixTime t t v := by
  apply Subtype.ext
  change (s.val + s.val * v.val) / (s.val + s.val) =
    (t.val + t.val * v.val) / (t.val + t.val)
  have hs := s.property
  have ht := t.property
  field_simp

def mixedEuclidean (a : Application) (W : R3 → ℝ) (u : Duration)
    (σ : Assignment a.q.N (a.nstar + 1)) (X Y : Start a.q.N) : ℝ≥0∞ :=
  ∫⁻ w, sectorWeight a W u.val σ w ∂Measure.pi (fun i =>
    euclideanBridge 1 (kineticTime a σ u i) (fun _ => X i) (fun _ => Y i))

attribute [local irreducible] sectorWeight mixedEuclidean euclideanBridge kineticTime

theorem measurable_mixedEuclidean (a : Application) (ha : a.Valid)
    (W : R3 → ℝ) (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : Duration) (σ : Assignment a.q.N (a.nstar + 1)) :
    Measurable (fun p : Start a.q.N × Start a.q.N => mixedEuclidean a W u σ p.1 p.2) := by
  have hm : Measurable (fun p : Start a.q.N × Start a.q.N => Measure.pi (fun i =>
      euclideanBridge 1 (kineticTime a σ u i) (fun _ => p.1 i) (fun _ => p.2 i))) := by
    refine SFLean.Full.W.LTX021.measurable_pi_finite
      (fun p : Start a.q.N × Start a.q.N => fun i => euclideanBridge 1
        (kineticTime a σ u i) (fun _ => p.1 i) (fun _ => p.2 i)) ?_ ?_
    · intro i
      exact (SFLean.Full.W.PATH024.measurable_euclideanBridge 1 (kineticTime a σ u i)).comp
        (show Measurable (fun p : Start a.q.N × Start a.q.N =>
          ((fun _ : Fin 1 => p.1 i), (fun _ : Fin 1 => p.2 i))) by fun_prop)
    · intro p i
      exact SFLean.Full.W.PATH012.euclideanBridge_finite 1 _ _ _
  unfold mixedEuclidean
  exact (Measure.measurable_lintegral (measurable_sectorWeight a ha W hW u.val σ)).comp hm

theorem mixedEuclidean_half_convolution (a : Application) (ha : a.Valid)
    (W : R3 → ℝ) (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : Duration) (σ : Assignment a.q.N (a.nstar + 1)) (X Z : Start a.q.N) :
    mixedEuclidean a W (addDuration u u) σ X Z =
      ∫⁻ Y, mixedEuclidean a W u σ X Y * mixedEuclidean a W u σ Y Z
        ∂configurationLebesgue a.q.N := by
  have hp (w : Fin a.q.N → Path 1) :
      (fun i => (splitEuclidean 1 (kineticTime a σ u i) (kineticTime a σ u i) (w i)).2.1) =
        prefixPaths u u w := by
    funext i
    apply ContinuousMap.ext
    intro t
    change w i (prefixTime _ _ t) = w i (prefixTime _ _ t)
    rw [prefixTime_half (kineticTime a σ u i) u]
  have hs (w : Fin a.q.N → Path 1) :
      (fun i => (splitEuclidean 1 (kineticTime a σ u i) (kineticTime a σ u i) (w i)).2.2) =
        suffixPaths u u w := by
    funext i
    apply ContinuousMap.ext
    intro t
    change w i (suffixTime _ _ t) = w i (suffixTime _ _ t)
    rw [suffixTime_half (kineticTime a σ u i) u]
  unfold mixedEuclidean
  simp_rw [kineticTime_double]
  calc
    _ = ∫⁻ w,
        sectorWeight a W u.val σ
          (fun i => (splitEuclidean 1 (kineticTime a σ u i) (kineticTime a σ u i) (w i)).2.1) *
        sectorWeight a W u.val σ
          (fun i => (splitEuclidean 1 (kineticTime a σ u i) (kineticTime a σ u i) (w i)).2.2)
        ∂Measure.pi (fun i => euclideanBridge 1
          (addDuration (kineticTime a σ u i) (kineticTime a σ u i))
          (fun _ => X i) (fun _ => Z i)) := by
      apply lintegral_congr
      intro w
      rw [hp, hs]
      exact sectorWeight_split a W hW u u σ w
    _ = _ := mixed_euclidean_split_integral a.q.N (kineticTime a σ u) X Z _ _
      (measurable_sectorWeight a ha W hW u.val σ)
      (measurable_sectorWeight a ha W hW u.val σ)

theorem mixedEuclidean_reverse (a : Application) (ha : a.Valid)
    (W : R3 → ℝ) (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : Duration) (σ : Assignment a.q.N (a.nstar + 1)) (X Y : Start a.q.N) :
    mixedEuclidean a W u σ X Y = mixedEuclidean a W u σ Y X := by
  let μ (i : Fin a.q.N) := euclideanBridge 1 (kineticTime a σ u i) (fun _ => X i) (fun _ => Y i)
  have (i : Fin a.q.N) : IsFiniteMeasure (μ i) := SFLean.Full.W.PATH012.euclideanBridge_finite 1 _ _ _
  have (i : Fin a.q.N) : IsFiniteMeasure ((μ i).map (SFLean.Full.W.MGX067.reversePath 1)) :=
    inferInstance
  have hh := Measure.pi_map_pi (μ := μ) (fun _ =>
    (SFLean.Full.W.MGX067.reversePath 1).measurable.aemeasurable)
  simp only [SFLean.Full.W.MGX067.euclideanBridge_reverse, μ] at hh
  unfold mixedEuclidean
  rw [← hh]
  have hm : Measurable (fun w : Fin a.q.N → Path 1 =>
      fun i => SFLean.Full.W.MGX067.reversePath 1 (w i)) :=
    Measurable.of_eval fun i => (SFLean.Full.W.MGX067.reversePath 1).measurable.comp
      (measurable_pi_apply i)
  symm
  calc
    _ = ∫⁻ w, sectorWeight a W u.val σ
        (fun i => SFLean.Full.W.MGX067.reversePath 1 (w i)) ∂Measure.pi μ :=
      lintegral_map (measurable_sectorWeight a ha W hW u.val σ) hm
    _ = _ := lintegral_congr (sectorWeight_reverse a W hW u.val σ)

end SFLean.Full.W.RESID20
