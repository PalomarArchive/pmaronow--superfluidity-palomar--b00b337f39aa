module

public import SFLean.W.RESID20.Weight
public import SFLean.Full.Contrib.AMM24.HalfKernel

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID20
open SFLean.Full.Contrib.AMM SFLean.Full.Contrib.AMM24
open SFLean.Full.Thermal.Slab SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths
open SFLean.Full.W.F2SAN005 (assemblePaths)

theorem freeBridge_start (g : Geometry) (u : ℝ) (X Y : Start 1) :
    ∀ᵐ w ∂freeBridge g 1 u X Y, w zeroTime = X := by
  cases g with
  | container U =>
    exact (Measure.ae_smul_measure (OAIBridge.euclidean_endpoint 1 (duration u) X Y).2 _).mono
      (fun _ h => h.1)
  | torus L =>
    apply Measure.ae_sum_iff.mpr
    intro k
    exact (Measure.ae_smul_measure
      (OAIBridge.euclidean_endpoint 1 (duration u) X (liftedEndpoint 1 L Y k)).2 _).mono
        (fun _ h => h.1)

theorem mixedFieldKernel_zero_of_notMem (a : Application) (ha : a.Valid)
    (W : R3 → ℝ) (u : ℝ) (σ : Assignment a.q.N (a.nstar + 1)) (X Y : Start a.q.N)
    (hX : X ∉ @colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ) :
    mixedFieldKernel a W u σ X Y = 0 := by
  rw [mixedFieldKernel_weight a ha]
  let μ (i : Fin a.q.N) := freeBridge (SFLean.Full.Contrib.SUPT.native a.q).geometry 1
    (kineticCoefficient 3 σ i * u) (fun _ => X i) (fun _ => Y i)
  have (i : Fin a.q.N) : IsFiniteMeasure (μ i) := SFLean.Full.W.F2SAN005.freeBridge_finite _ _ _ _ _
  have he : ∀ᵐ w ∂Measure.pi μ, ∀ i, w i zeroTime = (fun _ => X i) :=
    ae_all_iff.mpr (fun i => (Measure.quasiMeasurePreserving_eval μ i).ae
      (freeBridge_start _ _ _ _))
  calc
    _ = ∫⁻ _w, (0 : ℝ≥0∞) ∂Measure.pi μ := by
      apply lintegral_congr_ae
      filter_upwards [he] with w hw
      apply Set.indicator_of_notMem
      intro hh
      apply hX
      have ht := hh zeroTime
      have heq : assemblePaths a.q.N w zeroTime = X := by
        funext i
        exact congrFun (hw i) 0
      exact heq ▸ ht
    _ = 0 := lintegral_zero

theorem symmetricMixedKernel_zero_of_notMem (a : Application) (ha : a.Valid)
    (W : R3 → ℝ) (u : ℝ) (σ τ : Assignment a.q.N (a.nstar + 1)) (X Y : Start a.q.N)
    (hX : X ∉ @colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ) :
    symmetricMixedKernel a W u σ τ X Y = 0 := by
  classical
  unfold symmetricMixedKernel
  have hz (π : Equiv.Perm (Fin a.q.N)) :
      (if (∀ i, τ i = σ (π i)) then
        mixedFieldKernel a W u σ X (fun i => Y (π.symm i)) else 0) = 0 := by
    split_ifs
    · exact mixedFieldKernel_zero_of_notMem a ha W u σ X _ hX
    · rfl
  simp only [hz, Finset.sum_const_zero, mul_zero]

theorem lintegral_sectorLaw (a : Application) (σ : Assignment a.q.N (a.nstar + 1))
    (hs : MeasurableSet (@colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ))
    (f : Start a.q.N → ℝ≥0∞)
    (hf : ∀ X, X ∉ @colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ → f X = 0) :
    (∫⁻ X, f X ∂SFLean.Full.Contrib.AMM24.sectorLaw a σ) =
      ∫⁻ X, f X ∂positionLaw (SFLean.Full.Contrib.SUPT.native a.q).geometry a.q.N := by
  classical
  change (∫⁻ X in @colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ,
    f X ∂positionLaw (SFLean.Full.Contrib.SUPT.native a.q).geometry a.q.N) = _
  rw [← lintegral_indicator hs]
  apply lintegral_congr
  intro X
  by_cases hx : X ∈ @colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx, hf X hx]

end SFLean.Full.W.RESID20
