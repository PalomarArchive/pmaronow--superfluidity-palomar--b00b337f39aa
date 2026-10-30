module

public import SFLean.W.AMM19.Metric
public import SFLean.W.F2SAN007.ColorBounds
public import SFLean.W.SDX004.Actions

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators ENNReal

namespace SFLean.Full.W.AMM19
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Fix2.SAND
open SFLean.Full.Contrib.AMM

theorem gradientValue_nonneg (a : Application) (X : Start a.q.N) :
    0 ≤ gradientValue a X :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (sq_nonneg _)

theorem gradientValue_measurable (a : Application) : Measurable (gradientValue a) := by
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.mul (((measurable_fderiv ℝ _).norm.comp
    (measurable_pi_apply i)).pow_const 2)

theorem gradientValue_bounded (a : Application) (ha : a.Valid) :
    ∃ R : ℝ, ∀ X, |gradientValue a X| ≤ R := by
  obtain ⟨K, hK⟩ := normalization_lipschitz a ha
  refine ⟨∑ _ : Fin a.q.N, 3*(K:ℝ)^2, fun X => ?_⟩
  rw [abs_of_nonneg (gradientValue_nonneg a X)]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hK) 2

theorem gradientValue_reindex (a : Application) (π : Equiv.Perm (Fin a.q.N))
    (X : Start a.q.N) : gradientValue a (fun i => X (π i)) = gradientValue a X := by
  unfold gradientValue
  exact Equiv.sum_comp π (fun i => 3*‖fderiv ℝ (colorNormalization a.k
    (SFLean.Full.Contrib.SUPT.native a.q) a.E a.lam (sites a.q a.A) a.nstar) (X i)‖^2)

theorem pathColorBounds (P : PathJob) (hP : P.Valid) : ColorBounds P.geometry := by
  have hU := SFLean.Full.W.F2SAN005.physicalRegion_open P hP
  have hregion (n : Fin (P.nstar+1)) : IsOpen (P.geometry.region n) :=
    SFLean.Full.W.F2SAN005.neighborhood_open _ _ _
  have hpair : IsOpen {xy : R3 × R3 | P.geometry.pairAllowed xy.1 xy.2} := by
    apply isOpen_lt continuous_const
    cases P.q.geometry <;> unfold distance torusDistance project <;> fun_prop
  refine ⟨SFLean.Full.W.F2SAN005.geometry_weight_nonneg P hP, ?_, ?_, ?_,
    (SFLean.Full.W.F2SAN007.originalAllowed_isOpen P.geometry hU hpair).measurableSet,
    fun σ => (SFLean.Full.W.F2SAN007.colorAllowed_isOpen P.geometry hU hregion hpair σ).measurableSet⟩
  · intro n
    exact (continuous_const.max (continuous_const.min (continuous_const.sub
      (SFLean.Full.W.F2SAN005.continuous_distanceTo P.q.geometry P.sites)))).measurable
  · intro n
    refine ⟨1, fun x => ?_⟩
    change |cutoff P.q.geometry P.sites n x| ≤ 1
    rw [abs_of_nonneg (SFLean.Full.W.F2SAN005.cutoff_nonneg _ _ _ _)]
    exact SFLean.Full.W.F2SAN005.cutoff_le_one _ _ _ _
  · intro n x hx
    exact SFLean.Full.W.F2SAN005.cutoff_eq_zero_of_not_mem _ _ _ _ hx

theorem positionLaw_permutation (g : Geometry) (N : ℕ) (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (SFLean.Full.W.SDX004.reindex π)
      (positionLaw g N) (positionLaw g N) := by
  let : IsLocallyFiniteMeasure euclideanLebesgue := by
    unfold euclideanLebesgue
    infer_instance
  have hp : MeasurePreserving (SFLean.Full.W.SDX004.reindex π)
      (configurationLebesgue N) (configurationLebesgue N) := by
    convert measurePreserving_piCongrLeft (fun _ : Fin N => euclideanLebesgue) π.symm using 1 <;>
      try rfl
    funext X i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
      SFLean.Full.W.SDX004.reindex]
  cases g with
  | container U => exact hp
  | torus L =>
    have hc : MeasurableSet (fundamentalCube N L) := by
      simp only [fundamentalCube, ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun c =>
        measurableSet_Ico.preimage
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) c).measurable.comp
            (measurable_pi_apply i))
    have he : SFLean.Full.W.SDX004.reindex π ⁻¹' fundamentalCube N L =
        fundamentalCube N L := by
      ext X
      simp only [mem_preimage, fundamentalCube, mem_ofPred_eq, SFLean.Full.W.SDX004.reindex]
      exact π.forall_congr_right (q := fun i => ∀ c, X i c ∈ Ico 0 L.val)
    simpa only [positionLaw, startLaw, he] using hp.restrict_preimage hc

theorem pathPermutationInvariant (P : PathJob) : PermutationInvariantLaw P.geometry :=
  fun π => positionLaw_permutation P.q.geometry P.q.N π

end SFLean.Full.W.AMM19
