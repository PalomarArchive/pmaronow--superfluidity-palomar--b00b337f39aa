module

public import SFLean.W.SLW042.RelabeledComposition

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW042
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem bind_smul_right {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (f : A → Measure B) (hf : Measurable f) (c : ℝ≥0∞) :
    μ.bind (fun a => c • f a) = c • μ.bind f := by
  have hc : Measurable (fun a => c • f a) := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    exact measurable_const.mul ((Measure.measurable_coe hB).comp hf)
  ext B hB
  rw [Measure.bind_apply hB hc.aemeasurable, Measure.smul_apply,
    Measure.bind_apply hB hf.aemeasurable]
  simp only [Measure.smul_apply, smul_eq_mul]
  exact lintegral_const_mul c ((Measure.measurable_coe hB).comp hf)

theorem permutation_double_sum {A : Type*} [MeasurableSpace A] (N : ℕ)
    (f : Equiv.Perm (Fin N) → Measure A) :
    Measure.sum (fun π => Measure.sum (fun τ => f (τ * π))) =
      (N.factorial : ℝ≥0∞) • Measure.sum f := by
  have he (π : Equiv.Perm (Fin N)) : Measure.sum (fun τ => f (τ * π)) = Measure.sum f :=
    Measure.sum_comp_equiv (Equiv.mulRight π) f
  simp_rw [he]
  ext B hB
  rw [Measure.sum_apply _ hB]
  simp [tsum_fintype, Measure.smul_apply, smul_eq_mul, Fintype.card_perm]

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

theorem raw_pair_expansion [T2Space X] [BorelSpace X] [RegularSpace X] [SecondCountableTopology X]
    (G : Gas N X) (hf : ∀ s Y Z, IsFiniteMeasure (G.bridge s Y Z))
    (s t : Duration) (Y Z U : Config N X) :
    ((rawSlab G s (Y,U)).prod (rawSlab G t (U,Z))).map (fun p => binaryCat G s t p.1 p.2) =
      ((N.factorial : ℝ≥0∞)⁻¹)^2 •
        Measure.sum (fun π : Equiv.Perm (Fin N) => Measure.sum (fun τ : Equiv.Perm (Fin N) =>
          joinedFactor G s t Y Z π τ U)) := by
  letI (π : Equiv.Perm (Fin N)) := fixedFactor_finite G s Y U π (hf s Y _)
  letI (τ : Equiv.Perm (Fin N)) := fixedFactor_finite G t U Z τ (hf t U _)
  have hb := measurable_binaryCat G s t
  change (((N.factorial : ℝ≥0∞)⁻¹ • Measure.sum (fixedFactor G s Y U)).prod
    ((N.factorial : ℝ≥0∞)⁻¹ • Measure.sum (fixedFactor G t U Z))).map
      (fun p => binaryCat G s t p.1 p.2) = _
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.map_smul _ hb.aemeasurable,
    Measure.map_smul _ hb.aemeasurable, smul_smul, ← pow_two]
  simp_rw [Measure.prod_sum_left, Measure.prod_sum_right, Measure.map_sum hb.aemeasurable]
  rfl

theorem rawSlab_composition [T2Space X] [BorelSpace X] [RegularSpace X] [SecondCountableTopology X]
    (G : Gas N X)
    (hm : ∀ s, Measurable (fun c : Config N X × Config N X => G.bridge s c.1 c.2))
    (hf : ∀ s Y Z, IsFiniteMeasure (G.bridge s Y Z)) (hS : MeasurableSet G.survival)
    (hR : ∀ s Y Z (π : Equiv.Perm (Fin N)), (G.bridge s Y Z).map (relabelPath π) =
      G.bridge s (fun i => Y (π i)) (fun i => Z (π i)))
    (hI : ∀ (π : Equiv.Perm (Fin N)) x, relabelPath π x ∈ G.survival ↔ x ∈ G.survival)
    (hP : ∀ π : Equiv.Perm (Fin N),
      MeasurePreserving (fun U : Config N X => fun i => U (π i)) (cutMeasure G) (cutMeasure G))
    (hD : ∀ π : Equiv.Perm (Fin N), ∀ U : Config N X,
      (fun i => U (π i)) ∈ G.configurations ↔ U ∈ G.configurations)
    (hK : ∀ (s t : Duration) Y Z, Y ∈ G.configurations → Z ∈ G.configurations →
      (cutMeasure G).bind (fun U => ((killedBridge G s Y U).prod (killedBridge G t U Z)).map
        (concatPaths G s t)) = killedBridge G (addDuration s t) Y Z)
    (s t : Duration) (Y Z : Config N X) (hY : Y ∈ G.configurations) (hZ : Z ∈ G.configurations) :
    (cutMeasure G).bind (fun U =>
      ((rawSlab G s (Y,U)).prod (rawSlab G t (U,Z))).map
        (fun p => binaryCat G s t p.1 p.2)) = rawSlab G (addDuration s t) (Y,Z) := by
  have hJ (π τ : Equiv.Perm (Fin N)) : Measurable (joinedFactor G s t Y Z π τ) :=
    measurable_finite_prod_map (fun U => fixedFactor G s Y U π) (fun U => fixedFactor G t U Z τ)
      ((measurable_fixedFactor G s (hm s) hS π).comp (measurable_const.prodMk measurable_id))
      ((measurable_fixedFactor G t (hm t) hS τ).comp (measurable_id.prodMk measurable_const))
      (fun U => fixedFactor_finite G s Y U π (hf s Y _))
      (fun U => fixedFactor_finite G t U Z τ (hf t U _))
      _ (measurable_binaryCat G s t)
  have hsum : Measurable (fun U => Measure.sum (fun π : Equiv.Perm (Fin N) =>
      Measure.sum (fun τ : Equiv.Perm (Fin N) => joinedFactor G s t Y Z π τ U))) :=
    SFLean.Full.W.PATH030.measurable_measure_sum _ (fun π =>
      SFLean.Full.W.PATH030.measurable_measure_sum _ (hJ π))
  simp_rw [raw_pair_expansion G hf]
  rw [bind_smul_right _ _ hsum]
  rw [SFLean.Full.W.PATH030.bind_sum_right _ _ (fun π =>
    SFLean.Full.W.PATH030.measurable_measure_sum _ (hJ π))]
  simp_rw [SFLean.Full.W.PATH030.bind_sum_right _ _ (hJ _),
    joinedFactor_composition G hm hf hS hR hI hP hD hK s t Y Z hY hZ]
  rw [permutation_double_sum, smul_smul]
  have h₀ : (N.factorial : ℝ≥0∞) ≠ 0 := by simp [Nat.factorial_ne_zero]
  have htop : (N.factorial : ℝ≥0∞) ≠ ⊤ := by simp
  have hc : (N.factorial : ℝ≥0∞)⁻¹ ^ 2 * (N.factorial : ℝ≥0∞) = (N.factorial : ℝ≥0∞)⁻¹ := by
    rw [pow_two, mul_assoc, ENNReal.inv_mul_cancel h₀ htop, mul_one]
  rw [hc]
  rfl

end SFLean.Full.W.SLW042
