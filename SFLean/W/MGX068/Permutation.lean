module

public import SFLean.W.MGX068.Measure

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.MGX068
open SFLean.Full.Defs SFLean.Full.Magnetic

def permutePath {N : ℕ} (σ : Equiv.Perm (Fin N))
    (x : Paths.ContainerPath N) : Paths.ContainerPath N :=
  ⟨fun t i => x t (σ i), by fun_prop⟩

theorem permutePath_continuous {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Continuous (permutePath σ) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : Paths.ContainerPath N × Paths.Time => fun i => z.1 z.2 (σ i))
  fun_prop

def pathPermutation {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Paths.ContainerPath N ≃ᵐ Paths.ContainerPath N where
  toFun := permutePath σ
  invFun := permutePath σ.symm
  left_inv x := by ext t i c; simp [permutePath]
  right_inv x := by ext t i c; simp [permutePath]
  measurable_toFun := (permutePath_continuous σ).measurable
  measurable_invFun := (permutePath_continuous σ.symm).measurable

def permuteNoise {N : ℕ} (σ : Equiv.Perm (Fin N))
    (ω : Paths.Direction N → Paths.Noise) : Paths.Direction N → Paths.Noise :=
  fun d => ω (σ d.1, d.2)

theorem permuteNoise_preserving {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (permuteNoise σ) (Paths.independentNoise N)
      (Paths.independentNoise N) := by
  let : IsProbabilityMeasure Paths.noiseLaw := by unfold Paths.noiseLaw; infer_instance
  have h := measurePreserving_piCongrLeft (fun _ : Paths.Direction N => Paths.noiseLaw)
    (σ.symm.prodCongr (Equiv.refl (Fin 3)))
  convert h using 1 <;> try rfl
  funext ω d
  simp [permuteNoise, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rfl

theorem normalized_bridge_permutation {N : ℕ} (β : Paths.Duration)
    (X Y : Paths.Start N) (σ : Equiv.Perm (Fin N)) :
    (Paths.normalizedEuclideanBridge N β X Y).map (pathPermutation σ) =
      Paths.normalizedEuclideanBridge N β (fun i => X (σ i)) (fun i => Y (σ i)) := by
  have h := permuteNoise_preserving σ
  unfold Paths.normalizedEuclideanBridge
  rw [Measure.map_map (pathPermutation σ).measurable (Paths.measurable_euclideanPaths N β X Y)]
  conv_rhs => rw [← h.map_eq]
  rw [Measure.map_map (Paths.measurable_euclideanPaths N β _ _) h.measurable]
  rfl

theorem endpointWeight_permutation {N : ℕ} (β : Paths.Duration)
    (X Y : Paths.Start N) (σ : Equiv.Perm (Fin N)) :
    Paths.endpointWeight N β (fun i => X (σ i)) (fun i => Y (σ i)) =
      Paths.endpointWeight N β X Y := by
  exact Equiv.prod_comp σ (fun i => ENNReal.ofReal (Paths.heatDensity β (Y i - X i)))

theorem bridge_permutation {N : ℕ} (β : Paths.Duration)
    (X Y : Paths.Start N) (σ : Equiv.Perm (Fin N)) :
    (Paths.euclideanBridge N β X Y).map (pathPermutation σ) =
      Paths.euclideanBridge N β (fun i => X (σ i)) (fun i => Y (σ i)) := by
  unfold Paths.euclideanBridge
  rw [Measure.map_smul _ (pathPermutation σ).measurable.aemeasurable,
    normalized_bridge_permutation, endpointWeight_permutation]

theorem area_permutation {N : ℕ} (center : Paths.R3) (x : Paths.ContainerPath N)
    (σ : Equiv.Perm (Fin N)) :
    Paths.area N center (⟨Equiv.refl _, (Equiv.refl _).bijective⟩, permutePath σ x) =
      Paths.area N center (⟨Equiv.refl _, (Equiv.refl _).bijective⟩, x) := by
  change (∑ i, Paths.singleArea center (Paths.containerParticlePath N x (σ i))) = _
  exact Equiv.sum_comp σ (fun i => Paths.singleArea center (Paths.containerParticlePath N x i))

theorem bridge_multiplier_permutation (p : Problem) (hp : Valid p)
    (hperm : PermutationInvariant p) (β : Duration) (X Y : Paths.Start p.N)
    (σ : Equiv.Perm (Fin p.N)) :
    (fun x => bridgeMultiplier p β (permutePath σ x)) =ᵐ[Paths.euclideanBridge p.N β X Y]
      bridgeMultiplier p β := by
  classical
  have hm : Measurable (fun Z : State p => p.potential (fun i => Z (σ i))) :=
    hp.2.2.2.1.comp (by fun_prop)
  have ha := bridge_potential_ae p.M β X Y _ _ hm hp.2.2.2.1 (hperm.2 σ)
  have hb := Measure.ae_smul_measure ha (Paths.endpointWeight p.N β X Y)
  filter_upwards [hb] with x hx
  have hpot : (∫ t, p.potential
      (Paths.projectConfiguration p.N p.M (permutePath σ x t)) ∂timeLaw) =
      ∫ t, p.potential (Paths.projectConfiguration p.N p.M (x t)) ∂timeLaw :=
    integral_congr_ae hx
  have hsurv : (∀ t, Paths.projectConfiguration p.N p.M (permutePath σ x t) ∈ p.domain) ↔
      ∀ t, Paths.projectConfiguration p.N p.M (x t) ∈ p.domain := by
    exact forall_congr' (fun t =>
      (hperm.1 σ (Paths.projectConfiguration p.N p.M (x t))).symm)
  simp only [bridgeMultiplier, Set.indicator, area_permutation, hpot]
  exact if_congr hsurv rfl rfl

theorem N17PermutationStatement_holds : SFLean.Full.Magnetic.N17PermutationStatement := by
  intro p hp hperm β σ X Y hX hY
  have h := bridge_permutation β (Paths.representative p.N p.M X)
    (Paths.representative p.N p.M Y) σ
  change (Paths.euclideanBridge p.N β (Paths.representative p.N p.M X)
    (Paths.representative p.N p.M Y)).map (pathPermutation σ) =
      Paths.euclideanBridge p.N β
        (Paths.representative p.N p.M (fun i => X (σ i)))
        (Paths.representative p.N p.M (fun i => Y (σ i))) at h
  unfold kernel
  rw [← h, integral_map_equiv]
  exact integral_congr_ae (bridge_multiplier_permutation p hp hperm β _ _ σ)

end SFLean.Full.W.MGX068
