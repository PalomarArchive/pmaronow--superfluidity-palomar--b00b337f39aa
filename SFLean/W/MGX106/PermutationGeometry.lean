module

public import SFLean.Full.Magnetic.SemigroupNodes
public import SFLean.W.OPW007.TorusInjective
public import OAI.Analysis.HardSphere.Geometry.ConfigurationPath
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX106
open SFLean.Full.Defs SFLean.Full.Magnetic

def permuteState (p : Problem) (σ : Equiv.Perm (Fin p.N)) (X : State p) : State p :=
  fun i => X (σ i)

def permutePath (p : Problem) (σ : Equiv.Perm (Fin p.N)) (x : Path p) : Path p :=
  ⟨fun s => permuteState p σ (x s), by unfold permuteState; fun_prop⟩

theorem permuteState_preserving (p : Problem) (σ : Equiv.Perm (Fin p.N)) :
    MeasurePreserving (permuteState p σ) (Operators.torusLaw p.N p.M)
      (Operators.torusLaw p.N p.M) := by
  let : IsFiniteMeasure (Operators.circleLaw p.M) := by
    rw [SFLean.Full.W.OPW007.circleLaw_eq_donor]
    infer_instance
  convert measurePreserving_piCongrLeft
    (fun _ : Fin p.N => Measure.pi (fun _ : Fin 3 => Operators.circleLaw p.M))
    σ.symm using 1
  · funext X i
    simp [permuteState, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_eq_cast]
  · rfl
  · rfl

theorem freeLaw_eq_donor (p : Problem) (t : ℝ) :
    freeLaw p t = OAI.HardSphere.freePathLaw p.N p.M t := by
  simp only [freeLaw, OAI.HardSphere.freePathLaw,
    SFLean.Full.W.OPW007.torusLaw_eq_donor]
  rfl

theorem freeLaw_marginal (p : Problem) (t : ℝ) (s : Paths.Time) :
    MeasurePreserving (fun x : Path p => x s) (freeLaw p t)
      (Operators.torusLaw p.N p.M) := by
  rw [freeLaw_eq_donor, SFLean.Full.W.OPW007.torusLaw_eq_donor]
  exact OAI.HardSphere.freePathLaw_marginal p.N p.M t s

theorem endpointMarginals : SFLean.Full.Magnetic.N8EndpointMarginalsStatement := by
  intro _ p t _ s
  exact freeLaw_marginal p t s

theorem permutePath_continuous (p : Problem) (σ : Equiv.Perm (Fin p.N)) :
    Continuous (permutePath p σ) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : Path p × Paths.Time => fun i => z.1 z.2 (σ i))
  fun_prop

theorem trajectory_continuous (p : Problem) (t : ℝ) :
    Continuous (fun z : (Paths.Direction p.N → C(Paths.Time, ℝ)) × State p =>
      trajectory p t z.1 z.2) := by
  exact OAI.HardSphere.freeTrajectory_continuous p.N p.M t

theorem permutePath_preserving (p : Problem) (t : ℝ) (σ : Equiv.Perm (Fin p.N)) :
    MeasurePreserving (permutePath p σ) (freeLaw p t) (freeLaw p t) := by
  let : IsProbabilityMeasure Paths.wiener := by
    let : IsProbabilityMeasure Paths.noiseLaw := by
      unfold Paths.noiseLaw
      infer_instance
    unfold Paths.wiener
    infer_instance
  let : IsProbabilityMeasure (coordinateWiener p.N) := by
    unfold coordinateWiener
    infer_instance
  let : IsFiniteMeasure (Operators.circleLaw p.M) := by
    rw [SFLean.Full.W.OPW007.circleLaw_eq_donor]
    infer_instance
  let R := fun w : Paths.Direction p.N → C(Paths.Time, ℝ) =>
    fun d : Paths.Direction p.N => w (σ d.1, d.2)
  let : IsFiniteMeasure (Operators.torusLaw p.N p.M) := by
    unfold Operators.torusLaw
    infer_instance
  have hR : MeasurePreserving R (coordinateWiener p.N) (coordinateWiener p.N) := by
    convert measurePreserving_piCongrLeft
      (fun _ : Paths.Direction p.N => Paths.wiener)
      (σ.symm.prodCongr (Equiv.refl (Fin 3))) using 1
    · funext w d
      simp [R, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
      rfl
    · rfl
    · rfl
  refine ⟨(permutePath_continuous p σ).measurable, ?_⟩
  rw [freeLaw, Measure.map_map (permutePath_continuous p σ).measurable
    (trajectory_continuous p t).measurable]
  have heq : (permutePath p σ ∘
      (fun z => trajectory p t z.1 z.2)) =
      (fun z => trajectory p t z.1 z.2) ∘ Prod.map R (permuteState p σ) := rfl
  rw [heq, ← Measure.map_map (trajectory_continuous p t).measurable
    (hR.prod (permuteState_preserving p σ)).measurable,
    (hR.prod (permuteState_preserving p σ)).map_eq]

theorem chartPath_permute (p : Problem) (σ : Equiv.Perm (Fin p.N))
    (x : Path p) (s : Paths.Time) (i : Fin p.N) :
    chartPath p (permutePath p σ x) s i = chartPath p x s (σ i) := by
  have hc : Continuous (fun s => Paths.representative p.N p.M (permutePath p σ x s)) ↔
      Continuous (fun s => Paths.representative p.N p.M (x s)) := by
    simp only [continuous_pi_iff]
    change (∀ i, Continuous (fun s => Paths.representative p.N p.M (x s) (σ i))) ↔ _
    constructor
    · intro h i
      obtain ⟨j, rfl⟩ := σ.surjective i
      exact h j
    · intro h i
      exact h (σ i)
  by_cases h : Continuous (fun s => Paths.representative p.N p.M (x s))
  · simp only [chartPath, dite_eq_left h, dite_eq_left (hc.mpr h)]
    rfl
  · simp only [chartPath, dite_eq_right h, dite_eq_right (hc.not.mpr h)]
    rfl

theorem pathArea_permute (p : Problem) (σ : Equiv.Perm (Fin p.N)) (x : Path p) :
    pathArea p (permutePath p σ x) = pathArea p x := by
  have heq (i : Fin p.N) :
      Paths.containerParticlePath p.N (chartPath p (permutePath p σ x)) i =
      Paths.containerParticlePath p.N (chartPath p x) (σ i) := by
    apply ContinuousMap.ext
    intro s
    exact chartPath_permute p σ x s i
  simp only [pathArea, heq]
  exact Equiv.sum_comp σ (fun i =>
    Paths.singleArea p.center (Paths.containerParticlePath p.N (chartPath p x) i))

theorem survival_permute (p : Problem) (hp : PermutationInvariant p)
    (σ : Equiv.Perm (Fin p.N)) (x : Path p) :
    permutePath p σ x ∈ survival p ↔ x ∈ survival p := by
  change (∀ s, permuteState p σ (x s) ∈ p.domain) ↔ ∀ s, x s ∈ p.domain
  exact forall_congr' fun s => (hp.1 σ (x s)).symm

theorem freeLaw_finite (p : Problem) (t : ℝ) : IsFiniteMeasure (freeLaw p t) := by
  rw [freeLaw_eq_donor]
  unfold OAI.HardSphere.freePathLaw
  infer_instance

theorem timeLaw_finite : IsFiniteMeasure timeLaw := by
  let : IsFiniteMeasure (Operators.realLebesgue.restrict (Icc 0 1)) := by
    change IsFiniteMeasure ((MeasureSpace.volume : Measure ℝ).restrict (Icc 0 1))
    infer_instance
  unfold timeLaw
  infer_instance

theorem potentialIntegral_permute (p : Problem) (hp : Valid p)
    (hperm : PermutationInvariant p) (t : ℝ) (σ : Equiv.Perm (Fin p.N)) :
    ∀ᵐ x ∂freeLaw p t,
      potentialIntegral p t (permutePath p σ x) = potentialIntegral p t x := by
  let := freeLaw_finite p t
  let := timeLaw_finite
  have hV : Measurable p.potential := hp.2.2.2.1
  have hm : MeasurableSet {z : Paths.Time × Path p |
      p.potential (permuteState p σ (z.2 z.1)) = p.potential (z.2 z.1)} := by
    apply measurableSet_eq_fun
    · exact hV.comp ((permuteState_preserving p σ).measurable.comp
        (by fun_prop : Continuous (fun z : Paths.Time × Path p => z.2 z.1)).measurable)
    · exact hV.comp
        (by fun_prop : Continuous (fun z : Paths.Time × Path p => z.2 z.1)).measurable
  have he : ∀ᵐ s ∂timeLaw, ∀ᵐ x ∂freeLaw p t,
      p.potential (permuteState p σ (x s)) = p.potential (x s) :=
    Eventually.of_forall fun s =>
      (freeLaw_marginal p t s).quasiMeasurePreserving.ae (hperm.2 σ)
  filter_upwards [(Measure.ae_ae_comm hm).mp he] with x hx
  exact congrArg (fun r : ℝ => t * r) (integral_congr_ae hx)

theorem multiplier_permute (p : Problem) (hp : Valid p)
    (hperm : PermutationInvariant p) (t : ℝ) (σ : Equiv.Perm (Fin p.N)) :
    ∀ᵐ x ∂freeLaw p t, multiplier p t (permutePath p σ x) = multiplier p t x := by
  filter_upwards [potentialIntegral_permute p hp hperm t σ] with x hx
  by_cases hs : x ∈ survival p
  · have hs' := (survival_permute p hperm σ x).mpr hs
    simp only [multiplier, Set.indicator_of_mem hs, Set.indicator_of_mem hs',
      pathArea_permute p σ x, hx]
  · have hs' := (survival_permute p hperm σ x).not.mpr hs
    simp only [multiplier, Set.indicator_of_notMem hs, Set.indicator_of_notMem hs']

end SFLean.Full.W.MGX106
