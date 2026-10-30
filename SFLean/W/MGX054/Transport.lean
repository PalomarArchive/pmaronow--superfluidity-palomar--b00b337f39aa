module

public import SFLean.Full.Magnetic.GraphNodes
public import OAI.Analysis.HardSphere.Operators.FreeResolventDenseRange

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX054

open SFLean.Full.Operators SFLean.Full.Magnetic

theorem circleLaw_eq (L : SFLean.Full.Operators.Length) :
    circleLaw L = (MeasureSpace.volume : Measure (AddCircle L.val)) := by
  unfold circleLaw
  have hr : realLebesgue = (MeasureSpace.volume : Measure ℝ) := rfl
  rw [hr, Measure.restrict_congr_set Ico_ae_eq_Ioc]
  simpa only [zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq

theorem torusLaw_eq (N : ℕ) (L : SFLean.Full.Operators.Length) :
    torusLaw N L = (MeasureSpace.volume : Measure (Configuration N L)) := by
  simp only [torusLaw, circleLaw_eq]
  rfl

def lpLawEquiv {X : Type*} [MeasurableSpace X] {μ ν : Measure X} (h : μ = ν) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν := by
  subst ν
  exact LinearIsometryEquiv.refl ℂ _

theorem lpLawEquiv_coeFn {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} (h : μ = ν) (f : Lp ℂ 2 μ) :
    (lpLawEquiv h f : X → ℂ) =ᵐ[μ] f := by
  subst ν
  exact Eventually.of_forall (fun _ => rfl)

theorem lpLawEquiv_toLp {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} (h : μ = ν) (f : X → ℂ) (hf : MemLp f 2 μ) :
    lpLawEquiv h (hf.toLp f) = (h ▸ hf).toLp f := by
  subst ν
  rfl

def scalarEquiv (N : ℕ) (L : SFLean.Full.Operators.Length) :
    TorusL2 N L ≃ₗᵢ[ℂ] OAI.HardSphere.ScalarL2 N L :=
  lpLawEquiv (torusLaw_eq N L)

theorem scalarEquiv_coeFn (N : ℕ) (L : SFLean.Full.Operators.Length)
    (f : TorusL2 N L) :
    (scalarEquiv N L f : Configuration N L → ℂ) =ᵐ[
      (MeasureSpace.volume : Measure (Configuration N L))] f := by
  have hfilter : ae (MeasureSpace.volume : Measure (Configuration N L)) ≤
      ae (torusLaw N L) := by rw [torusLaw_eq N L]
  exact Eventually.filter_mono hfilter (lpLawEquiv_coeFn (torusLaw_eq N L) f)

def jetEquiv (N : ℕ) (L : SFLean.Full.Operators.Length) :
    TorusJet N L ≃ₗᵢ[ℂ] OAI.HardSphere.HilbertJet N L :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ => scalarEquiv N L)

theorem freeLaw_eq (p : Problem) (t : ℝ) :
    freeLaw (freeProblem p) t = OAI.HardSphere.freePathLaw p.N p.M t := by
  unfold freeLaw OAI.HardSphere.freePathLaw
  rw [show torusLaw (freeProblem p).N (freeProblem p).M =
    (MeasureSpace.volume : Measure (Configuration p.N p.M)) from torusLaw_eq p.N p.M]
  rfl

theorem freeMultiplier (p : Problem) (t : ℝ) (x : Path p) :
    multiplier (freeProblem p) t x = 1 := by
  simp [multiplier, survival, freeProblem, potentialIntegral]
  exact fun _ _ _ => Set.mem_univ _

theorem freePairing_ae (p : Problem) (t : ℝ) (f g : Hilbert p) :
    pathPairing (freeProblem p) t f g =ᵐ[OAI.HardSphere.freePathLaw p.N p.M t]
      (fun x => inner ℂ
        (OAI.HardSphere.endpointPull p.N p.M t 0 (scalarEquiv p.N p.M f) x)
        (OAI.HardSphere.endpointPull p.N p.M t 1 (scalarEquiv p.N p.M g) x)) := by
  filter_upwards [OAI.HardSphere.endpointPull_ae p.N p.M t 0 (scalarEquiv p.N p.M f),
    OAI.HardSphere.endpointPull_ae p.N p.M t 1 (scalarEquiv p.N p.M g),
    (OAI.HardSphere.freePathLaw_marginal p.N p.M t 0).quasiMeasurePreserving.ae
      (scalarEquiv_coeFn p.N p.M f),
    (OAI.HardSphere.freePathLaw_marginal p.N p.M t 1).quasiMeasurePreserving.ae
      (scalarEquiv_coeFn p.N p.M g)] with x h0 h1 hf hg
  simp only [pathPairing, freeMultiplier, mul_one]
  change star (f (x 0)) * g (x 1) = _
  rw [h0, h1, hf, hg, RCLike.inner_apply, mul_comm]
  rfl

theorem donorFreeNorm (N : ℕ) (L : SFLean.Full.Operators.Length) (t : ℝ) :
    ‖OAI.HardSphere.freeTransition N L t‖ ≤ 1 := by
  unfold OAI.HardSphere.freeTransition
  calc
    _ ≤ ‖(OAI.HardSphere.endpointPull N L t 0).toContinuousLinearMap.adjoint‖ *
      ‖(OAI.HardSphere.endpointPull N L t 1).toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _)
        (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul _

def freeOperator (p : Problem) (t : ℝ) : Hilbert p →L[ℂ] Hilbert p :=
  (scalarEquiv p.N p.M).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((OAI.HardSphere.freeTransition p.N p.M t).comp
      (scalarEquiv p.N p.M).toContinuousLinearEquiv.toContinuousLinearMap)

theorem freeOperator_inner (p : Problem) (t : ℝ) (f g : Hilbert p) :
    inner ℂ f (freeOperator p t g) =
      inner ℂ (scalarEquiv p.N p.M f)
        (OAI.HardSphere.freeTransition p.N p.M t (scalarEquiv p.N p.M g)) := by
  rw [← (scalarEquiv p.N p.M).inner_map_map f (freeOperator p t g)]
  simp only [freeOperator, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.apply_symm_apply]

theorem freeOperator_pairing (p : Problem) (t : ℝ) :
    HasPathPairing (freeProblem p) t (freeOperator p t) := by
  intro f g
  rw [freeLaw_eq]
  refine ⟨(L2.integrable_inner
    (OAI.HardSphere.endpointPull p.N p.M t 0 (scalarEquiv p.N p.M f))
    (OAI.HardSphere.endpointPull p.N p.M t 1 (scalarEquiv p.N p.M g))).congr
      (freePairing_ae p t f g).symm, ?_⟩
  refine (freeOperator_inner p t f g).trans ?_
  rw [OAI.HardSphere.freeTransition,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  exact integral_congr_ae (freePairing_ae p t f g).symm

theorem freeOperator_norm (p : Problem) (t : ℝ) : ‖freeOperator p t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖(scalarEquiv p.N p.M).symm
    (OAI.HardSphere.freeTransition p.N p.M t (scalarEquiv p.N p.M f))‖ ≤ 1 * ‖f‖
  rw [(scalarEquiv p.N p.M).symm.norm_map]
  calc
    _ ≤ ‖OAI.HardSphere.freeTransition p.N p.M t‖ * ‖scalarEquiv p.N p.M f‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖f‖ := by
      rw [(scalarEquiv p.N p.M).norm_map]
      exact mul_le_mul_of_nonneg_right (donorFreeNorm p.N p.M t) (norm_nonneg _)

theorem freeTransition_eq (p : Problem) (t : ℝ) (ht : 0 ≤ t) :
    transition (freeProblem p) t = freeOperator p t := by
  have hs : TransitionSpec (freeProblem p) t (freeOperator p t) := by
    refine ⟨freeOperator_pairing p t, ?_⟩
    exact (freeOperator_norm p t).trans (by simp [freeProblem])
  have he : TransitionSpec (freeProblem p) t (transition (freeProblem p) t) := by
    unfold transition
    rw [max_eq_right ht]
    exact Classical.epsilon_spec ⟨freeOperator p t, hs⟩
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro f
  exact ((he.1 f g).2).trans ((hs.1 f g).2).symm

theorem heatDefect_eq (p : Problem) (t : ℝ) (ht : 0 ≤ t) (u : Hilbert p) :
    heatDefect p t u = ‖scalarEquiv p.N p.M u‖ ^ 2 -
      (inner ℂ (scalarEquiv p.N p.M u)
        (OAI.HardSphere.freeTransition p.N p.M t (scalarEquiv p.N p.M u))).re := by
  unfold heatDefect
  have hi : inner ℂ u (transition (freeProblem p) t u) =
      inner ℂ (scalarEquiv p.N p.M u)
        (OAI.HardSphere.freeTransition p.N p.M t (scalarEquiv p.N p.M u)) :=
    (congrArg (fun A : Hilbert p →L[ℂ] Hilbert p => inner ℂ u (A u))
      (freeTransition_eq p t ht)).trans (freeOperator_inner p t u u)
  exact congrArg₂ (fun a b : ℝ => a - b)
    (congrArg (fun r : ℝ => r ^ 2) ((scalarEquiv p.N p.M).norm_map u).symm)
    (congrArg Complex.re hi)

end SFLean.Full.W.MGX054
