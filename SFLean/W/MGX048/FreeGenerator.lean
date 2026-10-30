module

public import SFLean.W.MGX048.Tests
public import OAI.Analysis.HardSphere.PathBounds.PathTailConstant

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX048
open SFLean.Full.Defs SFLean.Full.Magnetic

def endpointAverage (p : Problem) (t : ℝ) (f : State p → ℂ) (X : State p) : ℂ :=
  ∫ w, f (Paths.projectConfiguration p.N p.M
    (liftedFreePath p t X w Paths.oneTime)) ∂coordinateWiener p.N

def laplacian (p : Problem) (f : State p → ℂ) (X : State p) : ℂ :=
  -(∑ d : Paths.Direction p.N,
    Operators.torusDerivative p.N p.M (Operators.torusDerivative p.N p.M f d) d X)

theorem projected_liftedFreePath (p : Problem) (t : ℝ) (X : State p)
    (w : Paths.Direction p.N → C(Paths.Time, ℝ)) (s : Paths.Time) :
    Paths.projectConfiguration p.N p.M (liftedFreePath p t X w s) =
      OAI.HardSphere.freeTrajectory p.N p.M t w X s := by
  ext i c
  change ((Paths.representative p.N p.M X i c +
    Real.sqrt (2*t) * w (i,c) s : ℝ) : AddCircle p.M.val) = _
  rw [QuotientAddGroup.mk_add]
  congr 1
  exact AddCircle.coe_equivIco

theorem endpointAverage_eq_donor (p : Problem) (t : ℝ) (f : State p → ℂ) :
    endpointAverage p t f = OAI.HardSphere.killedAverage p.N p.M (-1) t f := by
  funext X
  unfold endpointAverage OAI.HardSphere.killedAverage
  congr 1
  funext w
  rw [OAI.HardSphere.killedObservable_of_neg p.N p.M (by norm_num : (-1 : ℝ) < 0)]
  rw [projected_liftedFreePath]
  rfl

theorem endpointAverage_memLp {p : Problem} {f : State p → ℂ} (hf : Test p f) (t : ℝ) :
    MemLp (endpointAverage p t f) 2 (Operators.torusLaw p.N p.M) := by
  rw [endpointAverage_eq_donor, SFLean.Full.W.OPW001.OAINamedLawStatement_holds]
  exact OAI.HardSphere.killedAverage_memLp p.N p.M (-1) t
    (test_continuous hf).measurable (norm_nonneg (⟨f, test_continuous hf⟩ : C(State p, ℂ)))
    (⟨f, test_continuous hf⟩ : C(State p, ℂ)).norm_coe_le_norm

def donorTest {p : Problem} {f : State p → ℂ} (hf : Test p f) :
    OAI.HardSphere.SmoothTest p.N p.M (-1) where
  toFun := f
  smooth := hf.1
  compact := hf.2.1
  support_allowed := by
    rw [OAI.HardSphere.allowed_of_neg p.N p.M (by norm_num : (-1 : ℝ) < 0)]
    exact subset_univ _
  memLp := by
    rw [← SFLean.Full.W.OPW001.OAINamedLawStatement_holds]
    exact test_memLp hf
  partial_memLp := fun d => by
    rw [← SFLean.Full.W.OPW001.OAINamedLawStatement_holds]
    exact derivative_memLp hf d

theorem toL2_eq_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) : toL2 μ f = hf.toLp f := by
  simp only [toL2, dite_eq_left hf]

theorem toL2_coe {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp ℂ 2 μ) :
    toL2 μ f = f := by
  rw [toL2_eq_toLp (Lp.memLp f), Lp.toLp_coeFn]

def measureTransport {α : Type*} [MeasurableSpace α] {μ ν : Measure α} (h : μ = ν) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν := by
  subst ν
  exact LinearIsometryEquiv.refl ℂ _

theorem measureTransport_toL2 {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (h : μ = ν) (f : α → ℂ) : measureTransport h (toL2 μ f) = toL2 ν f := by
  subst ν
  rfl

theorem measureTransport_symm_toL2 {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (h : μ = ν) (f : α → ℂ) : (measureTransport h).symm (toL2 ν f) = toL2 μ f := by
  subst ν
  rfl

theorem toL2_neg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) : toL2 μ (-f) = -toL2 μ f := by
  rw [toL2_eq_toLp hf.neg, toL2_eq_toLp hf, MemLp.toLp_neg]

theorem toL2_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    toL2 μ (f + g) = toL2 μ f + toL2 μ g := by
  rw [toL2_eq_toLp (hf.add hg), toL2_eq_toLp hf, toL2_eq_toLp hg, MemLp.toLp_add]

theorem toL2_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    toL2 μ (∑ i ∈ s, f i) = ∑ i ∈ s, toL2 μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toL2_eq_toLp (MemLp.zero : MemLp (0 : α → ℂ) 2 μ)]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      toL2_add (hf i (Finset.mem_insert_self _ _))
        (memLp_finsetSum' s fun j hj => hf j (Finset.mem_insert_of_mem hj)), ih]
    intro j hj
    exact hf j (Finset.mem_insert_of_mem hj)

theorem endpointAverage_toL2_donor {p : Problem} {f : State p → ℂ} (hf : Test p f) (t : ℝ) :
    toL2 (Operators.torusLaw p.N p.M) (endpointAverage p t f) =
      toL2 (Operators.torusLaw p.N p.M)
        (OAI.HardSphere.freeTransition p.N p.M t ((donorTest hf).jet.1)) := by
  rw [toL2_eq_toLp (endpointAverage_memLp hf t)]
  apply Lp.ext
  have h := OAI.HardSphere.killedTransition_continuous_ae_core p.N p.M (-1) t
    (⟨f, test_continuous hf⟩ : C(State p, ℂ))
  rw [OAI.HardSphere.killedTransition_of_neg p.N p.M (by norm_num : (-1 : ℝ) < 0)] at h
  have he : ContinuousMap.toLp 2 MeasureSpace.volume ℂ
      (⟨f, test_continuous hf⟩ : C(State p, ℂ)) = (donorTest hf).jet.1 := by
    apply Lp.ext
    exact (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) MeasureSpace.volume
      (⟨f, test_continuous hf⟩ : C(State p, ℂ))).trans (donorTest hf).memLp.coeFn_toLp.symm
  rw [he] at h
  have hmem : MemLp (OAI.HardSphere.freeTransition p.N p.M t ((donorTest hf).jet.1))
      2 (Operators.torusLaw p.N p.M) := by
    rw [SFLean.Full.W.OPW001.OAINamedLawStatement_holds]
    exact Lp.memLp _
  rw [toL2_eq_toLp hmem]
  refine ((endpointAverage_memLp hf t).coeFn_toLp).trans ?_
  refine EventuallyEq.trans ?_ hmem.coeFn_toLp.symm
  rw [SFLean.Full.W.OPW001.OAINamedLawStatement_holds]
  exact (h.trans (Eventually.of_forall fun X =>
    congrFun (endpointAverage_eq_donor p t f).symm X)).symm

theorem laplacian_memLp {p : Problem} {f : State p → ℂ} (hf : Test p f) :
    MemLp (laplacian p f) 2 (Operators.torusLaw p.N p.M) := by
  exact (memLp_finsetSum Finset.univ (fun d _ => second_derivative_memLp hf d d)).neg

theorem laplacian_toL2_donor {p : Problem} {f : State p → ℂ} (hf : Test p f) :
    toL2 (Operators.torusLaw p.N p.M) (laplacian p f) =
      toL2 (Operators.torusLaw p.N p.M)
        (OAI.HardSphere.smoothLaplacian (donorTest hf).asSmooth) := by
  rw [SFLean.Full.W.OPW001.OAINamedLawStatement_holds, toL2_coe]
  rw [show laplacian p f = -∑ d, Operators.torusDerivative p.N p.M
    (Operators.torusDerivative p.N p.M f d) d by funext X; simp [laplacian]]
  have hm (d : Paths.Direction p.N) : MemLp (Operators.torusDerivative p.N p.M
      (Operators.torusDerivative p.N p.M f d) d) 2
      (MeasureSpace.volume : Measure (State p)) := by
    rw [← SFLean.Full.W.OPW001.OAINamedLawStatement_holds]
    exact second_derivative_memLp hf d d
  rw [toL2_neg (memLp_finsetSum' Finset.univ (fun d _ => hm d)), toL2_sum]
  · unfold OAI.HardSphere.smoothLaplacian
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    rw [toL2_eq_toLp (hm d)]
    apply Lp.ext
    exact (hm d).coeFn_toLp.trans
      (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) MeasureSpace.volume
        (OAI.HardSphere.smoothPartial (OAI.HardSphere.partialAlgebra (donorTest hf).asSmooth d)
          d)).symm
  · exact fun d _ => hm d

theorem endpoint_generator {p : Problem} {f : State p → ℂ} (hf : Test p f) :
    Tendsto (fun t : ℝ => t⁻¹ • (Operators.scalar (testJet p f) -
      toL2 (Operators.torusLaw p.N p.M) (endpointAverage p t f)))
      (𝓝[>] 0) (𝓝 (toL2 (Operators.torusLaw p.N p.M) (laplacian p f))) := by
  let hμ := SFLean.Full.W.OPW001.OAINamedLawStatement_holds p.N p.M
  have hA (t : ℝ) := congrArg (measureTransport hμ) (endpointAverage_toL2_donor hf t)
  simp only [measureTransport_toL2, toL2_coe] at hA
  have hL := congrArg (measureTransport hμ) (laplacian_toL2_donor hf)
  simp only [measureTransport_toL2, toL2_coe] at hL
  have hjet : toL2 (MeasureSpace.volume : Measure (State p)) f = (donorTest hf).jet.1 :=
    toL2_eq_toLp (donorTest hf).memLp
  let d : ℝ → ℝ := fun t => if 0 < t then t else 1
  have hd : ∀ t, 0 < d t := fun t => by dsimp [d]; split_ifs <;> positivity
  have he : d =ᶠ[𝓝[>] (0 : ℝ)] id := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ite_eq_left ht
  have ht : Tendsto d (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).congr' he.symm
  have h := (donorTest hf).free_generator hd ht
  have h' := h.congr' (he.mono fun t ht => by rw [ht])
  have hvol : Tendsto (fun t : ℝ => t⁻¹ •
      (toL2 (MeasureSpace.volume : Measure (State p)) f -
        toL2 (MeasureSpace.volume : Measure (State p)) (endpointAverage p t f)))
      (𝓝[>] 0) (𝓝 (toL2 (MeasureSpace.volume : Measure (State p)) (laplacian p f))) := by
    simp_rw [hA, hL, hjet, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    convert h' using 1
    funext t
    simp only [id_eq]
    congr 1
    exact map_inv₀ (algebraMap ℝ ℂ) t
  have hnamed := ((measureTransport hμ).symm.continuous.tendsto _).comp hvol
  change Tendsto (fun t : ℝ => t⁻¹ • (toL2 (Operators.torusLaw p.N p.M) f -
    toL2 (Operators.torusLaw p.N p.M) (endpointAverage p t f))) _ _
  simpa only [Function.comp_def, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, map_sub,
    measureTransport_symm_toL2] using hnamed

theorem endpoint_tendsto {p : Problem} {f : State p → ℂ} (hf : Test p f) :
    Tendsto (fun t : ℝ => toL2 (Operators.torusLaw p.N p.M) (endpointAverage p t f))
      (𝓝[>] 0) (𝓝 (toL2 (Operators.torusLaw p.N p.M) f)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := ht.smul (endpoint_generator hf)
  simp only [zero_smul] at h
  have he : (fun t : ℝ => t • (t⁻¹ • (Operators.scalar (testJet p f) -
      toL2 (Operators.torusLaw p.N p.M) (endpointAverage p t f)))) =ᶠ[𝓝[>] 0]
      (fun t : ℝ => toL2 (Operators.torusLaw p.N p.M) f -
        toL2 (Operators.torusLaw p.N p.M) (endpointAverage p t f)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ht), one_smul]
    rfl
  have hd := h.congr' he
  have hr := (tendsto_const_nhds (x := toL2 (Operators.torusLaw p.N p.M) f)).sub hd
  simpa only [sub_zero, sub_sub_cancel] using hr

end SFLean.Full.W.MGX048
