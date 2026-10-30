module

public import SFLean.W.THW039.L2
public import OAI.Analysis.HardSphere.Cutoffs.Regularize

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID415S
open SFLean.Full.Thermal.Energy
open OAI.HardSphere (SmoothContraction)

/-- Apply an origin-preserving smooth contraction to a native scalar jet. -/
def contractScalar (F : SmoothContraction) {g : Geometry} {j : ℕ}
    (u : Scalar g j) : Scalar g j := F.lipschitz.compLp F.zero u

def contractPartial (F : SmoothContraction) {g : Geometry} {j : ℕ}
    (u v : Scalar g j) : Scalar g j :=
  OAI.L2Contraction.fieldApply (fun X => fderiv ℝ F.toFun (u X))
    (OAI.L2Contraction.coeff_meas _ F.derivative_continuous u)
    (Eventually.of_forall fun X => F.derivative_le (u X)) v

def contractJet (F : SmoothContraction) {g : Geometry} {j : ℕ}
    (u : Jet g j) : Jet g j :=
  (contractScalar F u.1, fun p => contractPartial F u.1 (u.2 p))

lemma contractScalar_coe (F : SmoothContraction) {g : Geometry} {j : ℕ}
    (u : Scalar g j) :
    contractScalar F u =ᵐ[configLaw g j] fun X => F.toFun (u X) :=
  F.lipschitz.coeFn_compLp F.zero u

lemma contractPartial_coe (F : SmoothContraction) {g : Geometry} {j : ℕ}
    (u v : Scalar g j) :
    contractPartial F u v =ᵐ[configLaw g j] fun X => fderiv ℝ F.toFun (u X) (v X) :=
  OAI.L2Contraction.coe_fieldApply _ _ _ v

lemma derivative_contract (F : SmoothContraction) {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) (p : Direction j) :
    derivative j (F.toFun ∘ f) p = fun X =>
      fderiv ℝ F.toFun (f X) (derivative j f p X) := by
  funext X
  rw [derivative, fderiv_comp X (F.smooth.differentiable (by simp) (f X))
    (hf.differentiable (by simp) X)]
  rfl

lemma derivative_contract_memLp (F : SmoothContraction) {g : Geometry} {j : ℕ}
    {f : Config j → ℂ} (hs : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hf : MemLp f 2 (configLaw g j))
    (hd : ∀ p, MemLp (derivative j f p) 2 (configLaw g j)) (p : Direction j) :
    MemLp (derivative j (F.toFun ∘ f) p) 2 (configLaw g j) := by
  rw [derivative_contract F hs]
  have hm := F.derivative_continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  apply (hd p).of_le ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    (hm.prodMk (hd p).aestronglyMeasurable))
  exact Eventually.of_forall fun X =>
    (fderiv ℝ F.toFun (f X)).le_opNorm _ |>.trans
      (by nlinarith [F.derivative_le (f X), norm_nonneg (derivative j f p X)])

lemma contractJet_toLp (F : SmoothContraction) {g : Geometry} {j : ℕ}
    {f : Config j → ℂ} (hs : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hf : MemLp f 2 (configLaw g j))
    (hd : ∀ p, MemLp (derivative j f p) 2 (configLaw g j)) :
    contractJet F (hf.toLp f, fun p => (hd p).toLp (derivative j f p)) =
      ((F.lipschitz.comp_memLp F.zero hf).toLp (F.toFun ∘ f), fun p =>
        (derivative_contract_memLp F hs hf hd p).toLp (derivative j (F.toFun ∘ f) p)) := by
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [contractScalar_coe F (hf.toLp f), hf.coeFn_toLp,
      (F.lipschitz.comp_memLp F.zero hf).coeFn_toLp] with X h1 h2 h3
    change contractScalar F (hf.toLp f) X = _
    rw [h1, h2, h3]
    rfl
  · funext p
    apply Lp.ext
    filter_upwards [contractPartial_coe F (hf.toLp f) ((hd p).toLp _), hf.coeFn_toLp,
      (hd p).coeFn_toLp, (derivative_contract_memLp F hs hf hd p).coeFn_toLp]
      with X h1 h2 h3 h4
    change contractPartial F (hf.toLp f) ((hd p).toLp _) X = _
    rw [h1, h2, h3, h4, derivative_contract F hs]

lemma contractJet_mem_core (F : SmoothContraction) {g : Geometry} {r : ℝ}
    {j : ℕ} {O : Set Point} {b : Bool} {u : Jet g j}
    (hu : u ∈ smoothCore g r j O b) : contractJet F u ∈ smoothCore g r j O b := by
  obtain ⟨f, hs, hp, hc, hsup, hsym, hf, hd, rfl⟩ := hu
  refine ⟨F.toFun ∘ f, F.smooth.comp hs, ?_, ?_,
    (tsupport_comp_subset F.zero f).trans hsup, ?_,
    F.lipschitz.comp_memLp F.zero hf, derivative_contract_memLp F hs hf hd,
    contractJet_toLp F hs hf hd⟩
  · cases g with
    | container U => trivial
    | torus L => exact fun z X => congrArg F.toFun (hp z X)
  · cases g with
    | container U => exact hc.comp_left F.zero
    | torus L => trivial
  · intro hb π X
    exact congrArg F.toFun (hsym hb π X)

lemma contractJet_mem_domain (F : SmoothContraction) {g : Geometry} {r : ℝ}
    {j : ℕ} {O : Set Point} {b : Bool} {u : Jet g j}
    (hu : u ∈ formDomain g r j O b) : contractJet F u ∈ formDomain g r j O b := by
  obtain ⟨v, hv, hl⟩ := mem_closure_iff_seq_limit.mp hu
  have hs := (continuous_fst.tendsto u).comp hl
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hs).exists_seq_tendsto_ae
  have hl' := hl.comp hns.tendsto_atTop
  have hlim : Tendsto (fun n => contractJet F (v (ns n))) atTop (𝓝 (contractJet F u)) := by
    apply Tendsto.prodMk_nhds
    · exact (F.lipschitz.continuous_compLp F.zero).continuousAt.tendsto.comp
        (hs.comp hns.tendsto_atTop)
    · apply tendsto_pi_nhds.mpr
      intro p
      apply THW039.fieldApply_tendsto _ F.derivative_continuous F.derivative_le
        _ u.1 hae _ (u.2 p)
      exact ((continuous_apply p).tendsto u.2).comp
        ((continuous_snd.tendsto u).comp hl')
  exact isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n =>
    subset_closure (contractJet_mem_core F (hv (ns n))))

lemma kinetic_contractJet_le (F : SmoothContraction) {g : Geometry} {j : ℕ}
    (u : Jet g j) : kinetic (contractJet F u) ≤ kinetic u := by
  apply Finset.sum_le_sum
  intro p _
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact OAI.L2Contraction.norm_fieldApply_le _
    (OAI.L2Contraction.coeff_meas _ F.derivative_continuous u.1)
    (Eventually.of_forall fun X => F.derivative_le (u.1 X)) (u.2 p)

end SFLean.Full.W.RESID415S
