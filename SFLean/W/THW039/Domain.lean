module

public import SFLean.W.THW039.Regularization

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW039

open SFLean.Full.Thermal.Energy

theorem coe_regularScalar {g : Geometry} {j : ℕ} (u : Scalar g j)
    {ε : ℝ} (hε : 0 < ε) :
    regularScalar u hε =ᵐ[configLaw g j] fun X => rmsScale j •
      OAI.HilbertRegularization.regularize ε (valueBundleCLM g j u X) := by
  filter_upwards [Lp.coeFn_smul (rmsScale j)
    ((OAI.HilbertRegularization.lipschitz hε).compLp
      (OAI.HilbertRegularization.zero hε.le) (valueBundleCLM g j u)),
    (OAI.HilbertRegularization.lipschitz hε).coeFn_compLp
      (OAI.HilbertRegularization.zero hε.le) (valueBundleCLM g j u)] with X h1 h2
  exact h1.trans (congrArg (fun z : ℂ => rmsScale j • z) h2)

theorem coe_regularPartial {g : Geometry} {j : ℕ} (u : Jet g j)
    {ε : ℝ} (hε : 0 < ε) (p : Direction j) :
    regularPartial u hε p =ᵐ[configLaw g j] fun X => rmsScale j •
      OAI.HilbertRegularization.differential ε (valueBundleCLM g j u.1 X)
        (gradientBundleCLM g j p u X) := by
  let A := fun X => OAI.HilbertRegularization.differential ε (valueBundleCLM g j u.1 X)
  have hA : AEStronglyMeasurable A (configLaw g j) :=
    (differential_continuous hε).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hb : ∀ᵐ X ∂configLaw g j, ‖A X‖ ≤ 1 :=
    Eventually.of_forall fun X => OAI.HilbertRegularization.differential_le _ _
  let v := OAI.L2Contraction.fieldApply A hA hb (gradientBundleCLM g j p u)
  filter_upwards [Lp.coeFn_smul (rmsScale j) v,
    OAI.L2Contraction.coe_fieldApply A hA hb (gradientBundleCLM g j p u)] with X h1 h2
  exact h1.trans (congrArg (fun z : ℂ => rmsScale j • z) h2)

theorem valueBundle_toLp {g : Geometry} {j : ℕ} {f : Config j → ℂ}
    (hf : MemLp f 2 (configLaw g j)) :
    valueBundleCLM g j (hf.toLp f) =ᵐ[configLaw g j] permutationVector f := by
  have hp : ∀ᵐ X ∂configLaw g j, ∀ π : Equiv.Perm (Fin j),
      hf.toLp f (permuteConfig π X) = f (permuteConfig π X) :=
    ae_all_iff.mpr (fun π =>
      (measurePreserving_permuteConfig g π).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  filter_upwards [coe_valueBundleCLM (hf.toLp f), hp] with X hX hY
  rw [hX]
  ext π
  exact hY π

theorem gradientBundle_toLp {g : Geometry} {j : ℕ} {f : Config j → ℂ}
    (hf : MemLp f 2 (configLaw g j))
    (hd : ∀ p, MemLp (derivative j f p) 2 (configLaw g j)) (p : Direction j) :
    gradientBundleCLM g j p (hf.toLp f, fun q => (hd q).toLp (derivative j f q))
      =ᵐ[configLaw g j] gradientVector f p := by
  have hp : ∀ᵐ X ∂configLaw g j, ∀ π : Equiv.Perm (Fin j),
      (hd (π.symm p.1, p.2)).toLp (derivative j f (π.symm p.1, p.2)) (permuteConfig π X) =
        derivative j f (π.symm p.1, p.2) (permuteConfig π X) :=
    ae_all_iff.mpr (fun π => (measurePreserving_permuteConfig g π).quasiMeasurePreserving.ae_eq_comp
      (hd (π.symm p.1, p.2)).coeFn_toLp)
  filter_upwards [coe_gradientBundleCLM
    (hf.toLp f, fun q => (hd q).toLp (derivative j f q)) p, hp] with X hX hY
  rw [hX]
  ext π
  exact hY π

theorem regularizedRms_derivative_eq {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) {ε : ℝ} (hε : 0 < ε)
    (X : Config j) (p : Direction j) :
    derivative j (regularizedRms f ε) p X = rmsScale j •
      OAI.HilbertRegularization.differential ε (permutationVector f X) (gradientVector f p X) := by
  have hF := (permutationVector_smooth hf).differentiable (by simp) X
  have hd := ((OAI.HilbertRegularization.hasFDerivAt hε (permutationVector f X)).comp X
    hF.hasFDerivAt).const_smul (rmsScale j)
  have he : fderiv ℝ (permutationVector f) X (Pi.single p.1 (Pi.single p.2 1)) =
      gradientVector f p X := by
    ext π
    exact permutationVector_derivative hf X p π
  have hh := congrArg (fun d => d (Pi.single p.1 (Pi.single p.2 1))) hd.fderiv
  have hfun : regularizedRms f ε =
      rmsScale j • (OAI.HilbertRegularization.regularize ε ∘ permutationVector f) := rfl
  rw [derivative, hfun]
  simpa only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, he] using hh

theorem regularJet_toLp {g : Geometry} {j : ℕ} {f : Config j → ℂ}
    (hs : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) (hf : MemLp f 2 (configLaw g j))
    (hd : ∀ p, MemLp (derivative j f p) 2 (configLaw g j)) {ε : ℝ} (hε : 0 < ε) :
    regularJet (hf.toLp f, fun p => (hd p).toLp (derivative j f p)) hε =
      ((regularizedRms_memLp g hf hε).toLp (regularizedRms f ε), fun p =>
        (regularizedRms_derivative_memLp g hs hd hε p).toLp
          (derivative j (regularizedRms f ε) p)) := by
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [coe_regularScalar (hf.toLp f) hε, valueBundle_toLp hf,
      (regularizedRms_memLp g hf hε).coeFn_toLp] with X h1 h2 h3
    change regularScalar (hf.toLp f) hε X = _
    rw [h1, h2, h3]
    rfl
  · funext p
    apply Lp.ext
    filter_upwards [coe_regularPartial (hf.toLp f, fun p => (hd p).toLp (derivative j f p)) hε p,
      valueBundle_toLp hf, gradientBundle_toLp hf hd p,
      (regularizedRms_derivative_memLp g hs hd hε p).coeFn_toLp] with X h1 h2 h3 h4
    change regularPartial (hf.toLp f, fun p => (hd p).toLp (derivative j f p)) hε p X = _
    rw [h1, h2, h3, h4, regularizedRms_derivative_eq hs hε]

theorem regularJet_mem_smoothCore {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {u : Jet g j} (hu : u ∈ smoothCore g r j O false) {ε : ℝ} (hε : 0 < ε) :
    regularJet u hε ∈ smoothCore g r j O true := by
  obtain ⟨f, hs, hp, hc, hsup, _, hf, hd, rfl⟩ := hu
  refine ⟨regularizedRms f ε, regularizedRms_smooth hs hε,
    regularizedRms_periodic hp ε, ?_, regularizedRms_support hsup hε,
    fun _ => regularizedRms_symmetric f ε, regularizedRms_memLp g hf hε,
    regularizedRms_derivative_memLp g hs hd hε, regularJet_toLp hs hf hd hε⟩
  cases g with
  | torus L => trivial
  | container U => exact regularizedRms_compact hc hε

theorem regularJet_mem_formDomain {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {u : Jet g j} (hu : u ∈ formDomain g r j O false) {ε : ℝ} (hε : 0 < ε) :
    regularJet u hε ∈ formDomain g r j O true := by
  obtain ⟨v, hv, hl⟩ := mem_closure_iff_seq_limit.mp hu
  have hs : Tendsto (fun n => valueBundleCLM g j (v n).1) atTop
      (𝓝 (valueBundleCLM g j u.1)) :=
    (valueBundleCLM g j).continuous.tendsto u.1 |>.comp ((continuous_fst.tendsto u).comp hl)
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hs).exists_seq_tendsto_ae
  have hl' := hl.comp hns.tendsto_atTop
  have hlim : Tendsto (fun n => regularJet (v (ns n)) hε) atTop (𝓝 (regularJet u hε)) := by
    apply Tendsto.prodMk_nhds
    · exact (((OAI.HilbertRegularization.lipschitz hε).continuous_compLp
        (OAI.HilbertRegularization.zero hε.le)).tendsto (valueBundleCLM g j u.1)
          |>.comp (hs.comp hns.tendsto_atTop)).const_smul (rmsScale j)
    · apply tendsto_pi_nhds.mpr
      intro p
      have hg : Tendsto (fun n => gradientBundleCLM g j p (v (ns n))) atTop
          (𝓝 (gradientBundleCLM g j p u)) :=
        (gradientBundleCLM g j p).continuous.tendsto u |>.comp hl'
      exact (fieldApply_tendsto (OAI.HilbertRegularization.differential ε)
        (differential_continuous hε) (OAI.HilbertRegularization.differential_le ε)
        _ _ hae _ _ hg).const_smul (rmsScale j)
  exact isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n =>
    subset_closure (regularJet_mem_smoothCore (hv (ns n)) hε))

theorem rmsJet_mem_formDomain {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {u : Jet g j} (hu : u ∈ formDomain g r j O false) :
    rmsJet u ∈ formDomain g r j O true :=
  isClosed_closure.mem_of_tendsto (regularJet_tendsto u) (Eventually.of_forall fun n =>
    regularJet_mem_formDomain hu (smoothingScale_pos n))

theorem RmsSymmetrizationStatement_holds :
    SFLean.Full.Thermal.Energy.RmsSymmetrizationStatement := by
  intro g _ r j u hu
  refine ⟨rmsJet u, rmsJet_mem_formDomain hu, norm_rmsScalar u.1, kinetic_rmsJet_le u, ?_⟩
  exact rmsScalar_sq u.1

end SFLean.Full.W.THW039
