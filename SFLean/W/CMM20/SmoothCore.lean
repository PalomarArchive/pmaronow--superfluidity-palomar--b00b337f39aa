module

public import SFLean.W.CMM20.SmoothFactors

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology ContDiff

namespace SFLean.Full.W.CMM20

open SFLean.Full.Contrib SFLean.Full.Contrib.CMM SFLean.Full.Contrib.CMM20
open SFLean.Full.Thermal.Sandwich SFLean.Full.Fix2.SAND
open SFLean.Full.Defs.Paths (R3 Start)

def smoothJet (a : Application) (ha : a.Valid)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : ℝ) (n : ℕ)
    (z : SectorJet (d := 3) a.geometry σ) : SectorJet (d := 3) a.geometry σ :=
  WithLp.toLp 2 fun p => match p with
    | none => SDX005.l2Multiplier _ _ (smoothFactor_memLp a ha t σ n) (z none)
    | some p =>
      SDX005.l2Multiplier _ _ (smoothFactor_memLp a ha t σ n) (z (some p)) +
        (t : ℂ) • SDX005.l2Multiplier _ _
          ((smoothFactor_memLp a ha t σ n).mul (smoothDLog_memLp a ha σ n p)) (z none)

theorem native_canonical_ae (a : Application)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    ∀ᵐ X ∂a.geometry.law.restrict (colorAllowed a.geometry σ),
      (fun i => (pathCharts a).project (X i)) = X := by
  apply ae_restrict_of_ae
  change ∀ᵐ X ∂Thermal.Slab.positionLaw a.q.geometry a.q.N,
    (fun i => Thermal.Slab.canonical a.q.geometry (X i)) = X
  cases a.q.geometry with
  | torus L =>
    filter_upwards [AMM18.openCube_ae a.q.N L] with X hX
    exact AMM18.canonical_eq_of_mem_cube (AMM18.openCube_subset _ _ hX)
  | container U => exact .of_forall fun _ => rfl

theorem smooth_product_lift (a : Application) (t : ℝ) (n : ℕ) (f : Start a.q.N → ℂ) :
    (fun Y : Start a.q.N =>
      (smoothFactor a t n * f) (fun i => (pathCharts a).project (Y i))) =
      fun Y => smoothFactor a t n Y * f (fun i => (pathCharts a).project (Y i)) := by
  funext Y
  change smoothFactor a t n (fun i => (pathCharts a).project (Y i)) * _ = _
  rw [congrFun (smoothFactor_canonical a t n) Y]

theorem liftedDerivative_smooth_product (a : Application) (ha : a.Valid) (t : ℝ) (n : ℕ)
    (f : Start a.q.N → ℂ)
    (hfs : ContDiff ℝ ∞ (fun Y : Start a.q.N => f (fun i => (pathCharts a).project (Y i))))
    (p : Fin a.q.N × Fin 3) (X : Start a.q.N)
    (hX : (fun i => (pathCharts a).project (X i)) = X) :
    liftedDerivative (pathCharts a) (smoothFactor a t n * f) p X =
      smoothFactor a t n X * liftedDerivative (pathCharts a) f p X +
        (t : ℂ) * ((smoothFactor a t n X * smoothDLog a n p X) * f X) := by
  have hG := ((smoothTotal_smooth a ha n).differentiable (by simp) X).hasFDerivAt.const_mul t
  have he := Complex.ofRealCLM.hasFDerivAt.comp X hG.exp
  have hp := he.mul ((hfs.differentiable (by simp) X).hasFDerivAt)
  change HasFDerivAt (fun Y : Start a.q.N =>
    smoothFactor a t n Y * f (fun i => (pathCharts a).project (Y i))) _ X at hp
  change fderiv ℝ (fun Y : Start a.q.N =>
    (smoothFactor a t n * f) (fun i => (pathCharts a).project (Y i))) X _ = _
  rw [smooth_product_lift, hp.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
    smoothTotal_fderiv a ha n, hX, Function.comp_def]
  change _ = smoothFactor a t n X *
    (fderiv ℝ (fun Y : Start a.q.N => f (fun i => (pathCharts a).project (Y i))) X
      (Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2))) + _
  simp only [smoothFactor, smoothDLog, Complex.ofReal_mul]
  ring

theorem smoothJet_mem_core (a : Application) (ha : a.Valid)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : ℝ) (n : ℕ)
    (z : SectorJet (d := 3) a.geometry σ)
    (hz : z ∈ sectorSmoothCore a.geometry (pathCharts a) σ) :
    smoothJet a ha σ t n z ∈ sectorSmoothCore a.geometry (pathCharts a) σ := by
  obtain ⟨f, hfs, hfc, hsupp, hf, hg, rfl⟩ := hz
  change Start a.q.N → ℂ at f
  let F : Start a.q.N → ℂ := fun X => smoothFactor a t n X * f X
  have hFs : ContDiff ℝ ∞ (fun Y : Start a.q.N => F (fun i => (pathCharts a).project (Y i))) := by
    change ContDiff ℝ ∞ (fun Y : Start a.q.N =>
      (smoothFactor a t n * f) (fun i => (pathCharts a).project (Y i)))
    rw [smooth_product_lift]
    exact (smoothFactor_smooth a ha t n).mul hfs
  have hF : MemLp F 2 (a.geometry.law.restrict (colorAllowed a.geometry σ)) :=
    (smoothFactor_memLp a ha t σ n).mul hf
  have hder (p : Fin a.q.N × Fin 3) :
      liftedDerivative (pathCharts a) F p =ᵐ[
        a.geometry.law.restrict (colorAllowed a.geometry σ)]
      fun X => smoothFactor a t n X * liftedDerivative (pathCharts a) f p X +
        (t : ℂ) * ((smoothFactor a t n X * smoothDLog a n p X) * f X) := by
    filter_upwards [native_canonical_ae a σ] with X hX
    exact liftedDerivative_smooth_product a ha t n f hfs p X hX
  have hDF (p : Fin a.q.N × Fin 3) :
      MemLp (liftedDerivative (pathCharts a) F p) 2
        (a.geometry.law.restrict (colorAllowed a.geometry σ)) := by
    apply (memLp_congr_ae (hder p)).mpr
    exact ((smoothFactor_memLp a ha t σ n).mul (hg p)).add
      ((((smoothFactor_memLp a ha t σ n).mul (r := ∞) (smoothDLog_memLp a ha σ n p)).mul hf).const_smul (t : ℂ))
  refine ⟨F, hFs, hfc.mul_left, tsupport_mul_subset_right.trans hsupp, hF, hDF, ?_⟩
  apply PiLp.ext
  intro p
  cases p with
  | none =>
    apply Lp.ext
    filter_upwards [SDX005.l2Multiplier_formula _ _ (smoothFactor_memLp a ha t σ n) (hf.toLp f),
      hf.coeFn_toLp, hF.coeFn_toLp] with X h1 h2 h3
    change SDX005.l2Multiplier _ _ _ (hf.toLp f) X = _
    rw [h1, h2, h3]
  | some p =>
    let V := SDX005.l2Multiplier _ _ (smoothFactor_memLp a ha t σ n)
      ((hg p).toLp (liftedDerivative (pathCharts a) f p))
    let W := SDX005.l2Multiplier _ _
      ((smoothFactor_memLp a ha t σ n).mul (smoothDLog_memLp a ha σ n p)) (hf.toLp f)
    apply Lp.ext
    filter_upwards [Lp.coeFn_add V ((t : ℂ) • W), Lp.coeFn_smul (t : ℂ) W,
      SDX005.l2Multiplier_formula _ _ (smoothFactor_memLp a ha t σ n)
        ((hg p).toLp (liftedDerivative (pathCharts a) f p)),
      SDX005.l2Multiplier_formula _ _
        ((smoothFactor_memLp a ha t σ n).mul (smoothDLog_memLp a ha σ n p)) (hf.toLp f),
      (hg p).coeFn_toLp, hf.coeFn_toLp, (hDF p).coeFn_toLp, hder p]
      with X hadd hsmul h1 h2 h3 h4 h5 h6
    change (V + (t : ℂ) • W) X = _
    rw [hadd, Pi.add_apply, hsmul]
    change V X + (t : ℂ) * W X = _
    change V X = _ at h1
    change W X = _ at h2
    rw [h1, h2, h3, h4, h5, h6]
    rfl

end SFLean.Full.W.CMM20
