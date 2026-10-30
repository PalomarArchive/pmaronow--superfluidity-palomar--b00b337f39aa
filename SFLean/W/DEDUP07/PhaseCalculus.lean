module

public import SFLean.W.DEDUP07.Basic
public import SFLean.W.THW007.Multiplier
public import SFLean.W.ARM22.Fourier
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.DEDUP07
open SFLean.Full.Thermal.Energy

def planePhase {n : ℕ} (k : Point) (Y : Config (n+1)) : ℂ :=
  SFLean.Full.W.ARM22.phase k (Y 0)

def phaseSlope {n : ℕ} (k : Point) (p : Direction (n+1)) : ℂ :=
  if p.1 = 0 then Complex.I * (k p.2 : ℂ) else 0

def phaseLinear (n : ℕ) (k : Point) : Config (n+1) →L[ℝ] ℝ :=
  ∑ c : Fin 3, k c • (ContinuousLinearMap.proj c : Point →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj (0 : Fin (n+1)))

theorem phaseLinear_apply (n : ℕ) (k : Point) (Y : Config (n+1)) :
    phaseLinear n k Y = ∑ c, k c * Y 0 c := by
  simp [phaseLinear]

theorem planePhase_smooth {n : ℕ} (k : Point) : ContDiff ℝ ∞ (planePhase (n := n) k) := by
  have h : ContDiff ℝ ∞ (fun Y : Config (n+1) => (phaseLinear n k Y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (phaseLinear n k).contDiff
  have hh : ContDiff ℝ ∞ (fun Y : Config (n+1) =>
      Complex.I * (phaseLinear n k Y : ℂ)) := contDiff_const.mul h
  convert hh.cexp using 1
  ext Y
  simp only [planePhase, SFLean.Full.W.ARM22.phase, phaseLinear_apply]

theorem norm_planePhase {n : ℕ} (k : Point) (Y : Config (n+1)) :
    ‖planePhase k Y‖ = 1 := SFLean.Full.W.ARM22.norm_phase k (Y 0)

theorem derivative_planePhase {n : ℕ} (k : Point) (p : Direction (n+1))
    (Y : Config (n+1)) :
    derivative (n+1) (planePhase k) p Y = planePhase k Y * phaseSlope k p := by
  classical
  have hd := ((Complex.ofRealCLM.hasFDerivAt.comp Y
    (phaseLinear n k).hasFDerivAt).const_mul Complex.I).cexp
  simp only [Function.comp_apply] at hd
  have he : (fun Z => Complex.exp (Complex.I * Complex.ofRealCLM (phaseLinear n k Z))) =
      planePhase k := by
    funext Z
    simp [planePhase, SFLean.Full.W.ARM22.phase, phaseLinear_apply]
  rw [he] at hd
  unfold derivative
  rw [hd.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]
  congr 1
  by_cases h : p.1 = 0
  · simp [phaseLinear, phaseSlope, h, Pi.single_apply]
  · simp [phaseLinear, phaseSlope, h, Ne.symm h]

theorem derivative_phase_mul {n : ℕ} (k : Point) {f : Config (n+1) → ℂ}
    (hf : ContDiff ℝ ∞ f) (p : Direction (n+1)) :
    derivative (n+1) (planePhase k * f) p =
      fun Y => planePhase k Y * (derivative (n+1) f p Y + phaseSlope k p * f Y) := by
  funext Y
  rw [derivative, fderiv_mul ((planePhase_smooth k).differentiable (by simp) Y)
    (hf.differentiable (by simp) Y)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change planePhase k Y * derivative (n+1) f p Y +
    f Y * derivative (n+1) (planePhase k) p Y = _
  rw [derivative_planePhase]
  ring

theorem planePhase_periodic {n : ℕ} {g : Geometry} {k : Point}
    (hlat : SFLean.Full.Fix2.THM1.LowModeLatticeStatementV2 g {k}) :
    periodic g (n+1) (planePhase k) := by
  obtain ⟨l, hl, hg, hm⟩ := hlat
  obtain ⟨_, m, hm⟩ := hm k (by simp)
  cases g with
  | container U => trivial
  | torus L =>
    have hk : k = fun c => 2*Real.pi*(m c : ℝ)/L.val := by
      funext c
      simpa only [hg] using hm c
    intro z Y
    simp only [planePhase, hk, SFLean.Full.W.ARM22.phase_eq_fourier]
    congr 1
    funext c
    congr 1
    simp [mul_comm L.val]

theorem planePhase_memLp {n : ℕ} (g : Geometry) (k : Point) :
    MemLp (planePhase (n := n) k) ∞ (configLaw g (n+1)) :=
  memLp_top_of_bound (planePhase_smooth k).continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun Y => (norm_planePhase k Y).le)

def phaseMap {n : ℕ} (g : Geometry) (k : Point) :
    Scalar g (n+1) →L[ℂ] Scalar g (n+1) :=
  SFLean.Full.W.THW007.multiplier (planePhase k) (planePhase_memLp g k)

theorem phaseMap_ae {n : ℕ} (g : Geometry) (k : Point) (u : Scalar g (n+1)) :
    phaseMap g k u =ᵐ[configLaw g (n+1)] fun Y => planePhase k Y * u Y :=
  SFLean.Full.W.THW007.multiplier_ae _ _ u

theorem phaseMap_norm {n : ℕ} (g : Geometry) (k : Point) (u : Scalar g (n+1)) :
    ‖phaseMap g k u‖ = ‖u‖ := by
  simp only [Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [phaseMap_ae g k u] with Y hY
  simp [hY, norm_planePhase]

def phaseJet {n : ℕ} (g : Geometry) (k : Point) : Jet g (n+1) →L[ℂ] Jet g (n+1) :=
  ((phaseMap g k).comp (.fst ℂ _ _)).prod (.pi fun p =>
    (phaseMap g k).comp ((ContinuousLinearMap.proj p).comp (.snd ℂ _ _)) +
      phaseSlope k p • (phaseMap g k).comp (.fst ℂ _ _))

theorem phaseJet_scalar {n : ℕ} (g : Geometry) (k : Point) (u : Jet g (n+1)) :
    (phaseJet g k u).1 = phaseMap g k u.1 := rfl

theorem phaseJet_gradient {n : ℕ} (g : Geometry) (k : Point) (u : Jet g (n+1))
    (p : Direction (n+1)) :
    (phaseJet g k u).2 p = phaseMap g k (u.2 p + phaseSlope k p • u.1) := by
  simp [phaseJet, map_add, map_smul]

end SFLean.Full.W.DEDUP07
