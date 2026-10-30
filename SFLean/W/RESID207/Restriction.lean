module

public import SFLean.W.ACAL28.Locality

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace SFLean.Full.W.RESID207
open Thermal.Energy

def smoothMultiplier {g : Geometry} {n : ℕ} {M : Config n → ℂ}
    (hM : MemLp M ∞ (configLaw g n))
    (hD : ∀ p, MemLp (derivative n M p) ∞ (configLaw g n)) :
    Jet g n →L[ℂ] Jet g n :=
  ((OAI.L2Multiplier.clm M hM).comp (.fst ℂ _ _)).prod
    (.pi fun p =>
      (OAI.L2Multiplier.clm M hM).comp ((ContinuousLinearMap.proj p).comp (.snd ℂ _ _)) +
      (OAI.L2Multiplier.clm (derivative n M p) (hD p)).comp (.fst ℂ _ _))

theorem derivative_mul {n : ℕ} {M f : Config n → ℂ}
    (hM : Differentiable ℝ M) (hf : Differentiable ℝ f) (p : Direction n) :
    derivative n (M*f) p = fun X => M X * derivative n f p X + derivative n M p X * f X := by
  funext X
  simp only [derivative, fderiv_mul (hM X) (hf X), _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]
  ring

theorem smoothMultiplier_core {g : Geometry} {r : ℝ} {n : ℕ} {O : Set Point}
    {M : Config n → ℂ} (hMs : ContDiff ℝ ∞ M) (hMp : periodic g n M)
    (hM : MemLp M ∞ (configLaw g n))
    (hD : ∀ p, MemLp (derivative n M p) ∞ (configLaw g n))
    (hO : ∀ X ∈ tsupport M, ∀ i, X i ∈ O) {u : Jet g n}
    (hu : u ∈ smoothCore g r n univ false) :
    smoothMultiplier hM hD u ∈ smoothCore g r n O false := by
  obtain ⟨f, hfs, hfp, hfc, hft, _, hf, hfd, rfl⟩ := hu
  have hprod (p : Direction n) := derivative_mul
    (hMs.differentiable (by simp)) (hfs.differentiable (by simp)) p
  have hMF : MemLp (M*f) 2 (configLaw g n) := hM.mul hf
  have hDF (p : Direction n) : MemLp (derivative n (M*f) p) 2 (configLaw g n) := by
    rw [hprod]
    exact (hM.mul (hfd p)).add ((hD p).mul hf)
  refine ⟨M*f, hMs.mul hfs, ?_, ?_, ?_, by simp, hMF, hDF, ?_⟩
  · cases g with
    | container U => trivial
    | torus L => exact fun z X => congrArg₂ (· * ·) (hMp z X) (hfp z X)
  · cases g with
    | torus L => trivial
    | container U => exact hfc.mul_left
  · intro X hX
    have hXf := hft (tsupport_mul_subset_right hX)
    exact ⟨fun i => ⟨(hXf.1 i).1, hO X (tsupport_mul_subset_left hX) i⟩, hXf.2⟩
  · apply Prod.ext
    · apply Lp.ext
      filter_upwards [OAI.L2Multiplier.coe_clm M hM (hf.toLp f), hf.coeFn_toLp,
        hMF.coeFn_toLp] with X ha hb hc
      exact ha.trans ((congrArg (M X * ·) hb).trans hc.symm)
    · funext p
      apply Lp.ext
      filter_upwards [Lp.coeFn_add
        (OAI.L2Multiplier.clm M hM ((hfd p).toLp _))
        (OAI.L2Multiplier.clm (derivative n M p) (hD p) (hf.toLp f)),
        OAI.L2Multiplier.coe_clm M hM ((hfd p).toLp _),
        OAI.L2Multiplier.coe_clm (derivative n M p) (hD p) (hf.toLp f),
        hf.coeFn_toLp, (hfd p).coeFn_toLp, (hDF p).coeFn_toLp] with X ha hb hc hd he hi
      change (OAI.L2Multiplier.clm M hM ((hfd p).toLp _) +
        OAI.L2Multiplier.clm (derivative n M p) (hD p) (hf.toLp f)) X = _
      simp only [Pi.add_apply] at ha
      rw [ha, hb, hc, hd, he, hi, hprod]

theorem smoothMultiplier_domain {g : Geometry} {r : ℝ} {n : ℕ} {O : Set Point}
    {M : Config n → ℂ} (hMs : ContDiff ℝ ∞ M) (hMp : periodic g n M)
    (hM : MemLp M ∞ (configLaw g n))
    (hD : ∀ p, MemLp (derivative n M p) ∞ (configLaw g n))
    (hO : ∀ X ∈ tsupport M, ∀ i, X i ∈ O) {u : Jet g n}
    (hu : u ∈ formDomain g r n univ false) :
    smoothMultiplier hM hD u ∈ formDomain g r n O false :=
  map_mem_closure (smoothMultiplier hM hD).continuous hu
    (fun _ hv => smoothMultiplier_core hMs hMp hM hD hO hv)

theorem restrict_domain {g : Geometry} {r : ℝ} {n : ℕ} {O : Set Point}
    {S : Set (Config n)} (hS : IsClosed S) {M : Config n → ℂ}
    (hMs : ContDiff ℝ ∞ M) (hMp : periodic g n M)
    (hM : MemLp M ∞ (configLaw g n))
    (hD : ∀ p, MemLp (derivative n M p) ∞ (configLaw g n))
    (hO : ∀ X ∈ tsupport M, ∀ i, X i ∈ O)
    (hOne : ∀ X ∈ S, M X = 1)
    (hZero : ∀ p X, X ∈ S → derivative n M p X = 0)
    {u : Jet g n} (hu : u ∈ formDomain g r n univ false)
    (hs : ACAL28.scalarSupported S u.1) : u ∈ formDomain g r n O false := by
  have hfix : smoothMultiplier hM hD u = u := by
    apply Prod.ext
    · apply Lp.ext
      filter_upwards [OAI.L2Multiplier.coe_clm M hM u.1, hs] with X hm hx
      change (OAI.L2Multiplier.clm M hM u.1) X = u.1 X
      rw [hm]
      by_cases h : u.1 X = 0
      · simp [h]
      · rw [hOne X (hx h), one_mul]
    · funext p
      apply Lp.ext
      have hd := ACAL28.form_derivative_supported hu hS hs p
      filter_upwards [Lp.coeFn_add (OAI.L2Multiplier.clm M hM (u.2 p))
        (OAI.L2Multiplier.clm (derivative n M p) (hD p) u.1),
        OAI.L2Multiplier.coe_clm M hM (u.2 p),
        OAI.L2Multiplier.coe_clm (derivative n M p) (hD p) u.1, hs, hd]
        with X ha hb hc hd he
      change (OAI.L2Multiplier.clm M hM (u.2 p) +
        OAI.L2Multiplier.clm (derivative n M p) (hD p) u.1) X = _
      simp only [Pi.add_apply] at ha
      rw [ha, hb, hc]
      have h1 : M X * u.2 p X = u.2 p X := by
        by_cases h : u.2 p X = 0
        · simp [h]
        · rw [hOne X (he h), one_mul]
      have h2 : derivative n M p X * u.1 X = 0 := by
        by_cases h : u.1 X = 0
        · simp [h]
        · rw [hZero p X (hd h), zero_mul]
      rw [h1, h2, add_zero]
  rw [← hfix]
  exact smoothMultiplier_domain hMs hMp hM hD hO hu

end SFLean.Full.W.RESID207
