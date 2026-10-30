module

public import SFLean.W.CRM20.Lipschitz
public import SFLean.W.CRM20.Regularity
public import SFLean.W.DEDUP05.SmoothDomain

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.CRM20
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.DEDUP05 (multiplyJet)

theorem multiplyJet_scalar_ae {g : Geometry} {n : ℕ} (b : Config n → ℂ)
    (hb : MemLp b ∞ (configLaw g n))
    (hd : ∀ p, MemLp (derivative n b p) ∞ (configLaw g n)) (u : Jet g n) :
    (multiplyJet b hb hd u).1 =ᵐ[configLaw g n] fun Y => b Y * u.1 Y :=
  OAI.L2Multiplier.coe_clm b hb u.1

theorem multiplyJet_gradient_ae {g : Geometry} {n : ℕ} (b : Config n → ℂ)
    (hb : MemLp b ∞ (configLaw g n))
    (hd : ∀ p, MemLp (derivative n b p) ∞ (configLaw g n)) (u : Jet g n)
    (p : Direction n) :
    (multiplyJet b hb hd u).2 p =ᵐ[configLaw g n]
      fun Y => b Y * u.2 p Y + derivative n b p Y * u.1 Y := by
  exact (Lp.coeFn_add _ _).trans
    ((OAI.L2Multiplier.coe_clm b hb (u.2 p)).add
      (OAI.L2Multiplier.coe_clm _ (hd p) u.1))

theorem multiply_smooth_ibp {g : Geometry} {n : ℕ}
    [(configLaw g n).IsAddHaarMeasure] {b F : Config n → ℂ}
    {K B : ℝ≥0} (hb : LipschitzWith K b) (hB : ∀ Y, ‖b Y‖ ≤ B)
    (hF : ContDiff ℝ ∞ F) (hcF : HasCompactSupport F)
    (hbm : MemLp b ∞ (configLaw g n))
    (hbd : ∀ p, MemLp (derivative n b p) ∞ (configLaw g n))
    (hFm : MemLp F 2 (configLaw g n))
    (hFd : ∀ p, MemLp (derivative n F p) 2 (configLaw g n))
    (p : Direction n) (φ : Config n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    let u : Jet g n := (hFm.toLp F, fun p => (hFd p).toLp _)
    (∫ Y, φ Y • (multiplyJet b hbm hbd u).2 p Y ∂configLaw g n) =
      -(∫ Y, fderiv ℝ φ Y (Pi.single p.1 (Pi.single p.2 1)) •
        (multiplyJet b hbm hbd u).1 Y ∂configLaw g n) := by
  dsimp only
  let u : Jet g n := (hFm.toLp F, fun p => (hFd p).toLp _)
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcF hF (by simp)
  obtain ⟨D, hD⟩ := hcF.exists_bound_of_continuous hF.continuous
  let M : ℝ≥0 := ⟨max D 0, le_max_right _ _⟩
  have hFM (Y) : ‖F Y‖ ≤ M := (hD Y).trans (le_max_left _ _)
  have hlip := SFLean.Full.W.ARM1801.bounded_mul_lipschitz hb hC hB hFM
  have hs : (multiplyJet b hbm hbd u).1 =ᵐ[configLaw g n]
      (fun Y => b Y * F Y) := by
    filter_upwards [multiplyJet_scalar_ae b hbm hbd u, hFm.coeFn_toLp]
      with Y hY hfY
    exact hY.trans (congrArg (b Y * ·) hfY)
  have hg : (multiplyJet b hbm hbd u).2 p =ᵐ[configLaw g n]
      derivative n (fun Y => b Y * F Y) p := by
    filter_upwards [multiplyJet_gradient_ae b hbm hbd u p,
      hFm.coeFn_toLp, (hFd p).coeFn_toLp, hb.ae_differentiableAt (μ := configLaw g n)]
      with Y hY hfY hdY hbY
    rw [hY]
    change b Y * ((hFd p).toLp _ Y) + derivative n b p Y * (hFm.toLp _ Y) = _
    rw [hfY, hdY]
    simp only [derivative, fderiv_fun_mul hbY (hF.differentiable (by simp) Y),
      add_apply, smul_apply, smul_eq_mul]
    ring
  rw [integral_congr_ae (hg.mono fun Y hY => congrArg (φ Y • ·) hY),
    integral_congr_ae (hs.mono fun Y hY => congrArg
      (fderiv ℝ φ Y (Pi.single p.1 (Pi.single p.2 1)) • ·) hY)]
  exact complex_lipschitz_ibp (configLaw g n) hlip φ hφ hc _

theorem map_ibp {g : Geometry} {r : ℝ} {j n : ℕ}
    [(configLaw g n).IsAddHaarMeasure]
    (A : Jet g j →L[ℂ] Jet g n)
    (hcore : ∀ z ∈ smoothCore g r j univ false,
      ∀ (p : Direction n) (φ : Config n → ℝ), ContDiff ℝ ∞ φ →
        HasCompactSupport φ →
        (∫ Y, φ Y • (A z).2 p Y ∂configLaw g n) =
          -(∫ Y, fderiv ℝ φ Y (Pi.single p.1 (Pi.single p.2 1)) •
            (A z).1 Y ∂configLaw g n))
    {u : Jet g j} (hu : u ∈ formDomain g r j univ false)
    (p : Direction n) (φ : Config n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    (∫ Y, φ Y • (A u).2 p Y ∂configLaw g n) =
      -(∫ Y, fderiv ℝ φ Y (Pi.single p.1 (Pi.single p.2 1)) •
        (A u).1 Y ∂configLaw g n) := by
  let φ' := fun Y => fderiv ℝ φ Y (Pi.single p.1 (Pi.single p.2 1))
  have hc' : HasCompactSupport φ' := hc.fderiv_apply ℝ _
  have hφ' : Continuous φ' :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have ht : MemLp (fun Y => (φ Y : ℂ)) 2 (configLaw g n) :=
    (Complex.continuous_ofReal.comp hφ.continuous).memLp_of_hasCompactSupport
      (hc.comp_left Complex.ofReal_zero)
  have ht' : MemLp (fun Y => (φ' Y : ℂ)) 2 (configLaw g n) :=
    (Complex.continuous_ofReal.comp hφ').memLp_of_hasCompactSupport
      (hc'.comp_left Complex.ofReal_zero)
  have he : inner ℂ (ht.toLp _) ((A u).2 p) = -inner ℂ (ht'.toLp _) (A u).1 := by
    apply closure_minimal (s := smoothCore g r j univ false)
      (t := {z : Jet g j | inner ℂ (ht.toLp _) ((A z).2 p) =
        -inner ℂ (ht'.toLp _) (A z).1}) ?_ ?_ hu
    · intro z hz
      have hl := SFLean.Full.W.THW021.realTest_inner φ ht ((A z).2 p) (Lp.memLp _)
      have hr := SFLean.Full.W.THW021.realTest_inner φ' ht' (A z).1 (Lp.memLp _)
      rw [Lp.toLp_coeFn] at hl hr
      change inner ℂ (ht.toLp _) ((A z).2 p) = -inner ℂ (ht'.toLp _) (A z).1
      rw [hl, hr]
      exact hcore z hz p φ hφ hc
    · exact isClosed_eq
        (continuous_const.inner (((continuous_apply p).comp continuous_snd).comp A.continuous))
        ((continuous_const.inner (continuous_fst.comp A.continuous)).neg)
  have hleft := SFLean.Full.W.THW021.realTest_inner φ ht ((A u).2 p) (Lp.memLp _)
  have hright := SFLean.Full.W.THW021.realTest_inner φ' ht' (A u).1 (Lp.memLp _)
  rw [Lp.toLp_coeFn] at hleft hright
  rw [← hleft, ← hright]
  exact he

theorem gradient_eq_of_ibp {g : Geometry} {n : ℕ}
    [(configLaw g n).IsAddHaarMeasure] {u v : Jet g n} (hs : u.1 = v.1)
    (hu : ∀ (p : Direction n) (φ : Config n → ℝ), ContDiff ℝ ∞ φ →
      HasCompactSupport φ → (∫ Y, φ Y • u.2 p Y ∂configLaw g n) =
        -(∫ Y, fderiv ℝ φ Y (Pi.single p.1 (Pi.single p.2 1)) • u.1 Y ∂configLaw g n))
    (hv : ∀ (p : Direction n) (φ : Config n → ℝ), ContDiff ℝ ∞ φ →
      HasCompactSupport φ → (∫ Y, φ Y • v.2 p Y ∂configLaw g n) =
        -(∫ Y, fderiv ℝ φ Y (Pi.single p.1 (Pi.single p.2 1)) • v.1 Y ∂configLaw g n)) :
    u.2 = v.2 := by
  funext p
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (u.2 p)).locallyIntegrable (by norm_num))
    ((Lp.memLp (v.2 p)).locallyIntegrable (by norm_num))
  intro φ hφ hc
  rw [hu p φ hφ hc, hv p φ hφ hc, hs]

end SFLean.Full.W.CRM20
