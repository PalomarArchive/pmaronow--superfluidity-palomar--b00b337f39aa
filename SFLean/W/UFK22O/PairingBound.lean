module

public import SFLean.W.UFK22O.Remainder
public import SFLean.W.UFK07S.Carrier

@[expose] public section

/-! Integrated kernel bounds: a kernel dominated by a multiple of the zero-field kernel
pairs carrier vectors with at most that multiple of their norms. The proof passes the
absolute values of the vectors through the supplied zero-field contraction. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK22O
open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

theorem abs_memLp (f : PeriodicL2 ι L) :
    MemLp (fun x => ((‖f x‖ : ℝ) : ℂ)) 2 (periodicLaw ι L) :=
  (Lp.memLp f).norm.ofReal

/-- The absolute value of a carrier vector, again in the carrier. -/
def absVector {G : Set (Periodic ι L)} (hG : IsOpen G) (f : UFK07S.Space ι L G) :
    UFK07S.Space ι L G :=
  ⟨(abs_memLp (f : PeriodicL2 ι L)).toLp _, by
    change _ ∈ Operators.physicalSpace (periodicFormDomain ι L G)
    rw [UFK07S.carrier_eq_supported hG]
    have hf : (f : PeriodicL2 ι L) ∈ UFK07S.supportedSubmodule G := by
      rw [← UFK07S.carrier_eq_supported hG]
      exact f.property
    change ∀ᵐ x ∂periodicLaw ι L, x ∉ G → _ = 0
    filter_upwards [hf, (abs_memLp (f : PeriodicL2 ι L)).coeFn_toLp] with x hx hc
    intro hout
    rw [hc, hx hout, norm_zero, Complex.ofReal_zero]⟩

theorem absVector_coe {G : Set (Periodic ι L)} (hG : IsOpen G) (f : UFK07S.Space ι L G) :
    ((absVector hG f : UFK07S.Space ι L G) : PeriodicL2 ι L) =ᵐ[periodicLaw ι L]
      fun x => ((‖(f : PeriodicL2 ι L) x‖ : ℝ) : ℂ) :=
  (abs_memLp (f : PeriodicL2 ι L)).coeFn_toLp

theorem absVector_norm {G : Set (Periodic ι L)} (hG : IsOpen G) (f : UFK07S.Space ι L G) :
    ‖absVector hG f‖ = ‖f‖ := by
  change ‖(abs_memLp (f : PeriodicL2 ι L)).toLp _‖ = ‖(f : PeriodicL2 ι L)‖
  rw [Lp.norm_toLp, Lp.norm_def]
  congr 1
  exact eLpNorm_congr_norm_ae (abs_memLp (f : PeriodicL2 ι L)).aestronglyMeasurable
    (Lp.aestronglyMeasurable _) (ae_of_all _ fun x => by rw [Complex.norm_real, norm_norm])

/-- Integrated domination by the zero-field kernel. -/
theorem dominated_pairing_le (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (P₀ : ℝ → UFK07S.Space ι L G →L[ℂ] UFK07S.Space ι L G)
    (hp₀ : Contrib.HFKA05.KernelPairingStatement (periodicLaw ι L)
      (periodicFormDomain ι L G) (periodicKernel ι L κ G (fun _ => 0)) P₀)
    (he₀ : Contrib.HFKA05.HeatEvolutionStatement P₀ 0)
    (t : ℝ) (ht : 0 < t) (R : Periodic ι L → Periodic ι L → ℂ)
    (hR : Measurable (Function.uncurry R)) (c : ℝ) (hc : 0 ≤ c)
    (hRb : ∀ x y, ‖R x y‖ ≤ c * (periodicMass ι L κ G (fun _ => 0) ⟨t, ht⟩ x y).toReal)
    (f g : UFK07S.Space ι L G) :
    Integrable (kernelPair (periodicLaw ι L) R (g : PeriodicL2 ι L) (f : PeriodicL2 ι L))
        ((periodicLaw ι L).prod (periodicLaw ι L)) ∧
      ‖∫ z, kernelPair (periodicLaw ι L) R (g : PeriodicL2 ι L) (f : PeriodicL2 ι L) z
        ∂((periodicLaw ι L).prod (periodicLaw ι L))‖ ≤ c * ‖f‖ * ‖g‖ := by
  let μ := periodicLaw ι L
  let : IsFiniteMeasure μ := HFKA06.periodicLaw_finite ι L
  obtain ⟨Ck, hCk0, hCk⟩ := periodicMass_toReal_le (L := L) κ hκ ⟨t, ht⟩
  have hf1 : Integrable (fun x => ‖(f : PeriodicL2 ι L) x‖) μ :=
    ((Lp.memLp (f : PeriodicL2 ι L)).integrable (by norm_num)).norm
  have hg1 : Integrable (fun x => ‖(g : PeriodicL2 ι L) x‖) μ :=
    ((Lp.memLp (g : PeriodicL2 ι L)).integrable (by norm_num)).norm
  have hk0m : Measurable (fun z : Periodic ι L × Periodic ι L =>
      (periodicMass ι L κ G (fun _ => 0) ⟨t, ht⟩ z.1 z.2).toReal) :=
    (HFKA06.measurable_periodicMass_zero ι L κ G hG ⟨t, ht⟩).ennreal_toReal
  -- the real majorant
  let m : Periodic ι L × Periodic ι L → ℝ := fun z =>
    ‖(f : PeriodicL2 ι L) z.1‖ * (periodicMass ι L κ G (fun _ => 0) ⟨t, ht⟩ z.1 z.2).toReal *
      ‖(g : PeriodicL2 ι L) z.2‖
  have hmm : Measurable m :=
    (((Lp.stronglyMeasurable (f : PeriodicL2 ι L)).measurable.norm.comp measurable_fst).mul
      hk0m).mul ((Lp.stronglyMeasurable (g : PeriodicL2 ι L)).measurable.norm.comp measurable_snd)
  have hmi : Integrable m (μ.prod μ) := by
    apply ((hf1.mul_prod hg1).const_mul Ck).mono' hmm.aestronglyMeasurable
    refine Eventually.of_forall fun z => ?_
    have h0 := (periodicMass ι L κ G (fun _ => 0) ⟨t, ht⟩ z.1 z.2).toReal_nonneg
    simp only [m, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) h0) (norm_nonneg _))]
    calc ‖(f : PeriodicL2 ι L) z.1‖ * (periodicMass ι L κ G (fun _ => 0) ⟨t, ht⟩ z.1 z.2).toReal *
          ‖(g : PeriodicL2 ι L) z.2‖ ≤ ‖(f : PeriodicL2 ι L) z.1‖ * Ck *
          ‖(g : PeriodicL2 ι L) z.2‖ := by gcongr; exact hCk G hG z.1 z.2
      _ = _ := by ring
  have hpm : Measurable (kernelPair μ R (g : PeriodicL2 ι L) (f : PeriodicL2 ι L)) :=
    ((Complex.continuous_conj.measurable.comp
      ((Lp.stronglyMeasurable (f : PeriodicL2 ι L)).measurable.comp measurable_fst)).mul hR).mul
      ((Lp.stronglyMeasurable (g : PeriodicL2 ι L)).measurable.comp measurable_snd)
  have hpb : ∀ z, ‖kernelPair μ R (g : PeriodicL2 ι L) (f : PeriodicL2 ι L) z‖ ≤ c * m z := by
    intro z
    simp only [kernelPair, norm_mul, norm_star, m]
    calc ‖(f : PeriodicL2 ι L) z.1‖ * ‖R z.1 z.2‖ * ‖(g : PeriodicL2 ι L) z.2‖ ≤
        ‖(f : PeriodicL2 ι L) z.1‖ *
          (c * (periodicMass ι L κ G (fun _ => 0) ⟨t, ht⟩ z.1 z.2).toReal) *
          ‖(g : PeriodicL2 ι L) z.2‖ := by gcongr; exact hRb z.1 z.2
      _ = _ := by ring
  refine ⟨(hmi.const_mul c).mono' hpm.aestronglyMeasurable (ae_of_all _ hpb), ?_⟩
  -- the majorant is a matrix element of the zero-field contraction
  have hpair := hp₀ t ht (absVector hG g) (absVector hG f)
  have hF := absVector_coe hG f
  have hG' := absVector_coe hG g
  have hF2 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae_eq_comp hF
  have hG2 := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae_eq_comp hG'
  have hmint : (∫ z, kernelPair μ (periodicKernel ι L κ G (fun _ => 0) ⟨t, ht⟩)
      ((absVector hG g : UFK07S.Space ι L G) : PeriodicL2 ι L)
      ((absVector hG f : UFK07S.Space ι L G) : PeriodicL2 ι L) z ∂(μ.prod μ)) = ((∫ z, m z ∂(μ.prod μ) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hF2, hG2] with z h1 h2
    simp only [Function.comp_apply] at h1 h2
    simp only [kernelPair, m, h1, h2, HFKA06.periodicKernel_zero_eq ι L κ hκ G hG]
    rw [Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have hle : ∫ z, m z ∂(μ.prod μ) ≤ ‖f‖ * ‖g‖ := by
    have h := hpair.2
    rw [hmint] at h
    have hn : ‖inner ℂ (absVector hG f) (P₀ t (absVector hG g))‖ ≤ ‖f‖ * ‖g‖ := by
      calc _ ≤ ‖absVector hG f‖ * ‖P₀ t (absVector hG g)‖ := norm_inner_le_norm _ _
        _ ≤ ‖absVector hG f‖ * ‖absVector hG g‖ := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          simpa only [zero_mul, Real.exp_zero, one_mul] using
            he₀.2.2.2.2 t ht.le (absVector hG g)
        _ = ‖f‖ * ‖g‖ := by rw [absVector_norm, absVector_norm]
    rw [h, Complex.norm_real, Real.norm_eq_abs] at hn
    exact (le_abs_self _).trans hn
  calc ‖∫ z, kernelPair μ R (g : PeriodicL2 ι L) (f : PeriodicL2 ι L) z ∂(μ.prod μ)‖ ≤
        ∫ z, c * m z ∂(μ.prod μ) :=
      norm_integral_le_of_norm_le (hmi.const_mul c) (ae_of_all _ hpb)
    _ = c * ∫ z, m z ∂(μ.prod μ) := integral_const_mul _ _
    _ ≤ c * (‖f‖ * ‖g‖) := mul_le_mul_of_nonneg_left hle hc
    _ = c * ‖f‖ * ‖g‖ := by ring

end SFLean.Full.W.UFK22O
