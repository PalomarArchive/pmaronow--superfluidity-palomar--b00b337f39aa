module

public import SFLean.W.UFK22O.Moment

@[expose] public section

/-! Pairing of the linear path moment with carrier vectors: it equals physical time times
the normalized insertion average of the zero evolution on both legs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK22O
open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

attribute [local irreducible] markedKernel markedMass periodicMass periodicKernel

theorem momentKernel_pairing (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ z, |V z| ≤ M) (P₀ : ℝ → UFK07S.Space ι L G →L[ℂ] UFK07S.Space ι L G)
    (hp₀ : Contrib.HFKA05.KernelPairingStatement (periodicLaw ι L)
      (periodicFormDomain ι L G) (periodicKernel ι L κ G (fun _ => 0)) P₀)
    (he₀ : Contrib.HFKA05.HeatEvolutionStatement P₀ 0)
    (f g : UFK07S.Space ι L G) (t : ℝ) (ht : 0 < t) :
    Integrable (kernelPair (periodicLaw ι L)
        (fun x y => (momentKernel ι L κ G V ⟨t, ht⟩ x y : ℂ))
        (g : PeriodicL2 ι L) (f : PeriodicL2 ι L)) ((periodicLaw ι L).prod (periodicLaw ι L)) ∧
    ∫ z, kernelPair (periodicLaw ι L) (fun x y => (momentKernel ι L κ G V ⟨t, ht⟩ x y : ℂ))
        (g : PeriodicL2 ι L) (f : PeriodicL2 ι L) z ∂((periodicLaw ι L).prod (periodicLaw ι L)) =
      (t : ℂ) * ∫ s, inner ℂ f (HFKA05.duhamelAverage P₀ P₀
        (HFKA05.compressedPotential (periodicLaw ι L) V hV M hb (periodicFormDomain ι L G))
          g t s) ∂Fix2.OP.timeLaw := by
  let μ := periodicLaw ι L
  let : IsFiniteMeasure μ := HFKA06.periodicLaw_finite ι L
  let := timeLaw_probability
  let T : Duration := ⟨t, ht⟩
  let B := HFKA05.compressedPotential (periodicLaw ι L) V hV M hb (periodicFormDomain ι L G)
  obtain ⟨Ck, hCk0, hCk⟩ := periodicMass_toReal_le (L := L) κ hκ T
  have hf1 : Integrable (fun x => ‖(f : PeriodicL2 ι L) x‖) μ :=
    ((Lp.memLp (f : PeriodicL2 ι L)).integrable (by norm_num)).norm
  have hg1 : Integrable (fun x => ‖(g : PeriodicL2 ι L) x‖) μ :=
    ((Lp.memLp (g : PeriodicL2 ι L)).integrable (by norm_num)).norm
  have hfm := (Lp.stronglyMeasurable (f : PeriodicL2 ι L)).measurable
  have hgm := (Lp.stronglyMeasurable (g : PeriodicL2 ι L)).measurable
  -- the moment pairing is absolutely integrable
  have hMm : Measurable (fun z : Periodic ι L × Periodic ι L =>
      (momentKernel ι L κ G V T z.1 z.2 : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_momentKernel κ G hG V hV T)
  have hMb : ∀ x y, ‖(momentKernel ι L κ G V T x y : ℂ)‖ ≤ t * (M * Ck) := by
    intro x y
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (momentKernel_abs_le κ hκ G hG V hV M hM hb T x y).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCk G hG x y) hM) ht.le)
  refine ⟨UFK22S.bounded_kernelPair_integrable μ
    (fun x y => (momentKernel ι L κ G V T x y : ℂ)) hMm _ hMb _ _, ?_⟩
  -- the marked integrand on (space × space) × time
  let F : Periodic ι L × Periodic ι L → Time → ℂ := fun z u =>
    star ((f : PeriodicL2 ι L) z.1) * (markedKernel ι L κ G V T u z.1 z.2 : ℂ) *
      (g : PeriodicL2 ι L) z.2
  have hFm : Measurable (Function.uncurry F) := by
    have hk : Measurable (fun p : (Periodic ι L × Periodic ι L) × Time =>
        markedKernel ι L κ G V T p.2 p.1.1 p.1.2) :=
      (measurable_markedKernel κ G hG V hV T).comp measurable_swap
    exact ((Complex.continuous_conj.measurable.comp (hfm.comp
      (measurable_fst.comp measurable_fst))).mul (Complex.measurable_ofReal.comp hk)).mul
        (hgm.comp (measurable_snd.comp measurable_fst))
  have hFi : Integrable (Function.uncurry F) ((μ.prod μ).prod Fix2.OP.timeLaw) := by
    have hmajor : Integrable (fun p : (Periodic ι L × Periodic ι L) × Time =>
        (M * Ck) * (‖(f : PeriodicL2 ι L) p.1.1‖ * ‖(g : PeriodicL2 ι L) p.1.2‖) * (1 : ℝ))
        ((μ.prod μ).prod Fix2.OP.timeLaw) :=
      ((hf1.mul_prod hg1).const_mul _).mul_prod (integrable_const 1)
    apply hmajor.mono' hFm.aestronglyMeasurable
    refine Eventually.of_forall fun p => ?_
    have hk := (markedKernel_abs_le κ hκ G hG V hV M hM hb T p.2 p.1.1 p.1.2).trans
      (mul_le_mul_of_nonneg_left (hCk G hG p.1.1 p.1.2) hM)
    simp only [F, Function.uncurry, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
      mul_one]
    calc ‖(f : PeriodicL2 ι L) p.1.1‖ * |markedKernel ι L κ G V T p.2 p.1.1 p.1.2| *
          ‖(g : PeriodicL2 ι L) p.1.2‖ ≤
        ‖(f : PeriodicL2 ι L) p.1.1‖ * (M * Ck) * ‖(g : PeriodicL2 ι L) p.1.2‖ := by gcongr
      _ = _ := by ring
  have hmom (z : Periodic ι L × Periodic ι L) :
      kernelPair μ (fun x y => (momentKernel ι L κ G V T x y : ℂ))
        (g : PeriodicL2 ι L) (f : PeriodicL2 ι L) z = (t : ℂ) * ∫ u, F z u ∂Fix2.OP.timeLaw := by
    simp only [F, kernelPair, momentKernel]
    rw [integral_mul_const, integral_const_mul, integral_complex_ofReal]
    push_cast
    ring
  -- the cut-time identity at interior times
  have hcutu : ∀ᵐ u ∂Fix2.OP.timeLaw, (∫ z, F z u ∂(μ.prod μ)) =
      inner ℂ f (HFKA05.duhamelAverage P₀ P₀ B g t (unitInterval.symm u)) := by
    filter_upwards [UFK22S.timeLaw_ae_interior] with u hu
    let a : Duration := ⟨t * u.val, mul_pos ht hu.1⟩
    let b : Duration := ⟨t * (1 - u.val), mul_pos ht (sub_pos.mpr hu.2)⟩
    have hab : addDuration a b = T := Subtype.ext (by
      change t * u.val + t * (1 - u.val) = t
      ring)
    have hc : PATH018.cutTime a b = u := Subtype.ext (by
      rw [PATH018.cutTime_val]
      change t * u.val / (t * u.val + t * (1 - u.val)) = u.val
      rw [show t * u.val + t * (1 - u.val) = t by ring]
      field_simp)
    have h := marked_pairing_cut κ hκ G hG V hV M hM hb P₀ hp₀ he₀ f g a b
    rw [hab, hc] at h
    have h1 : t * (1 - (unitInterval.symm u : ℝ)) = a.val := by
      rw [unitInterval.coe_symm_eq]
      change _ = t * u.val
      ring
    have h2 : t * (unitInterval.symm u : ℝ) = b.val := by
      rw [unitInterval.coe_symm_eq]
    simp only [HFKA05.duhamelAverage, h1, h2]
    exact h
  calc
    _ = ∫ z, (t : ℂ) * ∫ u, F z u ∂Fix2.OP.timeLaw ∂(μ.prod μ) :=
      integral_congr_ae (ae_of_all _ fun z => hmom z)
    _ = (t : ℂ) * ∫ u, ∫ z, F z u ∂(μ.prod μ) ∂Fix2.OP.timeLaw := by
      rw [integral_const_mul, integral_integral_swap hFi]
    _ = (t : ℂ) * ∫ u, inner ℂ f (HFKA05.duhamelAverage P₀ P₀ B g t (unitInterval.symm u))
        ∂Fix2.OP.timeLaw := by
      rw [integral_congr_ae hcutu]
    _ = _ := by
      rw [timeLaw_integral_symm (fun s => inner ℂ f (HFKA05.duhamelAverage P₀ P₀ B g t s))]

end SFLean.Full.W.UFK22O
