module

public import SFLean.Full.Torus.DilationNodes

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace SFLean.Full.W.LTX007

open SFLean.Full.Operators SFLean.Full.Torus

theorem scaleFunction_congr (hL2 : L2DilationStatement) (N : ℕ) (L s : Length)
    (f g : Configuration N (scaledSide L s) → ℂ)
    (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp f 2 (torusLaw N (scaledSide L s)))
    (hg2 : MemLp g 2 (torusLaw N (scaledSide L s)))
    (hfg : f =ᵐ[torusLaw N (scaledSide L s)] g) :
    scaleFunction N L s f =ᵐ[torusLaw N L] scaleFunction N L s g := by
  have hz : eLpNorm (f - g) 2 (torusLaw N (scaledSide L s)) = 0 := by
    apply (eLpNorm_eq_zero_iff (by norm_num : (2 : ENNReal) ≠ 0)).2
    filter_upwards [hfg] with X hX
    simp [hX]
  have hs := (hL2 N L s (f - g) (hf.sub hg) (hf2.sub hg2)).2.trans hz
  have ha := (eLpNorm_eq_zero_iff (by norm_num : (2 : ENNReal) ≠ 0)).1 hs
  filter_upwards [ha] with X hX
  simpa only [scaleFunction, Pi.sub_apply, Pi.zero_apply, mul_sub, sub_eq_zero] using hX

/-- The stipulated L² pullback is well defined on equivalence classes. -/
def scalarDilation (hL2 : L2DilationStatement) (N : ℕ) (L s : Length) :
    TorusL2 N (scaledSide L s) →ₗᵢ[ℂ] TorusL2 N L where
  toFun f := (hL2 N L s f (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).1.toLp
    (scaleFunction N L s f)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    have h := scaleFunction_congr hL2 N L s ⇑(f + g) (⇑f + ⇑g)
      (Lp.stronglyMeasurable (f + g)).measurable
      ((Lp.stronglyMeasurable f).measurable.add (Lp.stronglyMeasurable g).measurable)
      (Lp.memLp (f + g)) ((Lp.memLp f).add (Lp.memLp g)) (Lp.coeFn_add f g)
    filter_upwards [h] with X hX
    simpa only [scaleFunction, Pi.add_apply, mul_add] using hX
  map_smul' c f := by
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    have h := scaleFunction_congr hL2 N L s ⇑(c • f) (c • ⇑f)
      (Lp.stronglyMeasurable (c • f)).measurable
      ((Lp.stronglyMeasurable f).measurable.const_smul c)
      (Lp.memLp (c • f)) ((Lp.memLp f).const_smul c) (Lp.coeFn_smul c f)
    filter_upwards [h] with X hX
    simpa only [scaleFunction, Pi.smul_apply, smul_eq_mul, mul_left_comm,
      RingHom.id_apply] using hX
  norm_map' f := by
    change ‖(hL2 N L s f (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).1.toLp
      (scaleFunction N L s f)‖ = ‖f‖
    rw [Lp.norm_toLp, (hL2 N L s f (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).2]
    rfl

theorem scalarDilation_coe (hL2 : L2DilationStatement) (N : ℕ) (L s : Length)
    (f : TorusL2 N (scaledSide L s)) :
    scalarDilation hL2 N L s f =ᵐ[torusLaw N L] scaleFunction N L s f :=
  (hL2 N L s f (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).1.coeFn_toLp

/-- Pull back the scalar coordinate and each derivative with its specified factor. -/
def jetDilation (hL2 : L2DilationStatement) (N : ℕ) (L s : Length) :
    TorusJet N (scaledSide L s) →ₗ[ℂ] TorusJet N L where
  toFun u := makeJet (scalarDilation hL2 N L s (scalar u))
    (fun p => (s.val⁻¹ : ℂ) • scalarDilation hL2 N L s (gradient u p))
  map_add' u v := by
    apply (WithLp.ext_iff 2).mpr
    funext p
    cases p <;> simp [makeJet, scalar, gradient, map_add, smul_add]
  map_smul' c u := by
    apply (WithLp.ext_iff 2).mpr
    funext p
    cases p with
    | none => exact map_smul (scalarDilation hL2 N L s) c (scalar u)
    | some p =>
      change (s.val⁻¹ : ℂ) • scalarDilation hL2 N L s (c • gradient u p) =
        c • ((s.val⁻¹ : ℂ) • scalarDilation hL2 N L s (gradient u p))
      rw [map_smul]
      exact smul_comm _ _ _

theorem jetDilation_injective (hL2 : L2DilationStatement) (N : ℕ) (L s : Length) :
    Function.Injective (jetDilation hL2 N L s) := by
  intro u v h
  apply (WithLp.ext_iff 2).mpr
  funext p
  cases p with
  | none => exact (scalarDilation hL2 N L s).injective (congrArg scalar h)
  | some p =>
    apply (scalarDilation hL2 N L s).injective
    apply smul_right_injective _
      (show (s.val⁻¹ : ℂ) ≠ 0 from inv_ne_zero (Complex.ofReal_ne_zero.mpr s.property.ne'))
    exact congrArg (fun w => gradient w p) h

theorem jetDilation_scaling (hL2 : L2DilationStatement) (N : ℕ) (L s : Length)
    (u : TorusJet N (scaledSide L s)) :
    JetScaling N L s u (jetDilation hL2 N L s u) := by
  constructor
  · exact scalarDilation_coe hL2 N L s (scalar u)
  · intro p
    filter_upwards [Lp.coeFn_smul (s.val⁻¹ : ℂ)
      (scalarDilation hL2 N L s (gradient u p)),
      scalarDilation_coe hL2 N L s (gradient u p)] with X hsm he
    change ((s.val⁻¹ : ℂ) • scalarDilation hL2 N L s (gradient u p)) X = _
    rw [hsm, Pi.smul_apply, smul_eq_mul, he]
    simp only [scaleFunction]
    rw [div_eq_mul_inv]
    ring

theorem jetDilation_scaling_iff (hL2 : L2DilationStatement) (N : ℕ) (L s : Length)
    (u : TorusJet N (scaledSide L s)) (v : TorusJet N L) :
    JetScaling N L s u v ↔ jetDilation hL2 N L s u = v := by
  constructor
  · intro h
    have ht := jetDilation_scaling hL2 N L s u
    apply (WithLp.ext_iff 2).mpr
    funext p
    cases p with
    | none =>
      apply Lp.ext
      filter_upwards [ht.1, h.1] with X hX hY
      exact hX.trans hY.symm
    | some p =>
      apply Lp.ext
      filter_upwards [ht.2 p, h.2 p] with X hX hY
      exact hX.trans hY.symm
  · rintro rfl
    exact jetDilation_scaling hL2 N L s u

theorem jetDilation_scalar_norm (hL2 : L2DilationStatement) (N : ℕ) (L s : Length)
    (u : TorusJet N (scaledSide L s)) :
    ‖scalar (jetDilation hL2 N L s u)‖ = ‖scalar u‖ :=
  (scalarDilation hL2 N L s).norm_map (scalar u)

theorem jetDilation_domains (hL2 : L2DilationStatement) (hsmooth : SmoothDilationStatement)
    (hclosure : ClosureDilationStatement) (N : ℕ) (L s : Length) (a : ℝ) (ha : 0 < a) :
    (∀ u ∈ torusFormDomain N (scaledSide L s) (a / s.val),
      jetDilation hL2 N L s u ∈ torusFormDomain N L a) ∧
    (∀ v ∈ torusFormDomain N L a,
      ∃ u ∈ torusFormDomain N (scaledSide L s) (a / s.val),
        jetDilation hL2 N L s u = v) := by
  have hd := hclosure hL2 hsmooth N L s a ha
  constructor
  · intro u hu
    obtain ⟨v, hv, hscale⟩ := hd.1 u hu
    rw [(jetDilation_scaling_iff hL2 N L s u v).mp hscale]
    exact hv
  · intro v hv
    obtain ⟨u, hu, hscale⟩ := hd.2 v hv
    exact ⟨u, hu, (jetDilation_scaling_iff hL2 N L s u v).mp hscale⟩

end SFLean.Full.W.LTX007
