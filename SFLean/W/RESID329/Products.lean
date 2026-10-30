module

public import SFLean.W.RESID223.SmoothCore
public import SFLean.W.ACAL40.Limits

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Classical MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal ContDiff

namespace SFLean.Full.W.RESID329

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.THW071 SFLean.Full.W.AFD27

def pointProduct {i : ℕ} (f : Point → ℝ) : Config i → ℝ :=
  colorFactor ⟨f, 0⟩ Finset.univ

def pointProductDerivative {i : ℕ} (f : Point → ℝ) (p : Direction i) : Config i → ℝ :=
  colorDerivative ⟨f, 0⟩ Finset.univ p

theorem pointProduct_eq {i : ℕ} (f : Point → ℝ) (X : Config i) :
    pointProduct f X = ∏ a, f (X a) := by
  simp [pointProduct, colorFactor]

theorem pointProductDerivative_eq {i : ℕ} (f : Point → ℝ)
    (p : Direction i) (X : Config i) :
    pointProductDerivative f p X =
      (∏ a ∈ Finset.univ.erase p.1, f (X a)) *
        fderiv ℝ f (X p.1) (Pi.single p.2 1) := by
  simp [pointProductDerivative, colorDerivative, SFLean.Full.W.AFD27.choice, choiceDerivative]

theorem pointProduct_continuous {i : ℕ} {f : Point → ℝ} (hf : Continuous f) :
    Continuous (pointProduct (i := i) f) := by
  simp_rw [show pointProduct (i := i) f = fun X => ∏ a, f (X a) from
    funext (pointProduct_eq f)]
  exact continuous_finsetProd _ fun a _ => hf.comp (continuous_apply a)

theorem pointProduct_bound {i : ℕ} {f : Point → ℝ}
    (hb : ∀ x, |f x| ≤ 1) (X : Config i) : |pointProduct f X| ≤ 1 := by
  rw [pointProduct_eq, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun a _ => hb (X a))

theorem pointProductDerivative_bound {i : ℕ} {f : Point → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (hb : ∀ x, |f x| ≤ 1)
    (p : Direction i) (X : Config i) : |pointProductDerivative f p X| ≤ K := by
  rw [pointProductDerivative_eq, abs_mul, Finset.abs_prod]
  have hp : (∏ a ∈ Finset.univ.erase p.1, |f (X a)|) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun a _ => hb (X a))
  have hd : |fderiv ℝ f (X p.1) (Pi.single p.2 1)| ≤ K := by
    calc
      _ ≤ ‖fderiv ℝ f (X p.1)‖ * ‖Pi.single p.2 (1 : ℝ)‖ :=
        (fderiv ℝ f (X p.1)).le_opNorm _
      _ ≤ K := by
        simpa only [Pi.norm_single, norm_one, mul_one] using norm_fderiv_le_of_lipschitz ℝ hf
  simpa using mul_le_mul hp hd (abs_nonneg _) zero_le_one

theorem pointProduct_memLp {g : Geometry} {i : ℕ} {f : Point → ℝ}
    (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
    MemLp (fun X : Config i => (pointProduct f X : ℂ)) ∞ (configLaw g i) := by
  apply memLp_top_of_bound
    (Complex.continuous_ofReal.comp (pointProduct_continuous hf)).aestronglyMeasurable 1
  exact Eventually.of_forall fun X => by
    simpa using pointProduct_bound hb X

theorem pointProductDerivative_memLp {g : Geometry} {i : ℕ} {f : Point → ℝ}
    {K : NNReal} (hf : LipschitzWith K f) (hb : ∀ x, |f x| ≤ 1)
    (p : Direction i) :
    MemLp (fun X => (pointProductDerivative f p X : ℂ)) ∞ (configLaw g i) := by
  have hm : Measurable (pointProductDerivative f p) :=
    colorDerivative_measurable ⟨f, 0⟩ Finset.univ p
      ⟨K, hf, (LipschitzWith.const (0 : ℝ)).weaken (by positivity)⟩
  apply memLp_top_of_bound hm.complex_ofReal.aestronglyMeasurable K
  exact Eventually.of_forall fun X => by
    simpa using pointProductDerivative_bound hf hb p X

def pointProductJet {g : Geometry} {i : ℕ} {f : Point → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (hb : ∀ x, |f x| ≤ 1) : Jet g i →L[ℂ] Jet g i :=
  ((OAI.L2Multiplier.clm _ (pointProduct_memLp hf.continuous hb)).comp
    (.fst ℂ _ _)).prod (.pi fun p =>
      (OAI.L2Multiplier.clm _ (pointProduct_memLp hf.continuous hb)).comp
        ((ContinuousLinearMap.proj p).comp (.snd ℂ _ _)) +
      (OAI.L2Multiplier.clm _ (pointProductDerivative_memLp hf hb p)).comp (.fst ℂ _ _))

theorem pointProductJet_fst_coe {g : Geometry} {i : ℕ} {f : Point → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (hb : ∀ x, |f x| ≤ 1) (u : Jet g i) :
    (pointProductJet hf hb u).1 =ᵐ[configLaw g i]
      fun X => (pointProduct f X : ℂ) * u.1 X :=
  OAI.L2Multiplier.coe_clm _ (pointProduct_memLp hf.continuous hb) _

theorem pointProductJet_snd_coe {g : Geometry} {i : ℕ} {f : Point → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (hb : ∀ x, |f x| ≤ 1) (u : Jet g i) (p : Direction i) :
    (pointProductJet hf hb u).2 p =ᵐ[configLaw g i] fun X =>
      (pointProduct f X : ℂ) * u.2 p X + (pointProductDerivative f p X : ℂ) * u.1 X := by
  filter_upwards [OAI.L2Multiplier.coe_clm _ (pointProduct_memLp hf.continuous hb) (u.2 p),
    OAI.L2Multiplier.coe_clm _ (pointProductDerivative_memLp hf hb p) u.1,
    Lp.coeFn_add
      (OAI.L2Multiplier.clm _ (pointProduct_memLp hf.continuous hb) (u.2 p))
      (OAI.L2Multiplier.clm _ (pointProductDerivative_memLp hf hb p) u.1)] with X h1 h2 ha
  exact ha.trans (congrArg₂ (· + ·) h1 h2)

theorem pointProduct_periodic {g : Geometry} {f : Point → ℝ}
    (hp : periodicReal g 1 (fun X => f (X 0))) (i : ℕ) :
    periodicReal g i (pointProduct f) := by
  cases g with
  | container U => trivial
  | torus L =>
    intro z X
    apply congrArg Complex.ofReal
    simp_rw [pointProduct_eq]
    apply Finset.prod_congr rfl
    intro a _
    exact Complex.ofReal_injective (hp (fun _ => z a) (fun _ => X a))

theorem pointProduct_support {i : ℕ} (f : Point → ℝ) (a : Fin i) :
    tsupport (pointProduct (i := i) f) ⊆ (fun X => X a) ⁻¹' tsupport f :=
  SFLean.Full.W.RESID223.insideFactor_support (m := ⟨f, 0⟩) a

end SFLean.Full.W.RESID329
