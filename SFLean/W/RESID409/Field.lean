module

public import SFLean.W.RESID319.Heat
public import SFLean.W.SDX005.Normalization
public import SFLean.W.AMM21.Perturbation

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace SFLean.Full.W.RESID409
open SFLean.Full.Contrib SFLean.Full.Contrib.RESID319
open SFLean.Full.Thermal.Sandwich

theorem field_spectrum (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W)
    (D : Fix2.SAND.SectorData (d := 3) (labelledGeometry q J))
    (hD : Fix2.SAND.DirichletLinked (labelledGeometry q J)
      (SUPT.torusCharts (SUPT.length q)) 3 D) :
    ∃ L : Hamiltonian (LabelledSpace q J) (D.index (uncoloured J)),
      HeatRegular L ∧ SUPT.fieldLinked (labelledGeometry q J) D (uncoloured J)
        (labelledPotential q J W) L := by
  let μ := (labelledGeometry q J).law.restrict
    (colorAllowed (labelledGeometry q J) (uncoloured J))
  let V := labelledPotential q J W
  have hV : Measurable V := RESID319.labelledPotential_measurable q J W hW.1
  have hbound : ∀ x, |V x| ≤ (J : ℝ) := RESID319.labelledPotential_bound q J W hW
  have hq : MemLp (fun x => ((-V x : ℝ) : ℂ)) ∞ μ := by
    apply memLp_top_of_bound (Complex.measurable_ofReal.comp hV.neg).aestronglyMeasurable (J : ℝ)
    exact .of_forall (fun x => by simpa only [Function.comp_apply, Pi.neg_apply,
      Complex.norm_real, Real.norm_eq_abs, abs_neg] using hbound x)
  let F := SDX005.l2Multiplier μ (fun x => ((-V x : ℝ) : ℂ)) hq
  have hformula (f : LabelledSpace q J) :
      ∀ᵐ x ∂μ, F f x = ((-V x : ℝ) : ℂ) * f x :=
    SDX005.l2Multiplier_formula μ _ hq f
  have hsym : F.IsSymmetric := by
    intro f g
    simp only [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hformula f, hformula g] with x hf hg
    change inner ℂ (F f x) (g x) = inner ℂ (f x) (F g x)
    rw [hf, hg]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  obtain ⟨L, hreg, hdom, hpair⟩ := AMM21.bounded_symmetric_spectrum
    (D.K (uncoloured J)) (hD.1 (uncoloured J)) F hsym
  refine ⟨L, hreg, hdom, ?_⟩
  intro f hf g hg
  have heq : (fun x => inner ℂ (f x) (F g x)) =ᵐ[μ]
      (fun x => -(star (f x) * (V x : ℂ) * g x)) := by
    filter_upwards [hformula g] with x hx
    rw [hx]
    simp only [RCLike.inner_apply, Complex.ofReal_neg, starRingEnd_apply]
    ring
  have hi : Integrable (fun x => star (f x) * (V x : ℂ) * g x) μ := by
    have hh := (L2.integrable_inner (𝕜 := ℂ) f (F g)).congr heq
    simpa using hh.neg
  refine ⟨hi, ?_⟩
  have hp := hpair f (hdom ▸ hf) g (hdom ▸ hg)
  rw [L2.inner_def, integral_congr_ae heq, integral_neg] at hp
  exact hp.trans (by ring)

end SFLean.Full.W.RESID409
