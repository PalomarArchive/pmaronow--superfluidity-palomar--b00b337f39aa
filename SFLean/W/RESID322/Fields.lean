module

public import SFLean.Full.Contrib.RESID322.SectorFK
public import SFLean.W.SDX005.Normalization
public import SFLean.W.AMM24.FieldOperator
public import SFLean.W.AMM21.Perturbation

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ENNReal

namespace SFLean.Full.W.RESID322

open SFLean.Full.Contrib.AMM SFLean.Full.Contrib.AMM24
open SFLean.Full.Contrib.RESID322
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (R3 Start)

theorem sectorPotential_measurable (a : Application) (W : R3 → ℝ)
    (hW : Measurable W) : Measurable (sectorPotential a W) := by
  exact Finset.measurable_sum _ fun i _ => hW.comp (measurable_pi_apply i)

theorem sectorPotential_bound (a : Application) (W : R3 → ℝ)
    (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1) (X : Start a.q.N) :
    |sectorPotential a W X| ≤ (a.q.N : ℝ) := by
  unfold sectorPotential
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => (hW (X i)).1)]
  calc
    _ ≤ ∑ _ : Fin a.q.N, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => (hW (X i)).2
    _ = _ := by simp

theorem potentialMemLp (a : Application) (W : R3 → ℝ)
    (hW : SFLean.Full.Thermal.Slab.boundedField
      (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    MemLp (fun X => (sectorPotential a W X : ℂ)) ∞ (sectorLaw a σ) := by
  apply memLp_top_of_bound
    (Complex.measurable_ofReal.comp (sectorPotential_measurable a W hW.1)).aestronglyMeasurable
    (a.q.N : ℝ)
  exact Filter.Eventually.of_forall fun X => by
    simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using
      sectorPotential_bound a W hW.2.1 X

def sectorMultiplier (a : Application) (W : R3 → ℝ)
    (hW : SFLean.Full.Thermal.Slab.boundedField
      (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    SectorSpace a.pathJob.geometry σ →L[ℂ] SectorSpace a.pathJob.geometry σ :=
  SDX005.l2Multiplier (sectorLaw a σ) (fun X => (sectorPotential a W X : ℂ))
    (potentialMemLp a W hW σ)

def labelledMultiplier (a : Application) (W : R3 → ℝ)
    (hW : SFLean.Full.Thermal.Slab.boundedField
      (SFLean.Full.Contrib.SUPT.native a.q).geometry W) :
    ColoredLabelled a.pathJob.geometry →L[ℂ] ColoredLabelled a.pathJob.geometry :=
  SDX005.diagonalMultiplier a.pathJob.geometry (fun X => (sectorPotential a W X : ℂ))
    (potentialMemLp a W hW)

theorem sectorMultiplier_formula (a : Application) (W : R3 → ℝ)
    (hW : SFLean.Full.Thermal.Slab.boundedField
      (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    SectorFieldFormula a W σ (sectorMultiplier a W hW σ) := by
  exact SDX005.l2Multiplier_formula _ _ _

theorem sectorMultiplier_symmetric (a : Application) (W : R3 → ℝ)
    (hW : SFLean.Full.Thermal.Slab.boundedField
      (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    (sectorMultiplier a W hW σ).IsSymmetric := by
  intro f g
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sectorMultiplier_formula a W hW σ f,
    sectorMultiplier_formula a W hW σ g] with X hf hg
  change inner ℂ ((sectorMultiplier a W hW σ f) X) (g X) =
    inner ℂ (f X) ((sectorMultiplier a W hW σ g) X)
  rw [hf, hg]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem labelledMultiplier_symmetric (a : Application) (W : R3 → ℝ)
    (hW : SFLean.Full.Thermal.Slab.boundedField
      (SFLean.Full.Contrib.SUPT.native a.q).geometry W) :
    (labelledMultiplier a W hW).IsSymmetric := by
  intro f g
  simp only [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun σ _ => sectorMultiplier_symmetric a W hW σ (f σ) (g σ)

theorem field_intertwines (a : Application)
    (hW : SFLean.Full.Thermal.Slab.boundedField
      (SFLean.Full.Contrib.SUPT.native a.q).geometry (field a))
    (M : ColorMaps a) (hM : MapsLinked a M)
    (G : Colored a →L[ℂ] Colored a) (hG : GradientLinked a G) (f : Colored a) :
    labelledMultiplier a (field a) hW (colorInclusion a f) =
      colorInclusion a (fieldOperator M.A G
        (SFLean.Full.Thermal.Slab.delta (SFLean.Full.Contrib.SUPT.native a.q)) f) := by
  apply PiLp.ext
  intro σ
  apply Lp.ext
  filter_upwards [sectorMultiplier_formula a (field a) hW σ (colorInclusion a f σ),
    AMM24.fieldOperator_formula a M hM G hG f σ] with X h₁ h₂
  exact h₁.trans h₂.symm

theorem sector_spectra_exist (a : Application) (W : R3 → ℝ)
    (hW : SFLean.Full.Thermal.Slab.boundedField
      (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (D : SFLean.Full.Fix2.SAND.SectorData (d := 3) a.pathJob.geometry)
    (hD : SFLean.Full.Fix2.SAND.PathDirichletLinked a.pathJob D.K) :
    ∃ H : ∀ σ, Hamiltonian (SectorSpace a.pathJob.geometry σ) (D.index σ),
      (∀ σ, HeatRegular (H σ)) ∧
      (∀ σ, formDomain (H σ) = formDomain (D.K σ)) ∧
      ∀ σ, ∀ f ∈ formDomain (D.K σ), ∀ g ∈ formDomain (D.K σ),
        formPair (H σ) f g = formPair (D.K σ) f g -
          inner ℂ f (sectorMultiplier a W hW σ g) := by
  have hex := fun σ => AMM21.bounded_symmetric_spectrum (D.K σ) (hD.1 σ)
    (sectorMultiplier a W hW σ) (sectorMultiplier_symmetric a W hW σ)
  choose H hreg hdom hpair using hex
  exact ⟨H, hreg, hdom, hpair⟩

end SFLean.Full.W.RESID322
