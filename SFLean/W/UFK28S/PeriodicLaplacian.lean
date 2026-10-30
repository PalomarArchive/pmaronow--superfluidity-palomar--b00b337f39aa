module

public import SFLean.W.UFK28S.PeriodicGreen

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff

namespace SFLean.Full.W.UFK28S

open Operators Contrib.BHYP HFKA06

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Length)

def derivativeLp (f : Periodic ι L → ℂ)
    (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z))) (i : ι) :
    PeriodicL2 ι L :=
  (periodic_smooth_memLp ι L (periodicDerivative_smooth ι L hf i)).toLp
    (periodicDerivative ι L f i)

def laplacianLp (κ : ι → ℝ) (f : Periodic ι L → ℂ)
    (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z))) : PeriodicL2 ι L :=
  -∑ i, (κ i : ℂ) • derivativeLp ι L (periodicDerivative ι L f i)
    (periodicDerivative_smooth ι L hf i) i

theorem laplacianLp_green (κ : ι → ℝ) (f : Periodic ι L → ℂ)
    (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z)))
    (G : Set (Periodic ι L)) (u : FormJet (PeriodicL2 ι L) ι)
    (hu : u ∈ periodicFormDomain ι L G) :
    inner ℂ (laplacianLp ι L κ f hf) (scalar u) =
      ∑ i, (κ i : ℂ) * inner ℂ (derivativeLp ι L f hf i) (gradient u i) := by
  rw [laplacianLp, inner_neg_left, sum_inner, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi := periodic_weak_derivative ι L (periodicDerivative_smooth ι L hf i) i
    (periodic_smooth_memLp ι L (periodicDerivative_smooth ι L hf i))
    (periodic_smooth_memLp ι L
      (periodicDerivative_smooth ι L (periodicDerivative_smooth ι L hf i) i)) G u hu
  change inner ℂ (derivativeLp ι L (periodicDerivative ι L f i)
      (periodicDerivative_smooth ι L hf i) i) (scalar u) +
    inner ℂ (derivativeLp ι L f hf i) (gradient u i) = 0 at hi
  rw [inner_smul_left, Complex.conj_ofReal]
  linear_combination -(κ i : ℂ) * hi

omit [DecidableEq ι] in
theorem scaledJet_inner (κ : ι → ℝ) (hκ : ∀ i, 0 ≤ κ i)
    (v u : FormJet (PeriodicL2 ι L) ι) :
    inner ℂ (jetScale (fun i => Real.sqrt (κ i)) v)
        (jetScale (fun i => Real.sqrt (κ i)) u) =
      inner ℂ (scalar v) (scalar u) +
        ∑ i, (κ i : ℂ) * inner ℂ (gradient v i) (gradient u i) := by
  rw [PiLp.inner_apply, Fintype.sum_option]
  simp only [jetScale_apply, Option.elim_none, one_smul, Option.elim_some,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (hκ i)]
  rfl

theorem scaledSmooth_green (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (f : Periodic ι L → ℂ)
    (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z)))
    (hfm : MemLp f 2 (periodicLaw ι L))
    (hfd : ∀ i, MemLp (periodicDerivative ι L f i) 2 (periodicLaw ι L))
    (v u : weightedCore ι L κ G)
    (hv : (v : FormJet (PeriodicL2 ι L) ι) =
      jetScale (fun i => Real.sqrt (κ i))
        (makeJet (hfm.toLp f) (fun i => (hfd i).toLp (periodicDerivative ι L f i)))) :
    inner ℂ (laplacianLp ι L κ f hf)
        ((formEmbedding ι L κ G u : physicalSpace (periodicFormDomain ι L G)) :
          PeriodicL2 ι L) =
      inner ℂ v u - inner ℂ (formEmbedding ι L κ G v) (formEmbedding ι L κ G u) := by
  obtain ⟨w, hw, he⟩ := u.property
  change jetScale (fun i => Real.sqrt (κ i)) w =
    (u : FormJet (PeriodicL2 ι L) ι) at he
  have hscalarU : ((formEmbedding ι L κ G u :
        physicalSpace (periodicFormDomain ι L G)) : PeriodicL2 ι L) = scalar w := by
    change scalar (u : FormJet (PeriodicL2 ι L) ι) = scalar w
    rw [← he, scalar_jetScale]
  have hscalarV : ((formEmbedding ι L κ G v :
        physicalSpace (periodicFormDomain ι L G)) : PeriodicL2 ι L) = hfm.toLp f := by
    change scalar (v : FormJet (PeriodicL2 ι L) ι) = hfm.toLp f
    rw [hv, scalar_jetScale]
    rfl
  rw [hscalarU, laplacianLp_green ι L κ f hf G w hw]
  have hip : inner ℂ v u = inner ℂ (hfm.toLp f) (scalar w) +
      ∑ i, (κ i : ℂ) * inner ℂ (derivativeLp ι L f hf i) (gradient w i) := by
    change inner ℂ (v : FormJet (PeriodicL2 ι L) ι)
      (u : FormJet (PeriodicL2 ι L) ι) = _
    rw [hv, ← he, scaledJet_inner ι L κ (fun i => (hκ i).le)]
    rfl
  have hip' : inner ℂ (formEmbedding ι L κ G v) (formEmbedding ι L κ G u) =
      inner ℂ (hfm.toLp f) (scalar w) := by
    change inner ℂ ((formEmbedding ι L κ G v :
      physicalSpace (periodicFormDomain ι L G)) : PeriodicL2 ι L)
      ((formEmbedding ι L κ G u :
        physicalSpace (periodicFormDomain ι L G)) : PeriodicL2 ι L) = _
    rw [hscalarV, hscalarU]
  rw [hip, hip']
  exact (add_sub_cancel_left _ _).symm

end SFLean.Full.W.UFK28S
