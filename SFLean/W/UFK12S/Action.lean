module

public import SFLean.Full.Contrib.UFK12S.ActionNodes
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK12S
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.UFK12S SFLean.Full.Defs.Paths

theorem kernelAction_ae_of_pairing {X : Type} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {ι : Type} [Fintype ι]
    (D : Set (Operators.FormJet (Lp ℂ 2 μ) ι))
    (K : Duration → X → X → ℂ)
    (P : ℝ → Operators.physicalSpace D →L[ℂ] Operators.physicalSpace D)
    (hpair : SFLean.Full.Contrib.HFKA05.KernelPairingStatement μ D K P)
    (t : Duration) (f : Operators.physicalSpace D)
    (hf : MemLp (fun x => ∫ y, K t x y * (f : Lp ℂ 2 μ) y ∂μ) 2 μ)
    (hmem : hf.toLp _ ∈ Operators.physicalSpace D) :
    (fun x => (P t.val f : Lp ℂ 2 μ) x) =ᵐ[μ]
      fun x => ∫ y, K t x y * (f : Lp ℂ 2 μ) y ∂μ := by
  let A : Operators.physicalSpace D := ⟨hf.toLp _, hmem⟩
  have he : P t.val f = A := by
    apply ext_inner_left ℂ
    intro g
    rw [(hpair t.val t.property f g).2]
    change (∫ z, kernelPair μ (K t) f g z ∂μ.prod μ) =
      inner ℂ (g : Lp ℂ 2 μ) (hf.toLp _)
    rw [L2.inner_def, integral_prod _ (hpair t.val t.property f g).1]
    symm
    calc
      _ = ∫ x, star ((g : Lp ℂ 2 μ) x) *
          (∫ y, K t x y * (f : Lp ℂ 2 μ) y ∂μ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hf.coeFn_toLp] with x hx
        simp only [hx, RCLike.inner_apply, starRingEnd_apply]
        ring
      _ = _ := by
        simp only [← integral_const_mul, kernelPair, mul_assoc]
  rw [he]
  exact hf.coeFn_toLp

theorem euclideanAction_ae (hact : EuclideanFieldActionCarrierStatement)
    {ι : Type} [Fintype ι] [DecidableEq ι] (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) (hG : IsOpen G) (hzero : SFLean.Full.Contrib.HFKA.euclideanZeroEnergy ι κ G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ x, |V x| ≤ M)
    (P : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ]
      Operators.physicalSpace (euclideanFormDomain ι G))
    (hpair : SFLean.Full.Contrib.HFKA05.KernelPairingStatement (euclideanLaw ι)
      (euclideanFormDomain ι G) (euclideanKernel ι κ G V) P)
    (t : Duration) (f : Operators.physicalSpace (euclideanFormDomain ι G)) :
    (fun x => (P t.val f : EuclideanL2 ι) x) =ᵐ[euclideanLaw ι]
      fun x => ∫ y, euclideanKernel ι κ G V t x y * (f : EuclideanL2 ι) y
        ∂euclideanLaw ι := by
  let : SigmaFinite (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  obtain ⟨_, hf, hmem⟩ := hact ι κ hκ G hG hzero V hV M hM hbound t f
  exact kernelAction_ae_of_pairing (euclideanLaw ι) (euclideanFormDomain ι G)
    (euclideanKernel ι κ G V) P hpair t f hf hmem

end SFLean.Full.W.UFK12S
