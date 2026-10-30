module

public import SFLean.W.UFK02S.KernelBounds
public import SFLean.Full.Contrib.HFKA05.Nodes

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK02S

open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem action_memLp {G : Set (Euclidean ι)} (hG : IsOpen G)
    (hb : Bornology.IsBounded G) (β : Duration) (f : HFKA02.Space ι G) :
    MemLp (fun x => ∫ y, zeroKernel G β x y * (f : EuclideanL2 ι) y ∂euclideanLaw ι)
      2 (euclideanLaw ι) := by
  let : SigmaFinite (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  have hm : StronglyMeasurable (fun z : Euclidean ι × Euclidean ι =>
      zeroKernel G β z.1 z.2 * (f : EuclideanL2 ι) z.2) :=
    ((HFKA03.zeroKernel_measurable hG β).mul
      ((Lp.stronglyMeasurable (f : EuclideanL2 ι)).measurable.comp
        measurable_snd)).stronglyMeasurable
  apply supported_memLp hG hb _ hm.integral_prod_right'.aestronglyMeasurable
    (kernelBound ι β * ∫ y, ‖(f : EuclideanL2 ι) y‖ ∂euclideanLaw ι)
  · intro x
    calc
      _ ≤ ∫ y, kernelBound ι β * ‖(f : EuclideanL2 ι) y‖ ∂euclideanLaw ι :=
        norm_integral_le_of_norm_le ((space_integrable hG hb f).norm.const_mul _)
          (Eventually.of_forall fun y => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (kernel_norm_le_bound hG β x y) (norm_nonneg _))
      _ = _ := integral_const_mul _ _
  · intro x hx
    simp only [zeroKernel_zero_left G β x _ hx, zero_mul, integral_zero]

theorem action_mem_space {G : Set (Euclidean ι)} (hG : IsOpen G)
    (hb : Bornology.IsBounded G) (β : Duration) (f : HFKA02.Space ι G) :
    (action_memLp hG hb β f).toLp _ ∈ HFKA02.Space ι G := by
  apply (HFKA02.space_eq_supported hG).ge
  filter_upwards [(action_memLp hG hb β f).coeFn_toLp] with x hx
  intro hout
  rw [hx]
  simp only [zeroKernel_zero_left G β x _ hout, zero_mul, integral_zero]

def action {G : Set (Euclidean ι)} (hG : IsOpen G) (hb : Bornology.IsBounded G)
    (β : Duration) (f : HFKA02.Space ι G) : HFKA02.Space ι G :=
  ⟨(action_memLp hG hb β f).toLp _, action_mem_space hG hb β f⟩

theorem action_ae {G : Set (Euclidean ι)} (hG : IsOpen G)
    (hb : Bornology.IsBounded G) (β : Duration) (f : HFKA02.Space ι G) :
    ∀ᵐ x ∂euclideanLaw ι, (action hG hb β f : EuclideanL2 ι) x =
      ∫ y, zeroKernel G β x y * (f : EuclideanL2 ι) y ∂euclideanLaw ι :=
  (action_memLp hG hb β f).coeFn_toLp

theorem action_pairing {G : Set (Euclidean ι)} (hG : IsOpen G)
    (hb : Bornology.IsBounded G) (β : Duration) (f g : HFKA02.Space ι G) :
    inner ℂ g (action hG hb β f) =
      ∫ z, kernelPair (euclideanLaw ι) (zeroKernel G β) f g z
        ∂((euclideanLaw ι).prod (euclideanLaw ι)) := by
  let : SigmaFinite (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  change inner ℂ (g : EuclideanL2 ι) (action hG hb β f : EuclideanL2 ι) = _
  rw [L2.inner_def]
  calc
    _ = ∫ x, star ((g : EuclideanL2 ι) x) *
        (∫ y, zeroKernel G β x y * (f : EuclideanL2 ι) y ∂euclideanLaw ι)
        ∂euclideanLaw ι := by
      apply integral_congr_ae
      filter_upwards [action_ae hG hb β f] with x hx
      simp only [hx, RCLike.inner_apply, starRingEnd_apply]
      ring
    _ = ∫ x, ∫ y, star ((g : EuclideanL2 ι) x) * zeroKernel G β x y *
        (f : EuclideanL2 ι) y ∂euclideanLaw ι ∂euclideanLaw ι := by
      simp_rw [← integral_const_mul, mul_assoc]
    _ = _ := (integral_prod _ (kernel_pairing_integrable hG hb β f g)).symm

theorem pairing_action_ae {G : Set (Euclidean ι)} (hG : IsOpen G)
    (hb : Bornology.IsBounded G)
    (P : ℝ → HFKA02.Space ι G →L[ℂ] HFKA02.Space ι G)
    (hp : SFLean.Full.Contrib.HFKA05.KernelPairingStatement (euclideanLaw ι)
      (euclideanFormDomain ι G) (euclideanKernel ι (fun _ => 1) G (fun _ => 0)) P)
    (t : ℝ) (ht : 0 < t) (f : HFKA02.Space ι G) :
    ∀ᵐ x ∂euclideanLaw ι, (P t f : EuclideanL2 ι) x =
      ∫ y, zeroKernel G ⟨t, ht⟩ x y * (f : EuclideanL2 ι) y ∂euclideanLaw ι := by
  have he : P t f = action hG hb ⟨t, ht⟩ f := by
    apply ext_inner_left ℂ
    intro g
    exact (hp t ht f g).2.trans (action_pairing hG hb ⟨t, ht⟩ f g).symm
  rw [he]
  exact action_ae hG hb ⟨t, ht⟩ f

end SFLean.Full.W.UFK02S
