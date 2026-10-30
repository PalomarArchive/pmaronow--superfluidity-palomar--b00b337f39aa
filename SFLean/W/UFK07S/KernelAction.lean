module

public import SFLean.W.UFK07S.Carrier
public import SFLean.Full.Contrib.UFK.PeriodicZeroLeaves

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK07S
open SFLean.Full.Contrib.BHYP SFLean.Full.Operators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Length}

theorem periodic_path_zero (κ : ι → ℝ) (t : Defs.Paths.Duration)
    (x y : Euclidean ι) (noise : ι → Defs.Paths.Noise) :
    HFKA.periodicBridgePath ι L κ t x y noise 0 = periodicProject ι L (fun i => x i) := by
  ext i
  simp [HFKA.periodicBridgePath, periodicProject, bridgePoint,
    Defs.Paths.OAIBridge.bridge_correspondence.1, OAI.HardSphere.Wiener.bridge_at_zero]

theorem periodicMass_zero_left (κ : ι → ℝ) (G : Set (Periodic ι L))
    (t : Defs.Paths.Duration) (x y : Periodic ι L) (hx : x ∉ G) :
    periodicMass ι L κ G (fun _ => 0) t x y = 0 := by
  unfold periodicMass
  apply ENNReal.tsum_eq_zero.mpr
  intro k
  have hz (noise : ι → Defs.Paths.Noise) :
      pathWeight G (fun _ => 0) t
        (HFKA.periodicBridgePath ι L κ t
          (WithLp.toLp 2 (periodicRepresentative ι L x))
          (WithLp.toLp 2 (fun i => periodicRepresentative ι L y i + L.val*(k i : ℝ))) noise) = 0 := by
    apply ite_eq_right
    intro hs
    have hh := hs 0
    rw [periodic_path_zero] at hh
    exact hx (project_representative x ▸ hh)
  simp only [show (fun noise => pathWeight G (fun _ => 0) t
    (fun s => periodicProject ι L (fun i => bridgePoint ι κ t
      (WithLp.toLp 2 (periodicRepresentative ι L x))
      (WithLp.toLp 2 (fun i => periodicRepresentative ι L y i + L.val*(k i : ℝ)))
      noise s i))) = (fun _ => 0) from funext hz,
    integral_zero, mul_zero, ENNReal.ofReal_zero]

theorem periodicKernel_zero_left (κ : ι → ℝ) (G : Set (Periodic ι L))
    (t : Defs.Paths.Duration) (x y : Periodic ι L) (hx : x ∉ G) :
    periodicKernel ι L κ G (fun _ => 0) t x y = 0 := by
  simp [periodicKernel, periodicMass_zero_left κ G t x y hx]

abbrev Space (ι : Type) [Fintype ι] [DecidableEq ι] (L : Length)
    (G : Set (Periodic ι L)) := physicalSpace (periodicFormDomain ι L G)

def kernelAction (κ : ι → ℝ) (G : Set (Periodic ι L)) (t : Defs.Paths.Duration)
    (f : PeriodicL2 ι L) (x : Periodic ι L) : ℂ :=
  ∫ y, periodicKernel ι L κ G (fun _ => 0) t x y * f y ∂periodicLaw ι L

theorem kernelAction_measurable (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (t : Defs.Paths.Duration)
    (f : PeriodicL2 ι L) : Measurable (kernelAction κ G t f) := by
  let := HFKA06.periodicLaw_finite ι L
  exact ((HFKA06.measurable_periodicKernel_zero ι L κ hκ G hG t).mul
    ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).stronglyMeasurable
      |>.integral_prod_right' |>.measurable

theorem kernelAction_memLp (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (t : Defs.Paths.Duration)
    (f : PeriodicL2 ι L) : MemLp (kernelAction κ G t f) 2 (periodicLaw ι L) := by
  let := HFKA06.periodicLaw_finite ι L
  obtain ⟨C, _, hC⟩ := HFKA06.periodicKernel_zero_uniform_bound ι L κ hκ t
  refine MemLp.of_bound (kernelAction_measurable κ hκ G hG t f).aestronglyMeasurable
    (C * ∫ y, ‖f y‖ ∂periodicLaw ι L) (ae_of_all _ fun x => ?_)
  dsimp only [kernelAction]
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le
    (((Lp.memLp f).integrable (by norm_num)).norm.const_mul C)
  exact ae_of_all _ fun y => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC G hG x y) (norm_nonneg _)

theorem kernelAction_toLp_mem (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (t : Defs.Paths.Duration)
    (f : PeriodicL2 ι L) :
    (kernelAction_memLp κ hκ G hG t f).toLp (kernelAction κ G t f) ∈ Space ι L G := by
  unfold Space
  rw [carrier_eq_supported hG]
  filter_upwards [(kernelAction_memLp κ hκ G hG t f).coeFn_toLp] with x hx
  intro hout
  rw [hx]
  simp only [kernelAction, periodicKernel_zero_left κ G t x _ hout, zero_mul, integral_zero]

theorem represented_kernel_action (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G)
    (P : ℝ → Space ι L G →L[ℂ] Space ι L G)
    (hpair : Contrib.HFKA05.KernelPairingStatement (periodicLaw ι L)
      (periodicFormDomain ι L G) (periodicKernel ι L κ G (fun _ => 0)) P)
    (t : ℝ) (ht : 0 < t) (f : Space ι L G) :
    ∀ᵐ x ∂periodicLaw ι L,
      (P t f : PeriodicL2 ι L) x = kernelAction κ G ⟨t, ht⟩ f x := by
  let := HFKA06.periodicLaw_finite ι L
  let hm := kernelAction_memLp κ hκ G hG ⟨t, ht⟩ (f : PeriodicL2 ι L)
  let v : Space ι L G :=
    ⟨hm.toLp (kernelAction κ G ⟨t, ht⟩ f), kernelAction_toLp_mem κ hκ G hG _ f⟩
  have he : v = P t f := by
    apply ext_inner_left ℂ
    intro g
    change inner ℂ (g : PeriodicL2 ι L) (v : PeriodicL2 ι L) = _
    rw [L2.inner_def, (hpair t ht f g).2, integral_prod _ (hpair t ht f g).1]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    change inner ℂ ((g : PeriodicL2 ι L) x) (hm.toLp _ x) = _
    rw [hx, RCLike.inner_apply, starRingEnd_apply]
    dsimp only [kernelAction]
    rw [mul_comm, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by simp only [kernelPair]; ring
  have hc := hm.coeFn_toLp
  change (v : PeriodicL2 ι L) =ᵐ[periodicLaw ι L] _ at hc
  rwa [he] at hc

end SFLean.Full.W.UFK07S
