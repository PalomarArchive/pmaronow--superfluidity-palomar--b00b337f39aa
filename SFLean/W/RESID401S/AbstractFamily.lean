module

public import SFLean.W.RESID401S.Identification
public import SFLean.W.RESID401.Restriction

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID401S
open Operators Contrib.BHYP Contrib.RESID301

theorem kernel_family_restrict {X ι : Type} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [SigmaFinite μ]
    (D E : Set (FormJet (Lp ℂ 2 μ) ι)) (hED : E ⊆ D)
    (hcarrier : physicalSpace E ≤ physicalSpace D)
    (v : FormJet (Lp ℂ 2 μ) ι → ℝ)
    (K : Defs.Paths.Duration → X → X → ℂ) (M : ℝ)
    (s : Set X) (hs : MeasurableSet s) (hfin : μ s ≠ ⊤)
    (hk : ∀ t, Measurable (Function.uncurry (K t)))
    (B : Defs.Paths.Duration → ℝ) (hB : ∀ t x y, ‖K t x y‖ ≤ B t)
    (hl : ∀ t x y, x ∉ s → K t x y = 0)
    (hr : ∀ t x y, y ∉ s → K t x y = 0)
    (hmem : ∀ t (f : physicalSpace E),
      (RESID315.supported_kernel_action_memLp μ s hs hfin
        (K t) (hk t) (B t) (hB t) (hl t) (hr t) f.val).toLp _ ∈ physicalSpace E)
    (hdom : ∀ f : physicalSpace E,
      (∃ u ∈ D, scalar u = f.val) ↔ ∃ u ∈ E, scalar u = f.val)
    (hsource : KernelEnergyStatement μ D v K M) :
    ∃ Q : ℝ → physicalSpace E →L[ℂ] physicalSpace E,
      FormEnergyFamily E v Q M ∧
      ∀ t : Defs.Paths.Duration, ∀ f : physicalSpace E,
        ∀ᵐ x ∂μ, Integrable (fun y => K t x y * f.val y) μ ∧
          (Q t.val f).val x = ∫ y, K t x y * f.val y ∂μ := by
  obtain ⟨P, hK, hP⟩ := hsource
  change FormEnergyFamily D v P M at hP
  let e := inclusionIsometry (physicalSpace E) (physicalSpace D) hcarrier
  have hinv : ∀ t, 0 ≤ t → ∀ f, P t (e f) ∈ range e := by
    intro t ht f
    by_cases ht' : 0 < t
    · exact kernel_inclusion μ s hs hfin (K ⟨t, ht'⟩) (hk _) (B _) (hB _)
        (hl _) (hr _) (physicalSpace E) (physicalSpace D) hcarrier (P t) f
        (hK t ht' (e f)) (hmem _ f)
    · have hz : t = 0 := le_antisymm (le_of_not_gt ht') ht
      subst t
      rw [hP.1]
      exact ⟨f, rfl⟩
  let Q := fun t => RESID313.compress e (P t)
  have hQ : FormEnergyFamily E v Q M :=
    RESID401.formEnergyFamily_restrict D E v v P M e hP hinv hdom
      (fun u hu f hf => ⟨u, hED hu, hf, rfl⟩)
  refine ⟨Q, hQ, ?_⟩
  intro t f
  have ha := kernel_action_identification μ s hs hfin (K t) (hk t) (B t) (hB t)
    (hl t) (hr t) (physicalSpace D) (P t.val) (e f)
    (hK t.val t.property (e f)) (hcarrier (hmem t f))
  have he : (Q t.val f).val =
      (RESID315.supported_kernel_action_memLp μ s hs hfin
        (K t) (hk t) (B t) (hB t) (hl t) (hr t) f.val).toLp _ :=
    (congrArg Subtype.val (RESID313.compress_action e (P t.val)
      (hinv t.val t.property.le) f)).trans ha
  filter_upwards [(RESID315.supported_kernel_action_memLp μ s hs hfin
      (K t) (hk t) (B t) (hB t) (hl t) (hr t) f.val).coeFn_toLp] with x hx
  exact ⟨RESID315.supported_kernel_slice_integrable μ s hs hfin
      (K t) (hk t) (B t) (hB t) (hr t) f.val x,
    (congrArg (fun g : Lp ℂ 2 μ => g x) he).trans hx⟩

end SFLean.Full.W.RESID401S
