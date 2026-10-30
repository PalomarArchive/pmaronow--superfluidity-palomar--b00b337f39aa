module

public import SFLean.W.HFKA02.Resolvent

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA02

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA SFLean.Full.Contrib.HFKA02
open SFLean.Full.Operators SFLean.Full.W.HFKA

variable {ι : Type} [Fintype ι] [DecidableEq ι]
attribute [local instance] formComplete

theorem lift_of_heat_bound {G : Set (Euclidean ι)}
    (P : ℝ → Space ι G →L[ℂ] Space ι G)
    (hheat : ∀ t : ℝ, 0 < t →
      P t = SFLean.Full.W.CC01.CFK.abstractHeat (formResolvent G) t)
    (g : Space ι G) (C : ℝ)
    (hbound : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖g‖^2 - (inner ℂ g (P t g)).re ≤ C*t) :
    ∃ u ∈ euclideanFormDomain ι G, scalar u = (g : EuclideanL2 ι) := by
  rcases subsingleton_or_nontrivial (Space ι G) with hs | hn
  · refine ⟨0, subset_closure (smooth_zero G), ?_⟩
    have hg : g = 0 := Subsingleton.elim _ _
    rw [hg]
    rfl
  obtain ⟨u, hu, _⟩ := OAI.HardSphere.exists_graph_lift_of_heat_bound
    (formEmbedding G) (formEmbedding_norm_le G) (formResolvent_dense G) g C (by
      intro n
      simp only [one_div]
      change (bufferTime n)⁻¹ * (‖g‖^2 - (inner ℂ g
        (SFLean.Full.W.CC01.CFK.abstractHeat (formResolvent G) (bufferTime n) g)).re) ≤ C
      rw [← hheat (bufferTime n) (bufferTime_pos n)]
      calc
        _ ≤ (bufferTime n)⁻¹ * (C * bufferTime n) :=
          mul_le_mul_of_nonneg_left
            (hbound (bufferTime n) (bufferTime_pos n) (bufferTime_le_one n))
            (inv_nonneg.mpr (bufferTime_pos n).le)
        _ = C := by field_simp [(bufferTime_pos n).ne'])
  exact ⟨u, u.property, congrArg Subtype.val hu⟩

theorem energy_of_formHeat (henergy : AbstractHeatEnergyStatement)
    {G : Set (Euclidean ι)} (P : ℝ → Space ι G →L[ℂ] Space ι G)
    (hheat : ∀ t : ℝ, 0 < t →
      P t = SFLean.Full.W.CC01.CFK.abstractHeat (formResolvent G) t) :
    (∀ g : Space ι G,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖g‖^2 - (inner ℂ g (P t g)).re ≤ C*t) ↔
      ∃ u ∈ euclideanFormDomain ι G, scalar u = (g : EuclideanL2 ι)) ∧
    (∀ u ∈ euclideanFormDomain ι G, ∀ g : Space ι G, scalar u = (g : EuclideanL2 ι) →
      Tendsto (fun t : ℝ => t⁻¹ * (‖g‖^2 - (inner ℂ g (P t g)).re))
        (𝓝[>] 0) (𝓝 (kinetic u))) := by
  have hE (u : formSubmodule G) := henergy (formSubmodule G) (Space ι G)
    (formEmbedding G) (formEmbedding_injective G) (formEmbedding_norm_le G)
    (formEmbedding_dense G) u
  constructor
  · intro g
    constructor
    · rintro ⟨C, _, hbound⟩
      exact lift_of_heat_bound P hheat g C hbound
    · rintro ⟨u, hu, he⟩
      let v : formSubmodule G := ⟨u, hu⟩
      have hv : formEmbedding G v = g := Subtype.ext he
      obtain ⟨C, hC, hb⟩ := (hE v).1
      refine ⟨C, hC, ?_⟩
      intro t ht ht1
      rw [hheat t ht]
      simpa only [hv, formResolvent] using hb t ht ht1
  · intro u hu g he
    let v : formSubmodule G := ⟨u, hu⟩
    have hv : formEmbedding G v = g := Subtype.ext he
    have hq : ‖v‖^2 - ‖formEmbedding G v‖^2 = kinetic u := by
      change ‖u‖^2 - ‖scalar u‖^2 = kinetic u
      rw [jet_norm]
      ring
    have hd := (hE v).2
    rw [hq] at hd
    simp only [hv] at hd
    apply hd.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hheat t ht]
    rfl

theorem BoundedZeroFromFreeGraphStatement_of_residuals
    (hex : KernelSemigroupExistenceStatement) (hcmp : FreeIncrementComparisonStatement)
    (hconv : InnerLaplaceConvergenceStatement) (hgen : SmoothWeakGeneratorStatement)
    (henergy : AbstractHeatEnergyStatement) : BoundedZeroFromFreeGraphStatement := by
  intro ι _ _ G hG hb hfree
  obtain ⟨P, hP⟩ := hex ι G hG hb
  have hheat := transition_eq_formHeat hex hcmp hconv hgen hG hb hfree P hP
  obtain ⟨hiff, hderiv⟩ := energy_of_formHeat henergy P hheat
  refine ⟨P, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · intro t _
    exact hP.2.2.2.2.1 t
  · intro t ht g
    simpa only [zero_mul, Real.exp_zero, one_mul] using hP.2.2.2.2.2 t ht g
  · intro g
    simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using hiff g
  · intro u hu g he
    simpa only [scalarForm_zero] using hderiv u hu g he

end SFLean.Full.W.HFKA02
