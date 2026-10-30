module

public import SFLean.Full.Contrib.RESID301.Energy
public import SFLean.W.RESID313.Restriction

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace SFLean.Full.W.RESID401
open Operators Contrib.RESID301

variable {H K ι κ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Fintype ι] [Fintype κ]

/-- The domain and energy portions of the small-time characterization pass
through an isometric inclusion when diagonal correlations and form values agree. -/
theorem energy_characterization_inherit
    (D : Set (FormJet H ι)) (E : Set (FormJet K κ))
    (q : FormJet H ι → ℝ) (v : FormJet K κ → ℝ)
    (P : ℝ → physicalSpace D →L[ℂ] physicalSpace D)
    (Q : ℝ → physicalSpace E →L[ℂ] physicalSpace E) (M : ℝ)
    (e : physicalSpace E →ₗᵢ[ℂ] physicalSpace D)
    (hP : FormEnergyFamily D q P M)
    (hpair : ∀ t, 0 < t → ∀ g, inner ℂ (e g) (P t (e g)) = inner ℂ g (Q t g))
    (hdom : ∀ g : physicalSpace E,
      (∃ u ∈ D, scalar u = (e g : H)) ↔ ∃ u ∈ E, scalar u = (g : K))
    (hvalue : ∀ u ∈ E, ∀ g : physicalSpace E, scalar u = (g : K) →
      ∃ w ∈ D, scalar w = (e g : H) ∧ q w = v u) :
    (∀ g : physicalSpace E,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖g‖^2 - Real.exp (-M*t) * (inner ℂ g (Q t g)).re ≤ C*t) ↔
      ∃ u ∈ E, scalar u = (g : K)) ∧
    (∀ u ∈ E, ∀ g : physicalSpace E, scalar u = (g : K) →
      Tendsto (fun t : ℝ => t⁻¹ * (‖g‖^2 - (inner ℂ g (Q t g)).re))
        (𝓝[>] 0) (𝓝 (v u))) := by
  constructor
  · intro g
    have heq : ∀ t, 0 < t →
        ‖e g‖^2 - Real.exp (-M*t) * (inner ℂ (e g) (P t (e g))).re =
        ‖g‖^2 - Real.exp (-M*t) * (inner ℂ g (Q t g)).re := by
      intro t ht
      rw [e.norm_map, hpair t ht g]
    have hc :
        (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
          ‖g‖^2 - Real.exp (-M*t) * (inner ℂ g (Q t g)).re ≤ C*t) ↔
        (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
          ‖e g‖^2 - Real.exp (-M*t) * (inner ℂ (e g) (P t (e g))).re ≤ C*t) := by
      constructor <;> rintro ⟨C, hC, h⟩ <;> refine ⟨C, hC, ?_⟩
      · intro t ht ht1
        rw [heq t ht]
        exact h t ht ht1
      · intro t ht ht1
        rw [← heq t ht]
        exact h t ht ht1
    exact hc.trans ((hP.2.2.2.2.2.1 (e g)).trans (hdom g))
  · intro u hu g hs
    obtain ⟨w, hw, hws, hq⟩ := hvalue u hu g hs
    rw [← hq]
    apply (hP.2.2.2.2.2.2 w hw (e g) hws).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [e.norm_map, hpair t ht g]

/-- Once the restricted operators have the semigroup laws, the labelled form
characterization supplies both remaining energy-family clauses. -/
theorem formEnergyFamily_inherit
    (D : Set (FormJet H ι)) (E : Set (FormJet K κ))
    (q : FormJet H ι → ℝ) (v : FormJet K κ → ℝ)
    (P : ℝ → physicalSpace D →L[ℂ] physicalSpace D)
    (Q : ℝ → physicalSpace E →L[ℂ] physicalSpace E) (M : ℝ)
    (e : physicalSpace E →ₗᵢ[ℂ] physicalSpace D)
    (hP : FormEnergyFamily D q P M)
    (hpair : ∀ t, 0 < t → ∀ g, inner ℂ (e g) (P t (e g)) = inner ℂ g (Q t g))
    (hdom : ∀ g : physicalSpace E,
      (∃ u ∈ D, scalar u = (e g : H)) ↔ ∃ u ∈ E, scalar u = (g : K))
    (hvalue : ∀ u ∈ E, ∀ g : physicalSpace E, scalar u = (g : K) →
      ∃ w ∈ D, scalar w = (e g : H) ∧ q w = v u)
    (hzero : Q 0 = 1)
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → Q (s+t) = (Q s).comp (Q t))
    (hcont : ∀ g, Continuous (fun t : ℝ => Q (max 0 t) g))
    (hself : ∀ t, 0 ≤ t → IsSelfAdjoint (Q t))
    (hbound : ∀ t, 0 ≤ t → ∀ g, ‖Q t g‖ ≤ Real.exp (M*t) * ‖g‖) :
    FormEnergyFamily E v Q M := by
  obtain ⟨hd, hv⟩ := energy_characterization_inherit D E q v P Q M e hP hpair hdom hvalue
  exact ⟨hzero, hadd, hcont, hself, hbound, hd, hv⟩

/-- Restrict a form energy family to an invariant isometric subspace. The
only form-specific inputs are the domain and energy dictionaries. -/
theorem formEnergyFamily_restrict
    (D : Set (FormJet H ι)) (E : Set (FormJet K κ))
    (q : FormJet H ι → ℝ) (v : FormJet K κ → ℝ)
    (P : ℝ → physicalSpace D →L[ℂ] physicalSpace D) (M : ℝ)
    (e : physicalSpace E →ₗᵢ[ℂ] physicalSpace D)
    (hP : FormEnergyFamily D q P M)
    (hinv : ∀ t, 0 ≤ t → ∀ g, P t (e g) ∈ Set.range e)
    (hdom : ∀ g : physicalSpace E,
      (∃ u ∈ D, scalar u = (e g : H)) ↔ ∃ u ∈ E, scalar u = (g : K))
    (hvalue : ∀ u ∈ E, ∀ g : physicalSpace E, scalar u = (g : K) →
      ∃ w ∈ D, scalar w = (e g : H) ∧ q w = v u) :
    FormEnergyFamily E v (fun t => RESID313.compress e (P t)) M := by
  let Q := fun t => RESID313.compress e (P t)
  have ha (t : ℝ) (ht : 0 ≤ t) (f : physicalSpace E) :
      e (Q t f) = P t (e f) := RESID313.compress_action e (P t) (hinv t ht) f
  have hi (t : ℝ) (ht : 0 ≤ t) (f g : physicalSpace E) :
      inner ℂ g (Q t f) = inner ℂ (e g) (P t (e f)) := by
    rw [← ha t ht f, e.inner_map_map]
  apply formEnergyFamily_inherit D E q v P Q M e hP
    (fun t ht g => (hi t ht.le g g).symm) hdom hvalue
  · apply ContinuousLinearMap.ext
    intro f
    change e.toContinuousLinearMap.adjoint (P 0 (e f)) = f
    rw [hP.1]
    exact congrArg (fun A : physicalSpace E →L[ℂ] physicalSpace E => A f) e.adjoint_comp_self
  · intro s t hs ht
    apply ContinuousLinearMap.ext
    intro f
    apply e.injective
    rw [ContinuousLinearMap.comp_apply, ha (s+t) (add_nonneg hs ht), ha s hs,
      ha t ht, hP.2.1 s t hs ht]
    rfl
  · intro f
    exact e.toContinuousLinearMap.adjoint.continuous.comp (hP.2.2.1 (e f))
  · intro t ht
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro f g
    change inner ℂ (Q t f) g = inner ℂ f (Q t g)
    rw [← e.inner_map_map (Q t f) g, ha t ht]
    exact ((hP.2.2.2.1 t ht).isSymmetric (e f) (e g)).trans (hi t ht g f).symm
  · intro t ht f
    rw [← e.norm_map (Q t f), ha t ht]
    simpa only [e.norm_map] using hP.2.2.2.2.1 t ht (e f)

end SFLean.Full.W.RESID401
