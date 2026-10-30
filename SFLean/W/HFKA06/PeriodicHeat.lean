module

public import SFLean.W.HFKA06.PeriodicCore
public import SFLean.W.HFKA06.EnergyLimit

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology BigOperators

namespace SFLean.Full.W.HFKA06

open Operators Contrib.BHYP OAI.HardSphere

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
  (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))

def formResolvent : physicalSpace (periodicFormDomain ι L G) →L[ℂ]
    physicalSpace (periodicFormDomain ι L G) :=
  letI := weightedCore_complete ι L κ hκ G
  (formEmbedding ι L κ G).comp (formEmbedding ι L κ G).adjoint

def formHeat (t : ℝ) : physicalSpace (periodicFormDomain ι L G) →L[ℂ]
    physicalSpace (periodicFormDomain ι L G) :=
  regularHeat (formResolvent ι L κ hκ G) t

theorem formResolvent_positive : (formResolvent ι L κ hκ G).IsPositive := by
  let := weightedCore_complete ι L κ hκ G
  exact isPositive_self_comp_adjoint _

theorem formResolvent_norm_le : ‖formResolvent ι L κ hκ G‖ ≤ 1 := by
  let := weightedCore_complete ι L κ hκ G
  exact self_comp_adjoint_norm_le _ (formEmbedding_norm_le ι L κ G)

theorem formResolvent_dense : DenseRange (formResolvent ι L κ hκ G) := by
  let := weightedCore_complete ι L κ hκ G
  exact denseRange_self_comp_adjoint _ (formEmbedding_dense ι L κ G)

theorem formHeat_zero : formHeat ι L κ hκ G 0 = 1 := regularHeat_zero _

theorem formHeat_add (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    formHeat ι L κ hκ G (s+t) =
      (formHeat ι L κ hκ G s).comp (formHeat ι L κ hκ G t) := regularHeat_add _ hs ht

theorem formHeat_selfAdjoint (t : ℝ) : IsSelfAdjoint (formHeat ι L κ hκ G t) := by
  rcases subsingleton_or_nontrivial (physicalSpace (periodicFormDomain ι L G)) with h | h
  · rw [Subsingleton.elim (formHeat ι L κ hκ G t) 1]
    exact Subsingleton.elim _ _
  · exact regularHeat_selfAdjoint _ _

theorem formHeat_contraction (t : ℝ) (g : physicalSpace (periodicFormDomain ι L G)) :
    ‖formHeat ι L κ hκ G t g‖ ≤ ‖g‖ := by
  rcases subsingleton_or_nontrivial (physicalSpace (periodicFormDomain ι L G)) with h | h
  · exact le_of_eq (congrArg norm (Subsingleton.elim _ _))
  · exact regularHeat_apply_contract (formResolvent_positive ι L κ hκ G)
      (formResolvent_norm_le ι L κ hκ G) _ _

theorem formHeat_clamped_continuous (g : physicalSpace (periodicFormDomain ι L G)) :
    Continuous (fun t : ℝ => formHeat ι L κ hκ G (max 0 t) g) := by
  rcases subsingleton_or_nontrivial (physicalSpace (periodicFormDomain ι L G)) with h | h
  · have he : (fun t : ℝ => formHeat ι L κ hκ G (max 0 t) g) = fun _ => g :=
      funext (fun _ => Subsingleton.elim _ _)
    rw [he]
    exact continuous_const
  · exact regularHeat_clamped_continuous (formResolvent_positive ι L κ hκ G)
      (formResolvent_norm_le ι L κ hκ G) (formResolvent_dense ι L κ hκ G) g

theorem formHeat_energy_criterion (g : physicalSpace (periodicFormDomain ι L G)) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖g‖^2 - (inner ℂ g (formHeat ι L κ hκ G t g)).re ≤ C*t) ↔
      ∃ u ∈ periodicFormDomain ι L G, scalar u = (g : PeriodicL2 ι L) := by
  let := weightedCore_complete ι L κ hκ G
  exact (regularHeat_energy_criterion_all (formEmbedding ι L κ G)
    (formEmbedding_norm_le ι L κ G) (formEmbedding_dense ι L κ G) g).trans
      (formEmbedding_range ι L κ G g)

set_option maxHeartbeats 1200000 in
theorem formHeat_energy_limit (hc : Set.InjOn scalar (periodicFormDomain ι L G))
    (u : FormJet (PeriodicL2 ι L) ι) (hu : u ∈ periodicFormDomain ι L G)
    (g : physicalSpace (periodicFormDomain ι L G)) (hg : scalar u = (g : PeriodicL2 ι L)) :
    Tendsto (fun t : ℝ => t⁻¹ * (‖g‖^2 - (inner ℂ g (formHeat ι L κ hκ G t g)).re))
      (𝓝[>] 0) (𝓝 (scalarForm (periodicLaw ι L) κ (fun _ => 0) u)) := by
  let := weightedCore_complete ι L κ hκ G
  let v : weightedCore ι L κ G :=
    ⟨jetScale (fun i => Real.sqrt (κ i)) u, u, hu, rfl⟩
  have hv : formEmbedding ι L κ G v = g := by
    apply Subtype.ext
    exact (scalar_jetScale _ u).trans hg
  have hh := regularHeat_energy_limit_all (formEmbedding ι L κ G)
    (formEmbedding_norm_le ι L κ G) (formEmbedding_dense ι L κ G)
    (formEmbedding_injective ι L κ G hc) v
  have he : ‖v‖^2 - ‖formEmbedding ι L κ G v‖^2 =
      scalarForm (periodicLaw ι L) κ (fun _ => 0) u := by
    change ‖jetScale (fun i => Real.sqrt (κ i)) u‖^2 -
      ‖scalar (jetScale (fun i => Real.sqrt (κ i)) u)‖^2 = _
    rw [scalar_jetScale]
    exact scaledJet_energy ι L κ (fun i => (hκ i).le) u
  rw [he, hv] at hh
  exact hh

end SFLean.Full.W.HFKA06
