module

public import SFLean.W.SDX039.InvariantHeatRestriction

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.RESID322

open SFLean.Full.Thermal.Sandwich

variable {E H I J : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem symmetric_adjoint_intertwines (i : H →ₗᵢ[ℂ] E)
    (F : H →L[ℂ] H) (T : E →L[ℂ] E)
    (hF : F.IsSymmetric) (hT : T.IsSymmetric)
    (hi : ∀ f, T (i f) = i (F f)) (g : E) :
    i.toContinuousLinearMap.adjoint (T g) = F (i.toContinuousLinearMap.adjoint g) := by
  apply ext_inner_left ℂ
  intro f
  calc
    _ = inner ℂ (i f) (T g) :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = inner ℂ (T (i f)) g := (hT (i f) g).symm
    _ = inner ℂ (i (F f)) g := by rw [hi]
    _ = inner ℂ (F f) (i.toContinuousLinearMap.adjoint g) :=
      (ContinuousLinearMap.adjoint_inner_right i.toContinuousLinearMap (F f) g).symm
    _ = _ := hF f _

theorem symmetric_projection_intertwines (i : H →ₗᵢ[ℂ] E)
    (F : H →L[ℂ] H) (T : E →L[ℂ] E)
    (hF : F.IsSymmetric) (hT : T.IsSymmetric)
    (hi : ∀ f, T (i f) = i (F f)) (g : E) :
    T ((i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint) g) =
      (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint) (T g) := by
  change T (i (i.toContinuousLinearMap.adjoint g)) =
    i (i.toContinuousLinearMap.adjoint (T g))
  rw [hi, symmetric_adjoint_intertwines i F T hF hT hi]

theorem perturbed_form_restriction
    (K L : Hamiltonian H I) (B C : Hamiltonian E J)
    (i : H →ₗᵢ[ℂ] E) (F : H →L[ℂ] H) (T : E →L[ℂ] E)
    (hR : FormRestriction K B i)
    (hL : formDomain L = formDomain K)
    (hC : formDomain C = formDomain B)
    (hpL : ∀ f ∈ formDomain K, ∀ g ∈ formDomain K,
      formPair L f g = formPair K f g - inner ℂ f (F g))
    (hpC : ∀ f ∈ formDomain B, ∀ g ∈ formDomain B,
      formPair C f g = formPair B f g - inner ℂ f (T g))
    (hi : ∀ f, T (i f) = i (F f)) : FormRestriction L C i := by
  refine ⟨fun f => ?_, ?_⟩
  · rw [hL, hC]
    exact hR.1 f
  · intro f hf g hg
    have hfK : f ∈ formDomain K := hL ▸ hf
    have hgK : g ∈ formDomain K := hL ▸ hg
    rw [hpL f hfK g hgK, hpC (i f) ((hR.1 f).mp hfK)
      (i g) ((hR.1 g).mp hgK), hR.2 f hfK g hgK, hi,
      i.inner_map_map]

theorem perturbed_projection_commutation
    (B C : Hamiltonian E J) (P T : E →L[ℂ] E)
    (hP : FormProjectionCommutation B P)
    (hC : formDomain C = formDomain B)
    (hpC : ∀ f ∈ formDomain B, ∀ g ∈ formDomain B,
      formPair C f g = formPair B f g - inner ℂ f (T g))
    (hPT : ∀ g, T (P g) = P (T g)) : FormProjectionCommutation C P := by
  refine ⟨hP.1, hP.2.1, ?_, ?_⟩
  · intro f hf
    rw [hC] at hf ⊢
    exact hP.2.2.1 f hf
  · intro f hf g hg
    have hfB : f ∈ formDomain B := hC ▸ hf
    have hgB : g ∈ formDomain B := hC ▸ hg
    rw [hpC (P f) (hP.2.2.1 f hfB) g hgB,
      hpC f hfB (P g) (hP.2.2.1 g hgB), hP.2.2.2 f hfB g hgB]
    congr 1
    exact (hP.1 f (T g)).trans (congrArg (inner ℂ f) (hPT g).symm)

theorem perturbed_heat_restriction
    (K L : Hamiltonian H I) (B C : Hamiltonian E J)
    (i : H →ₗᵢ[ℂ] E) (F : H →L[ℂ] H) (T : E →L[ℂ] E)
    (hR : FormRestriction K B i)
    (hP : FormProjectionCommutation B
      (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint))
    (hL : formDomain L = formDomain K)
    (hC : formDomain C = formDomain B)
    (hpL : ∀ f ∈ formDomain K, ∀ g ∈ formDomain K,
      formPair L f g = formPair K f g - inner ℂ f (F g))
    (hpC : ∀ f ∈ formDomain B, ∀ g ∈ formDomain B,
      formPair C f g = formPair B f g - inner ℂ f (T g))
    (hF : F.IsSymmetric) (hT : T.IsSymmetric)
    (hi : ∀ f, T (i f) = i (F f))
    (hregL : HeatRegular L) (hregC : HeatRegular C)
    (t : ℝ) (ht : 0 ≤ t) (f : H) :
    heat C t (i f) = i (heat L t f) := by
  have hr := perturbed_form_restriction K L B C i F T hR hL hC hpL hpC hi
  have hp := perturbed_projection_commutation B C _ T hP hC hpC
    (symmetric_projection_intertwines i F T hF hT hi)
  exact DFunLike.congr_fun
    (SDX039.InvariantHeatRestrictionStatement_holds L C i hregL hregC hr hp t ht) f

end SFLean.Full.W.RESID322
