module

public import SFLean.Full.Defs.Operators.Spectral
public import Mathlib.Algebra.Order.GroupWithZero.OrderIso
public import Mathlib.Order.Hom.WithTopBot
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set

namespace SFLean.Full.W.LTX007

open SFLean.Full.Operators

/-- Positive multiplication preserves all extended-real infima and suprema. -/
def positiveMulIso (c : ℝ) (hc : 0 < c) : EReal ≃o EReal :=
  (OrderIso.mulLeft₀ c hc).withTopCongr.withBotCongr

theorem positiveMulIso_apply (c : ℝ) (hc : 0 < c) (x : EReal) :
    positiveMulIso c hc x = (c : EReal) * x := by
  cases x using EReal.rec with
  | bot => exact (EReal.coe_mul_bot_of_pos hc).symm
  | coe x => rfl
  | top => exact (EReal.coe_mul_top_of_pos hc).symm

section Transport

variable {J₁ J₂ H₁ H₂ : Type*}
  [NormedAddCommGroup J₁] [NormedSpace ℂ J₁]
  [NormedAddCommGroup J₂] [NormedSpace ℂ J₂]
  [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]

theorem levelSup_map (T : J₁ →ₗ[ℂ] J₂) (s₁ : J₁ → H₁) (s₂ : J₂ → H₂)
    (q₁ : J₁ → ℝ) (q₂ : J₂ → ℝ) (F : EReal ≃o EReal) (E : Submodule ℂ J₁)
    (hnorm : ∀ u ∈ E, ‖s₂ (T u)‖ = ‖s₁ u‖)
    (hform : ∀ u ∈ E, F (q₁ u : EReal) = (q₂ (T u) : EReal)) :
    levelSup s₂ q₂ (E.map T) = F (levelSup s₁ q₁ E) := by
  unfold levelSup
  rw [F.map_sSup, ← sSup_image]
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨v, ⟨u, hu, rfl⟩, hn, rfl⟩
    exact ⟨(q₁ u : EReal), ⟨u, hu, (hnorm u hu).symm.trans hn, rfl⟩, hform u hu⟩
  · rintro ⟨r, ⟨u, hu, hn, rfl⟩, rfl⟩
    exact ⟨T u, ⟨u, hu, rfl⟩, (hnorm u hu).trans hn, hform u hu⟩

/-- A linear injection covering the second domain transports every trial subspace. -/
theorem minmax_linear_transport (T : J₁ →ₗ[ℂ] J₂) (hinj : Function.Injective T)
    (s₁ : J₁ → H₁) (s₂ : J₂ → H₂) (D₁ : Set J₁) (D₂ : Set J₂)
    (q₁ : J₁ → ℝ) (q₂ : J₂ → ℝ) (F : EReal ≃o EReal)
    (hforward : ∀ u ∈ D₁, T u ∈ D₂)
    (hback : ∀ v ∈ D₂, ∃ u ∈ D₁, T u = v)
    (hnorm : ∀ u, ‖s₂ (T u)‖ = ‖s₁ u‖)
    (hform : ∀ u ∈ D₁, F (q₁ u : EReal) = (q₂ (T u) : EReal)) (k : ℕ) :
    minmax s₂ D₂ q₂ k = F (minmax s₁ D₁ q₁ k) := by
  unfold minmax
  rw [F.map_sInf, ← sInf_image]
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨E, hfinite, hdim, hED, rfl⟩
    let V : Submodule ℂ J₁ := E.comap T
    have hrange : E ≤ LinearMap.range T := by
      intro v hv
      obtain ⟨u, _, he⟩ := hback v (hED hv)
      exact ⟨u, he⟩
    let e : V ≃ₗ[ℂ] E := Submodule.comap_equiv_self_of_inj_of_le hinj hrange
    let : FiniteDimensional ℂ E := hfinite
    have hVfinite : FiniteDimensional ℂ V := e.symm.finiteDimensional
    have hVdim : Module.finrank ℂ V = k + 1 := e.finrank_eq.trans hdim
    have hVD : (V : Set J₁) ⊆ D₁ := by
      intro u hu
      obtain ⟨w, hw, he⟩ := hback (T u) (hED hu)
      have heq : w = u := hinj he
      simpa only [heq] using hw
    have hmap : V.map T = E := by
      apply le_antisymm
      · exact Submodule.map_comap_le T E
      · intro v hv
        obtain ⟨u, _, he⟩ := hback v (hED hv)
        exact ⟨u, by change T u ∈ E; rwa [he], he⟩
    refine ⟨levelSup s₁ q₁ V, ⟨V, hVfinite, hVdim, hVD, rfl⟩, ?_⟩
    rw [← hmap]
    exact (levelSup_map T s₁ s₂ q₁ q₂ F V
      (fun u _ => hnorm u) (fun u hu => hform u (hVD hu))).symm
  · rintro ⟨r, ⟨E, hfinite, hdim, hED, rfl⟩, rfl⟩
    let : FiniteDimensional ℂ E := hfinite
    let e := Submodule.equivMapOfInjective T hinj E
    have hfinite' : FiniteDimensional ℂ (E.map T) := e.finiteDimensional
    have hdim' : Module.finrank ℂ (E.map T) = k + 1 := e.finrank_eq.symm.trans hdim
    have hED' : (E.map T : Set J₂) ⊆ D₂ := by
      rintro v ⟨u, hu, rfl⟩
      exact hforward u (hED hu)
    refine ⟨E.map T, hfinite', hdim', hED', ?_⟩
    exact (levelSup_map T s₁ s₂ q₁ q₂ F E
      (fun u _ => hnorm u) (fun u hu => hform u (hED hu))).symm

end Transport

end SFLean.Full.W.LTX007
