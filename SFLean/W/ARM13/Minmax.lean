module

public import SFLean.W.ARM13.Transport

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARM13
open SFLean.Full.Thermal.Energy

section General
variable {J₁ J₂ H₁ H₂ : Type*}
  [NormedAddCommGroup J₁] [NormedSpace ℂ J₁]
  [NormedAddCommGroup J₂] [NormedSpace ℂ J₂]
  [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]

theorem levelSup_equiv (e : J₁ ≃ₗ[ℂ] J₂) (s₁ : J₁ → H₁) (s₂ : J₂ → H₂)
    (q₁ : J₁ → ℝ) (q₂ : J₂ → ℝ)
    (hn : ∀ u, ‖s₂ (e u)‖ = ‖s₁ u‖) (hq : ∀ u, q₂ (e u) = q₁ u)
    (E : Submodule ℂ J₁) :
    SFLean.Full.Operators.levelSup s₂ q₂ (E.map e.toLinearMap) =
      SFLean.Full.Operators.levelSup s₁ q₁ E := by
  unfold SFLean.Full.Operators.levelSup
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, hn', rfl⟩
    exact ⟨u, hu, (hn u).symm.trans hn', congrArg (fun a : ℝ => (a : EReal)) (hq u)⟩
  · rintro ⟨u, hu, hn', rfl⟩
    exact ⟨e u, ⟨u, hu, rfl⟩, (hn u).trans hn',
      (congrArg (fun a : ℝ => (a : EReal)) (hq u)).symm⟩

theorem minmax_equiv_le (e : J₁ ≃ₗ[ℂ] J₂) (s₁ : J₁ → H₁) (s₂ : J₂ → H₂)
    (q₁ : J₁ → ℝ) (q₂ : J₂ → ℝ) (D₁ : Set J₁) (D₂ : Set J₂)
    (hn : ∀ u, ‖s₂ (e u)‖ = ‖s₁ u‖) (hq : ∀ u, q₂ (e u) = q₁ u)
    (hD : e '' D₁ ⊆ D₂) (k : ℕ) :
    SFLean.Full.Operators.minmax s₂ D₂ q₂ k ≤
      SFLean.Full.Operators.minmax s₁ D₁ q₁ k := by
  unfold SFLean.Full.Operators.minmax
  apply le_sInf
  rintro z ⟨E, hfd, hdim, hdom, rfl⟩
  let := hfd
  have hf : FiniteDimensional ℂ (E.map e.toLinearMap) := inferInstance
  have hr : Module.finrank ℂ (E.map e.toLinearMap) = k+1 :=
    (e.finrank_map_eq E).trans hdim
  have hd : (E.map e.toLinearMap : Set J₂) ⊆ D₂ := by
    rintro _ ⟨u, hu, rfl⟩
    exact hD ⟨u, hdom hu, rfl⟩
  rw [← levelSup_equiv e s₁ s₂ q₁ q₂ hn hq E]
  exact sInf_le ⟨E.map e.toLinearMap, hf, hr, hd, rfl⟩

theorem minmax_equiv (e : J₁ ≃ₗ[ℂ] J₂) (s₁ : J₁ → H₁) (s₂ : J₂ → H₂)
    (q₁ : J₁ → ℝ) (q₂ : J₂ → ℝ) (D₁ : Set J₁) (D₂ : Set J₂)
    (hn : ∀ u, ‖s₂ (e u)‖ = ‖s₁ u‖) (hq : ∀ u, q₂ (e u) = q₁ u)
    (hD : e '' D₁ = D₂) (k : ℕ) :
    SFLean.Full.Operators.minmax s₁ D₁ q₁ k =
      SFLean.Full.Operators.minmax s₂ D₂ q₂ k := by
  apply le_antisymm
  · apply minmax_equiv_le e.symm s₂ s₁ q₂ q₁ D₂ D₁
    · intro v
      simpa only [e.apply_symm_apply] using (hn (e.symm v)).symm
    · intro v
      simpa only [e.apply_symm_apply] using (hq (e.symm v)).symm
    · rintro _ ⟨v, hv, rfl⟩
      rw [← hD] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      simpa only [e.symm_apply_apply] using hu
  · exact minmax_equiv_le e s₁ s₂ q₁ q₂ D₁ D₂ hn hq hD.subset k

end General

theorem distinguished_minmax_eq_normal (n : ℕ) (L : OAI.HardSphere.Length) (r : ℝ)
    (k : ℕ) :
    minmaxOn (distinguishedDomain (.torus L) r n) (fieldEnergy (fun _ => 0)) k =
      SFLean.Full.Operators.minmax SFLean.Full.Operators.scalar
        (SFLean.Full.Normal.distinguishedDomain n L r) SFLean.Full.Operators.kinetic k := by
  exact minmax_equiv (normalJetEquiv (n+1) L).toLinearEquiv Prod.fst
    SFLean.Full.Operators.scalar (fieldEnergy (fun _ => 0)) SFLean.Full.Operators.kinetic
    (distinguishedDomain (.torus L) r n) (SFLean.Full.Normal.distinguishedDomain n L r)
    (normalJetEquiv_scalar_norm (n+1) L)
    (fun u => by simpa [fieldEnergy, potential, particleSum] using
      normalJetEquiv_energy (n+1) L u)
    (normalJetEquiv_distinguishedDomain n L r) k

theorem distinguishedPartition_eq_normal (q : SFLean.Full.Contrib.SUPT.Job) (n : ℕ) :
    distinguishedPartition (SFLean.Full.Contrib.ARM.energyParameters q) (n+1) (fun _ => 0) =
      SFLean.Full.Normal.distinguishedHeat n (SFLean.Full.Contrib.SUPT.length q)
        (radius (SFLean.Full.Contrib.ARM.energyParameters q)) q.T.val⁻¹ := by
  simp only [distinguishedPartition, Nat.add_one_ne_zero, ↓reduceIte]
  apply tsum_congr
  intro k
  change heatWeight q.T.val
    (minmaxOn (distinguishedDomain (.torus (SFLean.Full.Contrib.SUPT.length q))
      (radius (SFLean.Full.Contrib.ARM.energyParameters q)) n) (fieldEnergy (fun _ => 0)) k) = _
  rw [distinguished_minmax_eq_normal]
  unfold heatWeight SFLean.Full.Operators.heatWeight
  simp only [div_eq_mul_inv, neg_mul, mul_neg, mul_comm]

end SFLean.Full.W.ARM13
