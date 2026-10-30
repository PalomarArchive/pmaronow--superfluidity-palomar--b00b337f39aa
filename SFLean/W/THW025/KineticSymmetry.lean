module

public import SFLean.W.THW025.KernelTrace
public import OAI.Analysis.HardSphere.Geometry.FirstVariation

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW025

open SFLean.Full.Thermal.Energy

theorem measurePreserving_permuteConfig (g : Geometry) {j : ℕ}
    (π : Equiv.Perm (Fin j)) :
    MeasurePreserving (fun X : Config j => fun i => X (π i))
      (configLaw g j) (configLaw g j) := by
  have : SigmaFinite (pointLaw g) := by
    cases g <;> dsimp [pointLaw, euclideanLaw, realLaw] <;> infer_instance
  have h := measurePreserving_piCongrLeft (fun _ : Fin j => pointLaw g) π.symm
  convert h using 1
  · funext X i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  · rfl
  · rfl

theorem derivative_permute {j : ℕ} {f : Config j → ℂ}
    (hf : Differentiable ℝ f) (π : Equiv.Perm (Fin j)) (p : Direction j) :
    derivative j (fun X => f (fun i => X (π i))) p =
      fun X => derivative j f (π.symm p.1, p.2) (fun i => X (π i)) := by
  funext X
  change (fderiv ℝ (f ∘ OAI.HardSphere.permuteLift π) X)
    (Pi.single p.1 (Pi.single p.2 1)) = _
  rw [fderiv_comp _ hf.differentiableAt
    (OAI.HardSphere.permuteLift π).differentiableAt,
    (OAI.HardSphere.permuteLift π).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    OAI.HardSphere.permuteLift_direction]
  rfl

theorem smoothCore_gradient_norm_permute {g : Geometry} {r : ℝ} {j : ℕ}
    {O : Set Point} {u : Jet g j} (hu : u ∈ smoothCore g r j O true)
    (π : Equiv.Perm (Fin j)) (p : Direction j) :
    ‖u.2 p‖ = ‖u.2 (π.symm p.1, p.2)‖ := by
  rcases hu with ⟨f, hcont, _, _, _, hsym, _, hd, rfl⟩
  have hsymf : (fun X => f (fun i => X (π i))) = f := funext (hsym rfl π)
  have hder := derivative_permute (hcont.differentiable (by simp)) π p
  rw [hsymf] at hder
  change ‖(hd p).toLp _‖ = ‖(hd (π.symm p.1, p.2)).toLp _‖
  rw [Lp.norm_toLp, Lp.norm_toLp]
  congr 1
  rw [hder]
  exact eLpNorm_comp_measurePreserving (hd (π.symm p.1, p.2)).aestronglyMeasurable
    (measurePreserving_permuteConfig g π)

theorem formDomain_gradient_norm_permute {g : Geometry} {r : ℝ} {j : ℕ}
    {O : Set Point} {u : Jet g j} (hu : u ∈ formDomain g r j O true)
    (π : Equiv.Perm (Fin j)) (p : Direction j) :
    ‖u.2 p‖ = ‖u.2 (π.symm p.1, p.2)‖ := by
  have hc : IsClosed {v : Jet g j | ‖v.2 p‖ = ‖v.2 (π.symm p.1, p.2)‖} :=
    isClosed_eq
      (continuous_norm.comp ((continuous_apply p).comp continuous_snd))
      (continuous_norm.comp ((continuous_apply _).comp continuous_snd))
  exact hc.closure_subset_iff.mpr
    (fun _ hv => smoothCore_gradient_norm_permute hv π p) hu

theorem formDomain_gradient_norm_eq {g : Geometry} {r : ℝ} {j : ℕ}
    {O : Set Point} {u : Jet g j} (hu : u ∈ formDomain g r j O true)
    (a b : Fin j) (c : Fin 3) : ‖u.2 (a,c)‖ = ‖u.2 (b,c)‖ := by
  simpa only [Equiv.symm_swap, Equiv.swap_apply_left] using
    formDomain_gradient_norm_permute hu (Equiv.swap a b) (a,c)

theorem formDomain_selectedKinetic {g : Geometry} {r : ℝ} {j : ℕ}
    {O : Set Point} {u : Jet g j} (hu : u ∈ formDomain g r j O true)
    (I : Finset (Fin j)) :
    (j : ℝ) * selectedKinetic I u = (I.card : ℝ) * kinetic u := by
  by_cases hj : j = 0
  · subst j
    simp [kinetic, Direction]
  · let a : Fin j := ⟨0, Nat.pos_of_ne_zero hj⟩
    let e : Fin j → ℝ := fun k => ∑ c : Fin 3, ‖u.2 (k,c)‖ ^ 2
    have he (k : Fin j) : e k = e a := by
      apply Finset.sum_congr rfl
      intro c _
      rw [formDomain_gradient_norm_eq hu k a c]
    have hkin : kinetic u = (j : ℝ) * e a := by
      rw [kinetic, Fintype.sum_prod_type]
      change (∑ k : Fin j, e k) = (j : ℝ) * e a
      simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hselected : selectedKinetic I u = (I.card : ℝ) * e a := by
      change (∑ k ∈ I, e k) = (I.card : ℝ) * e a
      simp only [he, Finset.sum_const, nsmul_eq_mul]
    rw [hselected, hkin]
    ring

theorem formDomain_retainedKinetic {g : Geometry} {r : ℝ} {j : ℕ}
    {O : Set Point} {u : Jet g j} (hu : u ∈ formDomain g r j O true)
    (i : ℕ) (hi : i ≤ j) :
    (j : ℝ) * selectedKinetic (Finset.univ.filter (fun k : Fin j => k.val < i)) u =
      (i : ℝ) * kinetic u := by
  have hcard : (Finset.univ.filter (fun k : Fin j => k.val < i)).card = i := by
    rw [Fin.card_filter_val_lt, min_eq_right hi]
  simpa only [hcard] using
    formDomain_selectedKinetic hu (Finset.univ.filter (fun k : Fin j => k.val < i))

theorem selectedKinetic_nonneg {g : Geometry} {j : ℕ}
    (I : Finset (Fin j)) (u : Jet g j) : 0 ≤ selectedKinetic I u := by
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem selectedKinetic_le_kinetic {g : Geometry} {j : ℕ}
    (I : Finset (Fin j)) (u : Jet g j) : selectedKinetic I u ≤ kinetic u := by
  rw [selectedKinetic, kinetic, Fintype.sum_prod_type]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem state_selectedKinetic_summable {g : Geometry} {j : ℕ} {σ : State g j}
    (hw : ∀ k, 0 ≤ σ.weight k) (hkin : finiteKinetic σ) (I : Finset (Fin j)) :
    Summable (fun k => σ.weight k * selectedKinetic I (σ.vector k)) := by
  exact Summable.of_nonneg_of_le
    (fun k => mul_nonneg (hw k) (selectedKinetic_nonneg I (σ.vector k)))
    (fun k => mul_le_mul_of_nonneg_left (selectedKinetic_le_kinetic I (σ.vector k)) (hw k))
    hkin

theorem state_retainedKinetic {g : Geometry} {j : ℕ} {r : ℝ}
    {O : Set Point} {σ : State g j} (hσ : stateValid r O σ) (i : ℕ) (hi : i ≤ j) :
    (j : ℝ) * (∑' k, σ.weight k *
      selectedKinetic (Finset.univ.filter (fun a : Fin j => a.val < i)) (σ.vector k)) =
        (i : ℝ) * stateKinetic σ := by
  have he (k : ℕ) : (j : ℝ) * (σ.weight k *
      selectedKinetic (Finset.univ.filter (fun a : Fin j => a.val < i)) (σ.vector k)) =
      (i : ℝ) * (σ.weight k * kinetic (σ.vector k)) := by
    by_cases hk : 0 < σ.weight k
    · have h := formDomain_retainedKinetic (hσ.2.2.1 k hk).1 i hi
      nlinarith only [congrArg (fun t : ℝ => σ.weight k * t) h]
    · have hzero : σ.weight k = 0 := le_antisymm (le_of_not_gt hk) (hσ.1 k)
      simp [hzero]
  simp only [stateKinetic, ← tsum_mul_left, he]

end SFLean.Full.W.THW025
