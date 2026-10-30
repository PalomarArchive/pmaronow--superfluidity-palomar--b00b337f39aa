module

public import SFLean.W.NIX023.Mollify

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.NIX023

open SFLean.Full.Operators SFLean.Full.Normal

def oldLift {n : ℕ} (σ : Equiv.Perm (Fin n)) : Lift (n + 1) →L[ℝ] Lift (n + 1) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.cases 0 (fun j => (σ j).succ) i)

theorem oldLift_project {n : ℕ} (L : Length) (σ : Equiv.Perm (Fin n)) (Y : Lift (n + 1)) :
    project (n + 1) L (oldLift σ Y) = oldPermute σ (project (n + 1) L Y) := by
  ext i c
  cases i using Fin.cases <;> rfl

def averageWeight (n : ℕ) : ℂ := (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹

def average {n : ℕ} {L : Length} (f : Configuration (n + 1) L → ℂ)
    (Z : Configuration (n + 1) L) : ℂ :=
  averageWeight n * ∑ σ : Equiv.Perm (Fin n), f (oldPermute σ Z)

theorem average_invariant {n : ℕ} {L : Length} (f : Configuration (n + 1) L → ℂ)
    (τ : Equiv.Perm (Fin n)) (Z : Configuration (n + 1) L) :
    average f (oldPermute τ Z) = average f Z := by
  unfold average
  congr 1
  change (∑ σ : Equiv.Perm (Fin n), f (oldPermute (τ * σ) Z)) = _
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => f (oldPermute σ Z))

theorem average_smooth {n : ℕ} {L : Length} {f : Configuration (n + 1) L → ℂ}
    (hf : ContDiff ℝ ∞ (fun Y : Lift (n + 1) => f (project (n + 1) L Y))) :
    ContDiff ℝ ∞ (fun Y : Lift (n + 1) => average f (project (n + 1) L Y)) := by
  apply contDiff_const.mul
  apply ContDiff.sum
  intro σ _
  have h := hf.comp (oldLift σ).contDiff
  change ContDiff ℝ ∞ (fun Y => f (project (n + 1) L (oldLift σ Y))) at h
  simpa only [oldLift_project] using h

theorem average_fixed {n : ℕ} {L : Length} {f : Configuration (n + 1) L → ℂ}
    (hf : ∀ (σ : Equiv.Perm (Fin n)) Z, f (oldPermute σ Z) = f Z) : average f = f := by
  funext Z
  have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [average, hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, averageWeight]
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

theorem average_dist_le {n : ℕ} {L : Length} {f g : Configuration (n + 1) L → ℂ} {ε : ℝ}
    (hε : ∀ Z, dist (f Z) (g Z) ≤ ε) (Z : Configuration (n + 1) L) :
    dist (average f Z) (average g Z) ≤
      ‖averageWeight n‖ * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ε := by
  simp only [average, dist_eq_norm, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans
  have hs := Finset.sum_le_sum (fun σ (_ : σ ∈ Finset.univ) => hε (oldPermute σ Z))
  simp only [dist_eq_norm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  exact (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm

theorem average_clearance {n : ℕ} {L : Length} {a δ : ℝ}
    {f : Configuration (n + 1) L → ℂ}
    (hf : ∀ Z, (∃ i : Fin n, torusDistance L (Z 0) (Z i.succ) < a + δ) → f Z = 0) :
    ∀ Z, (∃ i : Fin n, torusDistance L (Z 0) (Z i.succ) < a + δ) → average f Z = 0 := by
  rintro Z ⟨i, hi⟩
  unfold average
  rw [Finset.sum_eq_zero, mul_zero]
  intro σ _
  apply hf
  refine ⟨σ.symm i, ?_⟩
  simpa only [oldPermute, Fin.cons_zero, Fin.cons_succ, Equiv.apply_symm_apply] using hi

theorem sum_lipschitz {E ι : Type*} [PseudoMetricSpace E]
    (s : Finset ι) (f : ι → E → ℂ) (K : ι → ℝ≥0)
    (hf : ∀ i ∈ s, LipschitzWith (K i) (f i)) :
    LipschitzWith (∑ i ∈ s, K i) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LipschitzWith.const (0 : ℂ)
  | @insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using
        (hf i (Finset.mem_insert_self _ _)).add
          (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

set_option maxHeartbeats 800000 in
theorem average_mollify_lipschitz {n : ℕ} {L : Length}
    {f : Configuration (n + 1) L → ℂ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∃ C : ℝ≥0, ∀ φ : ContDiffBump (0 : Flat (n + 1)),
      LipschitzWith C (fun Y : Lift (n + 1) => average (mollify L φ f) (project (n + 1) L Y)) := by
  let C := K * ‖OAI.HardSphere.euclideanFlatten (n + 1)‖₊
  let M : ℂ →L[ℂ] ℂ := (averageWeight n) • ContinuousLinearMap.id ℂ ℂ
  refine ⟨‖M‖₊ * ∑ σ : Equiv.Perm (Fin n), C * ‖oldLift σ‖₊, ?_⟩
  intro φ
  have hm : LipschitzWith K (fun x : Flat (n + 1) =>
      mollify L φ f (OAI.HardSphere.euclideanProject L x)) := by
    simpa only [mul_one] using
      mollify_lipschitz L φ hf.continuous (hf.comp (flatProject_lipschitz (n + 1) L))
  have hl : LipschitzWith C (fun Y : Lift (n + 1) => mollify L φ f (project (n + 1) L Y)) := by
    apply LipschitzWith.of_dist_le_mul
    intro X Y
    let T := OAI.HardSphere.euclideanFlatten (n + 1)
    have ht : dist (T X) (T Y) ≤ ‖T‖ * dist X Y := by
      rw [dist_eq_norm, ← map_sub, dist_eq_norm]
      exact T.le_opNorm (X - Y)
    have hh := hm.dist_le_mul (T X) (T Y)
    change dist (mollify L φ f (project (n + 1) L X))
      (mollify L φ f (project (n + 1) L Y)) ≤ (K : ℝ) * dist (T X) (T Y) at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left ht K.coe_nonneg).trans_eq
      (by simp only [C, T, NNReal.coe_mul, coe_nnnorm, mul_assoc]))
  have hs := sum_lipschitz Finset.univ
    (fun σ Y => mollify L φ f (oldPermute σ (project (n + 1) L Y)))
    (fun σ => C * ‖oldLift σ‖₊) (fun σ _ => by
      have h := hl.comp (oldLift σ).lipschitz
      change LipschitzWith (C * ‖oldLift σ‖₊)
        (fun Y => mollify L φ f (project (n + 1) L (oldLift σ Y))) at h
      simpa only [oldLift_project] using h)
  exact M.lipschitz.comp hs

end SFLean.Full.W.NIX023
