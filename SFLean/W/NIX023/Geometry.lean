module

public import SFLean.W.NIX023.Weak
public import OAI.Analysis.HardSphere.FormDomain.HilbertJet

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.NIX023

open SFLean.Full.Operators SFLean.Full.Normal

theorem continuous_tail {n : ℕ} {L : Length} :
    Continuous (tailConfiguration : Configuration (n + 1) L → Configuration n L) :=
  continuous_pi fun i => continuous_apply i.succ

theorem insertion_invariant {n : ℕ} {L : Length}
    {f : Configuration n L → ℂ} {Φ : Configuration (n + 1) L → ℂ}
    (hf : ∀ (σ : Equiv.Perm (Fin n)) X, f (torusPermute σ X) = f X)
    (hΦ : ∀ (σ : Equiv.Perm (Fin n)) Z, Φ (oldPermute σ Z) = Φ Z) :
    ∀ (σ : Equiv.Perm (Fin n)) Z,
      f (tailConfiguration (oldPermute σ Z)) * Φ (oldPermute σ Z) =
        f (tailConfiguration Z) * Φ Z := by
  intro σ Z
  rw [hΦ]
  change f (torusPermute σ (tailConfiguration Z)) * _ = _
  rw [hf]

theorem insertion_support {n : ℕ} {L : Length} {a δ : ℝ}
    {f : Configuration n L → ℂ} {Φ : Configuration (n + 1) L → ℂ}
    (hδ : 0 < δ) (hf : tsupport f ⊆ torusAllowed n L a)
    (hΦ : ∀ Z, (∃ i : Fin n, torusDistance L (Z 0) (Z i.succ) < a + δ) → Φ Z = 0) :
    tsupport (fun Z => f (tailConfiguration Z) * Φ Z) ⊆ torusAllowed (n + 1) L a := by
  have htail : tsupport (fun Z => f (tailConfiguration Z) * Φ Z) ⊆
      tailConfiguration ⁻¹' tsupport f :=
    tsupport_mul_subset_left.trans (tsupport_comp_subset_preimage f continuous_tail)
  have hclosed : IsClosed {Z : Configuration (n + 1) L |
      ∀ i : Fin n, a + δ ≤ torusDistance L (Z 0) (Z i.succ)} := by
    have hd (i : Fin n) : Continuous (fun Z : Configuration (n + 1) L =>
        torusDistance L (Z 0) (Z i.succ)) := by
      unfold torusDistance
      fun_prop
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (hd i)
  have hdist : tsupport (fun Z => f (tailConfiguration Z) * Φ Z) ⊆
      {Z | ∀ i : Fin n, a + δ ≤ torusDistance L (Z 0) (Z i.succ)} := by
    apply closure_minimal ?_ hclosed
    intro Z hZ i
    by_contra hi
    have hz := hΦ Z ⟨i, lt_of_not_ge hi⟩
    exact hZ (by simp [hz])
  intro Z hZ i j hij
  have hold := hf (htail hZ)
  have hnew := hdist hZ
  cases i using Fin.cases with
  | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j => exact lt_of_lt_of_le (lt_add_of_pos_right a hδ) (hnew j)
  | succ i =>
      cases j using Fin.cases with
      | zero =>
          have hd : torusDistance L (Z i.succ) (Z 0) =
              torusDistance L (Z 0) (Z i.succ) := by
            simp only [torusDistance, dist_comm]
          rw [hd]
          exact lt_of_lt_of_le (lt_add_of_pos_right a hδ) (hnew i)
      | succ j => exact hold i j (fun he => hij (congrArg Fin.succ he))

theorem insertion_smooth {n : ℕ} {L : Length}
    {f : Configuration n L → ℂ} {Φ : Configuration (n + 1) L → ℂ}
    (hf : ContDiff ℝ ∞ (fun Y : Lift n => f (project n L Y)))
    (hΦ : ContDiff ℝ ∞ (fun Y : Lift (n + 1) => Φ (project (n + 1) L Y))) :
    ContDiff ℝ ∞ (fun Y : Lift (n + 1) =>
      f (tailConfiguration (project (n + 1) L Y)) * Φ (project (n + 1) L Y)) :=
  (hf.comp (contDiff_pi.mpr fun i => contDiff_apply ℝ (Fin 3 → ℝ) i.succ)).mul hΦ

theorem smooth_clearance_smooth_multiplier {n : ℕ} {L : Length} {a δ : ℝ}
    {f : Configuration n L → ℂ} {Φ : Configuration (n + 1) L → ℂ}
    (hf : ContDiff ℝ ∞ (fun Y : Lift n => f (project n L Y)))
    (hΦ : ContDiff ℝ ∞ (fun Y : Lift (n + 1) => Φ (project (n + 1) L Y)))
    (hs : tsupport f ⊆ torusAllowed n L a)
    (hfσ : ∀ (σ : Equiv.Perm (Fin n)) X, f (torusPermute σ X) = f X)
    (hΦσ : ∀ (σ : Equiv.Perm (Fin n)) Z, Φ (oldPermute σ Z) = Φ Z)
    (hδ : 0 < δ)
    (hc : ∀ Z, (∃ i : Fin n, torusDistance L (Z 0) (Z i.succ) < a + δ) → Φ Z = 0) :
    functionJet (n + 1) L (fun Z => f (tailConfiguration Z) * Φ Z) ∈
      distinguishedDomain n L a :=
  smooth_functionJet_mem (insertion_smooth hf hΦ) (insertion_support hδ hs hc)
    (insertion_invariant hfσ hΦσ)

end SFLean.Full.W.NIX023
