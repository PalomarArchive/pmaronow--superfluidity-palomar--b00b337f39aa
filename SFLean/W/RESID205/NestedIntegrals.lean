module

public import SFLean.W.ACAL20.KernelIntegrability

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID205
open Thermal.Energy

def tailJoinEquiv {i k j : ℕ} (hi : i ≤ k) (hk : k ≤ j) :
    Config (k-i) × Config (j-k) ≃ᵐ Config (j-i) :=
  (Fin.appendHomeomorph (X := Point) (k-i) (j-k)).toMeasurableEquiv.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (j-i) => Point)
      (finCongr (by omega : (k-i)+(j-k) = j-i)))

theorem tailJoinEquiv_apply {i k j : ℕ} (hi : i ≤ k) (hk : k ≤ j)
    (W : Config (k-i)) (Z : Config (j-k)) :
    tailJoinEquiv hi hk (W,Z) =
      Fin.append W Z ∘ Fin.cast (by omega : j-i = (k-i)+(j-k)) := by
  rfl

theorem tailJoinEquiv_preserving (g : Geometry) {i k j : ℕ}
    (hi : i ≤ k) (hk : k ≤ j) :
    MeasurePreserving (tailJoinEquiv hi hk)
      ((configLaw g (k-i)).prod (configLaw g (j-k))) (configLaw g (j-i)) := by
  let := THW008.pointLaw_sigmaFinite g
  exact (measurePreserving_piCongrLeft (fun _ : Fin (j-i) => pointLaw g)
    (finCongr (by omega : (k-i)+(j-k) = j-i))).comp
    (THW008.append_measurePreserving g (k-i) (j-k))

theorem append_cast_apply {a b n : ℕ} (heq : a+b = n)
    (X : Config a) (Z : Config b) (q : Fin n) :
    (Fin.append X Z ∘ Fin.cast heq.symm) q =
      if h : q.val < a then X ⟨q.val,h⟩ else Z ⟨q.val-a,by omega⟩ := by
  by_cases h : q.val < a
  · rw [dite_eq_left h]
    change Fin.append X Z (Fin.cast heq.symm q) = _
    have hq : Fin.cast heq.symm q = Fin.castAdd b ⟨q.val,h⟩ := Fin.ext rfl
    rw [hq, Fin.append_left]
  · rw [dite_eq_right h]
    change Fin.append X Z (Fin.cast heq.symm q) = _
    have hq : Fin.cast heq.symm q =
        Fin.natAdd a ⟨q.val-a,by omega⟩ := Fin.ext (by simp; omega)
    rw [hq, Fin.append_right]

theorem joinConfig_apply {i j : ℕ} (hi : i ≤ j) (X : Config i)
    (Z : Config (j-i)) (q : Fin j) :
    joinConfig hi X Z q =
      if h : q.val < i then X ⟨q.val,h⟩ else Z ⟨q.val-i,by omega⟩ :=
  append_cast_apply (Nat.add_sub_of_le hi) X Z q

theorem tailJoinEquiv_eval {i k j : ℕ} (hi : i ≤ k) (hk : k ≤ j)
    (W : Config (k-i)) (Z : Config (j-k)) (q : Fin (j-i)) :
    tailJoinEquiv hi hk (W,Z) q = if h : q.val < k-i then
      W ⟨q.val,h⟩ else Z ⟨q.val-(k-i),by omega⟩ := by
  rw [tailJoinEquiv_apply]
  exact append_cast_apply (by omega) W Z q

theorem joinConfig_trans {i k j : ℕ} (hi : i ≤ k) (hk : k ≤ j)
    (X : Config i) (W : Config (k-i)) (Z : Config (j-k)) :
    joinConfig hk (joinConfig hi X W) Z =
      joinConfig (hi.trans hk) X (tailJoinEquiv hi hk (W,Z)) := by
  funext q
  simp only [joinConfig_apply, tailJoinEquiv_eval]
  split_ifs <;> first | rfl | omega | (congr 1; apply Fin.ext; dsimp only; omega)

theorem nested_kernel_integrals {g : Geometry} {i k j : ℕ}
    (hi : i ≤ k) (hk : k ≤ j) {σ : State g j} (hσ : spectralStateValid σ) :
    ∀ᵐ X ∂configLaw g i, ∀ᵐ Y ∂configLaw g i,
      (∫ W, ∫ Z, stateKernel σ (joinConfig hk (joinConfig hi X W) Z)
        (joinConfig hk (joinConfig hi Y W) Z)
          ∂configLaw g (j-k) ∂configLaw g (k-i)) =
      ∫ V, stateKernel σ (joinConfig (hi.trans hk) X V)
        (joinConfig (hi.trans hk) Y V) ∂configLaw g (j-i) := by
  let := THW008.configLaw_sigmaFinite g (k-i)
  let := THW008.configLaw_sigmaFinite g (j-k)
  filter_upwards [ACAL20.retained_kernel_integrable (hi.trans hk) hσ] with X hX
  filter_upwards [hX] with Y hY
  have hint := (tailJoinEquiv_preserving g hi hk).integrable_comp_of_integrable hY
  dsimp only [Function.comp_def] at hint
  rw [← (tailJoinEquiv_preserving g hi hk).integral_comp']
  rw [integral_prod _ hint]
  simp only [← joinConfig_trans hi hk]

end SFLean.Full.W.RESID205
