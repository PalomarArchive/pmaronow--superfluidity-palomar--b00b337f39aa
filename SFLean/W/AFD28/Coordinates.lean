module

public import SFLean.W.THW008.Coordinates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.AFD28
open SFLean.Full.Thermal.Energy

def firstConfig {n J : ℕ} (hn : n ≤ J) (X : Config J) : Config n :=
  fun i => X (Fin.castLE hn i)

def lastConfig {n J : ℕ} (_hn : n ≤ J) (X : Config J) : Config (J-n) :=
  fun i => X ⟨n + i.val, by omega⟩

theorem firstConfig_join {n J : ℕ} (hn : n ≤ J) (X : Config n) (Z : Config (J-n)) :
    firstConfig hn (joinConfig hn X Z) = X := by
  funext i
  unfold firstConfig joinConfig
  change Fin.append X Z (Fin.cast _ (Fin.castLE hn i)) = X i
  convert Fin.append_left X Z i using 2
  exact Fin.ext rfl

theorem lastConfig_join {n J : ℕ} (hn : n ≤ J) (X : Config n) (Z : Config (J-n)) :
    lastConfig hn (joinConfig hn X Z) = Z := by
  funext i
  unfold lastConfig joinConfig
  change Fin.append X Z (Fin.cast _ ⟨n+i.val, _⟩) = Z i
  convert Fin.append_right X Z i using 2
  exact Fin.ext rfl

theorem joinConfig_parts {n J : ℕ} (hn : n ≤ J) (X : Config J) :
    joinConfig hn (firstConfig hn X) (lastConfig hn X) = X := by
  funext i
  unfold joinConfig
  change Fin.append _ _ (Fin.cast _ i) = X i
  have hi : ∀ t : Fin (n+(J-n)),
      Fin.append (firstConfig hn X) (lastConfig hn X) t =
        X (Fin.cast (Nat.add_sub_of_le hn) t) := by
    intro t
    induction t using Fin.addCases with
    | left t => simp [firstConfig]; rfl
    | right t => simp [lastConfig]; rfl
  exact (hi _).trans (congrArg X (Fin.ext rfl))

def joinEquiv {n J : ℕ} (hn : n ≤ J) : Config n × Config (J-n) ≃ᵐ Config J where
  toFun P := joinConfig hn P.1 P.2
  invFun X := (firstConfig hn X, lastConfig hn X)
  left_inv P := Prod.ext (firstConfig_join hn P.1 P.2) (lastConfig_join hn P.1 P.2)
  right_inv := joinConfig_parts hn
  measurable_toFun := (THW008.joinConfig_continuous hn).measurable
  measurable_invFun := by
    exact (measurable_pi_iff.mpr fun _ => measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)

theorem joinEquiv_preserving (g : Geometry) {n J : ℕ} (hn : n ≤ J) :
    MeasurePreserving (joinEquiv hn) ((configLaw g n).prod (configLaw g (J-n)))
      (configLaw g J) := THW008.joinConfig_measurePreserving g hn

theorem particleSum_parts {n J : ℕ} (hn : n ≤ J) (W : Point → ℝ) (X : Config J) :
    particleSum W (firstConfig hn X) + particleSum W (lastConfig hn X) =
      particleSum W X := by
  have h (P : Config n) (Q : Config (J-n)) :
      particleSum W (joinConfig hn P Q) = particleSum W P + particleSum W Q := by
    unfold particleSum joinConfig
    calc
      _ = ∑ i : Fin (n+(J-n)), W (Fin.append P Q i) :=
        Equiv.sum_comp (finCongr (Nat.add_sub_of_le hn).symm) _
      _ = _ := by rw [Fin.sum_univ_add]; simp
  rw [← h, joinConfig_parts]

end SFLean.Full.W.AFD28
