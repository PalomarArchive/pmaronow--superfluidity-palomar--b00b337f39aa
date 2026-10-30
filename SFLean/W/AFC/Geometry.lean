module

public import SFLean.W.AFC.LawMaps
public import SFLean.Full.Contrib.AFC.Drift

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.AFC
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AFC

theorem concatenate_range (f g : SinglePath) (a : Time) :
    (∃ b : Time, concatenate f g a = f b) ∨ (∃ b : Time, concatenate f g a = g b) := by
  let : Fact ((0 : ℝ) ≤ 1/2) := ⟨by norm_num⟩
  let : Fact ((1/2 : ℝ) ≤ 1) := ⟨by norm_num⟩
  let l : C(Icc (0 : ℝ) (1/2), R3) :=
    ⟨fun b => f (clampTime (2*b.val)), by unfold clampTime; fun_prop⟩
  let r : C(Icc (1/2 : ℝ) 1, R3) :=
    ⟨fun b => g (clampTime (2*b.val-1)), by unfold clampTime; fun_prop⟩
  change (∃ b, ContinuousMap.concat l r a = f b) ∨ (∃ b, ContinuousMap.concat l r a = g b)
  by_cases h : l ⊤ = r ⊥
  · by_cases ha : a.val ≤ 1/2
    · exact Or.inl ⟨clampTime (2*a.val), ContinuousMap.concat_left h ha⟩
    · exact Or.inr ⟨clampTime (2*a.val-1), ContinuousMap.concat_right h (le_of_not_ge ha)⟩
  · refine Or.inl ⟨clampTime 0, ?_⟩
    simp only [ContinuousMap.concat, dite_eq_right h]
    change f (clampTime (2*0)) = f (clampTime 0)
    norm_num

theorem increment_difference (w : SinglePath) (a b : ℝ) (s t : Time) :
    ‖increment a b w s-increment a b w t‖ ≤ pathDiameter w := by
  change ‖(w (intervalTime a b s)-w (clampTime a))-
    (w (intervalTime a b t)-w (clampTime a))‖ ≤ _
  rw [sub_sub_sub_cancel_right]
  exact norm_sub_le_diameter w _ _

theorem pin_ball_bound (y z v : R3) (f : SinglePath) (D : ℝ)
    (hy : ‖y-v‖ ≤ 3) (hz : ‖z-v‖ ≤ 3)
    (hf : ∀ a b, ‖f a-f b‖ ≤ D) (a : Time) : ‖pin y z f a-v‖ ≤ 3+D := by
  have ha : 0 ≤ 1-a.val := sub_nonneg.mpr a.property.2
  have he : pin y z f a-v =
      ((1-a.val) • (y-v)+a.val • (z-v))+
        ((1-a.val) • (f a-f zeroTime)+a.val • (f a-f oneTime)) := by
    dsimp [pin]
    module
  rw [he]
  calc
    _ ≤ (‖(1-a.val) • (y-v)‖+‖a.val • (z-v)‖)+
        (‖(1-a.val) • (f a-f zeroTime)‖+‖a.val • (f a-f oneTime)‖) :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ = ((1-a.val)*‖y-v‖+a.val*‖z-v‖)+
        ((1-a.val)*‖f a-f zeroTime‖+a.val*‖f a-f oneTime‖) := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg a.property.1]
    _ ≤ ((1-a.val)*3+a.val*3)+((1-a.val)*D+a.val*D) := by
      gcongr <;> first | exact a.property.1 | exact hy | exact hz | apply hf
    _ = _ := by ring

theorem TwoPinEscapeStatement_holds : TwoPinEscapeStatement := by
  intro y u z v w hy hu hz hex
  obtain ⟨a, ha⟩ := hex
  rcases concatenate_range (pin y u (halfPair w).1) (pin u z (halfPair w).2) a with
    ⟨b,hb⟩ | ⟨b,hb⟩
  · change 10 < ‖concatenate _ _ a-v‖ at ha
    rw [hb] at ha
    have h := pin_ball_bound y u v (halfPair w).1 (pathDiameter w) hy hu
      (increment_difference w 0 (1/2)) b
    linarith
  · change 10 < ‖concatenate _ _ a-v‖ at ha
    rw [hb] at ha
    have h := pin_ball_bound u z v (halfPair w).2 (pathDiameter w) hu hz
      (increment_difference w (1/2) 1) b
    linarith

end SFLean.Full.W.AFC
