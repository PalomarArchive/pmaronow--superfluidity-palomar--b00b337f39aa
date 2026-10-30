module

public import SFLean.Full.NCRI.Choices
public import SFLean.Proofs.Skeleton.P5

@[expose] public section

/-! Reuse the proved finite group-size arithmetic at the actual local useful fraction. -/
noncomputable section
namespace SFLean.Full.NCRI

theorem group_selection : GroupSelectionStatement := by
  intro s c hc
  have hr := hc.1
  have hq : 0 < usefulFraction s c := hc.2.2.2.2.2.2.2.1
  obtain ⟨M,hM,hTail,hError⟩ := SFLean.Skeleton.p5_group_size_exists
    (usefulFraction s c) c.pmax (SFLean.Surgery.C1 (massRatio c.t.val) (lambda0 s c)) c.epsilon
    hq hr.2.1 hr.1
  exact ⟨⟨c,M⟩,rfl,hc,hM,(by simpa only [neg_mul,neg_div] using hTail),hError⟩

end SFLean.Full.NCRI
