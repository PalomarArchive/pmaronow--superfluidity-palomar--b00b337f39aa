module

public import SFLean.W.F2LTO026.Fibers
public import SFLean.Proofs.Skeleton.MassBounds
public import SFLean.Proofs.Surgery.A13

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO026
open SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem mass_parameters {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (hc : PreparedV2 c) (hp : ScaledInput c p) (h : EncodingAgreementV2 c p A) :
    SFLean.Surgery.MassParameters (model A).cmp := by
  have hm := SFLean.Skeleton.node_mass_bounds p.t.val
    ⟨p.t.property, hp.1.2.2.2.2.2.1⟩
  have hz : 0 < zminus p ∧ zminus p ≤ zplus p := by
    simpa only [zminus, zplus, SFLean.Skeleton.zminus, SFLean.Skeleton.zplus,
      SFLean.Skeleton.gstar, neg_div] using hm
  have hs := encoding_scalars h
  refine ⟨?_, ?_, ?_⟩
  · apply NNReal.coe_pos.mp
    exact hs.2.2.1 ▸ hz.1
  · apply NNReal.coe_le_coe.mp
    rw [hs.2.2.1, hs.2.2.2.1]
    exact hz.2
  · apply NNReal.coe_le_coe.mp
    rw [hs.2.2.2.2.2]
    rcases hc.1 with ⟨hg, _, hDmin, _, _, _, _, hpow, h34, _, _⟩
    rcases hg.1 with ⟨_, hsc, _, _, _, _, hCt, _, _⟩
    rcases hp.2.1 with ⟨_, _, hM, hgroups⟩
    have hMpos : (0 : ℝ) < c.M := by
      have hMp := hp.1.2.2.2.2.2.2.2.2.2
      rw [hM] at hMp
      exact_mod_cast hMp
    have h34' := h34.trans (Real.rpow_le_rpow (by linarith : 0 ≤ c.Dmin)
      hp.2.2.1 (by norm_num : (0 : ℝ) ≤ 3/4))
    have hnum := SFLean.Skeleton.step7_groups (by norm_num : (0 : ℝ) < 247^3)
      hMpos hCt hsc.2.1 (hpow.trans hp.2.2.1) h34'
    rw [hgroups, hM]
    simpa only [groups, neg_div, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      hnum.2.2.2.1

def cellLift (p : SlabParams) (v : Cell p) : Fin 3 → ZMod p.K.val :=
  fun j => (v j).val

theorem cellLift_injective (p : SlabParams) : Function.Injective (cellLift p) := by
  intro v w h
  funext j
  apply Fin.ext
  have hj := congrArg (fun f => (f j).val) h
  simpa only [cellLift, ZMod.val_natCast_of_lt (v j).isLt,
    ZMod.val_natCast_of_lt (w j).isLt] using hj

theorem cyclic_distance (K : ℕ) [NeZero K] (a b : Fin K) :
    (((a.val : ZMod K) - (b.val : ZMod K)).valMinAbs).natAbs =
      min (Nat.dist a.val b.val) (K-Nat.dist a.val b.val) := by
  have ha := ZMod.val_natCast_of_lt a.isLt
  have hb := ZMod.val_natCast_of_lt b.isLt
  by_cases h : b.val ≤ a.val
  · have h' : (b.val : ZMod K).val ≤ (a.val : ZMod K).val := by rwa [ha, hb]
    rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub h', ha, hb,
      Nat.dist_eq_sub_of_le_right h]
  · have h' : (a.val : ZMod K).val ≤ (b.val : ZMod K).val := by rw [ha, hb]; omega
    rw [← ZMod.natAbs_valMinAbs_neg, neg_sub,
      ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub h', ha, hb,
      Nat.dist_eq_sub_of_le (by omega : a.val ≤ b.val)]

theorem cellLift_distance (p : SlabParams) (v w : Cell p) :
    (SFLean.Surgery.torusCellGeom p.K.val).dist (cellLift p v) (cellLift p w) =
      cellDist p v w := by
  letI : NeZero p.K.val := ⟨p.K.ne_zero⟩
  change Finset.univ.sup (fun j =>
    (((v j).val : ZMod p.K.val) - ((w j).val : ZMod p.K.val)).valMinAbs.natAbs) = _
  simp only [cyclic_distance, cellDist]

theorem ball_bound {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) :
    SFLean.Surgery.BallBound (model A).geom (model A).cmp.Rint (model A).cmp.Cint := by
  letI := (model A).cellEq
  intro x s hs
  let f : (model A).Cell → Fin 3 → ZMod p.K.val := fun v => cellLift p (A.cellEquiv.symm v)
  have hf : Function.Injective f := (cellLift_injective p).comp A.cellEquiv.symm.injective
  have hb := SFLean.Surgery.torus_cell_ball_bound p.K.val 123
    (f x) (s.image f) (by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      have hd := hs v hv
      rw [(encoding_scalars h).1] at hd
      change (SFLean.Surgery.torusCellGeom p.K.val).dist
        (cellLift p (A.cellEquiv.symm x)) (cellLift p (A.cellEquiv.symm v)) ≤ 123
      rw [cellLift_distance]
      have he := (encoding_geometry h (A.cellEquiv.symm x) (A.cellEquiv.symm v)).1
      calc
        _ = _ := he.symm
        _ = (model A).geom.dist x v := congrArg₂ (model A).geom.dist
          (A.cellEquiv.apply_symm_apply x) (A.cellEquiv.apply_symm_apply v)
        _ ≤ 123 := hd)
  rw [Finset.card_image_of_injective s hf] at hb
  simpa only [(encoding_scalars h).2.1] using hb

theorem comparison_cint {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) :
    (model A).cmp.Cint = (2*(model A).cmp.Rint+1)^3 := by
  rw [(encoding_scalars h).1, (encoding_scalars h).2.1]

end SFLean.Full.W.F2LTO026
