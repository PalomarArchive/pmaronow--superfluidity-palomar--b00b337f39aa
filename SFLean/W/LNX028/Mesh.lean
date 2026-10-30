module

public import SFLean.W.LNX028.Bridge

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.LNX028

open SFLean.Full.NCRI
open SFLean.Full.NCRI.Local
open OAI.HardSphere.Bridge (meshRemainder)

theorem radius_pos (p : Parameters) (hp : standing p) : 0 < r p := by
  rcases hp with ⟨_, hs, _, _, hD, ha, _⟩
  exact div_pos (lt_of_lt_of_le (by linarith [hs.1.1]) ha.1) (by linarith)

theorem mesh_pos (p : Parameters) (hp : standing p) : 0 < halfMesh p := by
  exact Nat.ceil_pos.2 (div_pos p.t.property (sq_pos_of_pos (radius_pos p hp)))

def meshIndex (p : Parameters) (q : ℕ) (hq : q < halfMesh p) : Fin (2*halfMesh p) :=
  ⟨q, by omega⟩

theorem mesh_start_val (p : Parameters) (q : ℕ) (hq : q < halfMesh p) :
    (OAI.HardSphere.PathCutoff.meshTime (meshIndex p q hq) 0).val = (q : ℝ)/(2*(halfMesh p : ℝ)) := by
  simp [OAI.HardSphere.PathCutoff.meshTime, meshIndex]

theorem mesh_end_val (p : Parameters) (q : ℕ) (hq : q < halfMesh p) :
    (OAI.HardSphere.PathCutoff.meshTime (meshIndex p q hq) 1).val = (q+1 : ℕ)/(2*(halfMesh p : ℝ)) := by
  simp [OAI.HardSphere.PathCutoff.meshTime, meshIndex]

theorem mesh_early (p : Parameters) (q : ℕ) (hq : q < halfMesh p) :
    (OAI.HardSphere.PathCutoff.meshTime (meshIndex p q hq) 0).val ≤ 1/2 := by
  rw [mesh_start_val]
  have hn : (0 : ℝ) < halfMesh p := by exact_mod_cast (Nat.zero_lt_of_lt hq)
  have hqn : (q : ℝ) < halfMesh p := by exact_mod_cast hq
  exact (div_le_iff₀ (by positivity)).2 (by linarith)

theorem mesh_start_mem (p : Parameters) (q : ℕ) (hq : q < halfMesh p) :
    OAI.HardSphere.PathCutoff.meshTime (meshIndex p q hq) 0 ∈ window p q := by
  change _ ≤ _ ∧ _ ≤ _
  rw [mesh_start_val]
  exact ⟨le_rfl, div_le_div_of_nonneg_right (by norm_cast; omega) (by positivity)⟩

theorem mesh_suffix_mem (p : Parameters) (q : ℕ) (hq : q < halfMesh p)
    (u : Time) (hu : u.val ≤ (meshRemainder (meshIndex p q hq)).val) :
    OAI.HardSphere.Wiener.suffixTime (OAI.HardSphere.PathCutoff.meshTime (meshIndex p q hq) 0) u ∈ window p q := by
  let j := meshIndex p q hq
  have hn : (0 : ℝ) < halfMesh p := by exact_mod_cast (Nat.zero_lt_of_lt hq)
  have hs := (OAI.HardSphere.PathCutoff.meshTime j 0).property.2
  have hmul := mul_le_mul_of_nonneg_left hu (sub_nonneg.2 hs)
  rw [OAI.HardSphere.Bridge.mesh_remaining] at hmul
  change (q : ℝ)/(2*(halfMesh p : ℝ)) ≤
      (OAI.HardSphere.PathCutoff.meshTime j 0).val+(1-(OAI.HardSphere.PathCutoff.meshTime j 0).val)*u.val ∧
    (OAI.HardSphere.PathCutoff.meshTime j 0).val+(1-(OAI.HardSphere.PathCutoff.meshTime j 0).val)*u.val ≤
      (q+1 : ℕ)/(2*(halfMesh p : ℝ))
  have he := mesh_start_val p q hq
  change (OAI.HardSphere.PathCutoff.meshTime j 0).val = _ at he
  rw [he] at hmul hs ⊢
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hs) u.property.1)
  · simp only [Nat.cast_mul, Nat.cast_ofNat] at hmul
    calc
      _ ≤ (q : ℝ)/(2*(halfMesh p : ℝ))+1/(2*(halfMesh p : ℝ)) := by linarith
      _ = _ := by push_cast; ring

theorem window_suffix_rep (p : Parameters) (q : ℕ) (hq : q < halfMesh p)
    (s : Time) (hs : s ∈ window p q) :
    ∃ u : Time, u.val ≤ (meshRemainder (meshIndex p q hq)).val ∧
      OAI.HardSphere.Wiener.suffixTime (OAI.HardSphere.PathCutoff.meshTime
        (meshIndex p q hq) 0) u = s := by
  let a := OAI.HardSphere.PathCutoff.meshTime (meshIndex p q hq) 0
  have ha : a.val ≤ 1/2 := mesh_early p q hq
  have hd : 0 < 1-a.val := by linarith
  have hsa : a.val ≤ s.val := by
    rw [show a.val = (q : ℝ)/(2*(halfMesh p : ℝ)) from mesh_start_val p q hq]
    exact hs.1
  let u : Time := ⟨(s.val-a.val)/(1-a.val),
    div_nonneg (sub_nonneg.2 hsa) hd.le,
    (div_le_one hd).2 (by linarith [s.property.2])⟩
  refine ⟨u, ?_, ?_⟩
  · apply (div_le_iff₀ hd).2
    rw [mul_comm, OAI.HardSphere.Bridge.mesh_remaining]
    have hb := hs.2
    rw [show a.val = (q : ℝ)/(2*(halfMesh p : ℝ)) from mesh_start_val p q hq]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    push_cast at hb
    linarith [show (q+1 : ℝ)/(2*(halfMesh p : ℝ)) =
      (q : ℝ)/(2*(halfMesh p : ℝ))+1/(2*(halfMesh p : ℝ)) by ring]
  · apply Subtype.ext
    change a.val+(1-a.val)*((s.val-a.val)/(1-a.val)) = s.val
    field_simp
    ring

theorem mesh_drift (p : Parameters) (hp : standing p) (q : ℕ) (hq : q < halfMesh p) :
    (meshRemainder (meshIndex p q hq)).val * 60 ≤ r p := by
  rcases hp with ⟨_, _, _, _, _, _, _, _, hscale, _⟩
  have hb := OAI.HardSphere.Bridge.meshRemainder_early_bound
    (meshIndex p q hq) (mesh_early p q hq)
  have ht := p.t.property
  have hsmall := hscale.2.2.2.2.1
  change 60 * (p.t.val/(halfMesh p : ℝ))/p.t.val ≤ r p at hsmall
  have he : 60 * (p.t.val/(halfMesh p : ℝ))/p.t.val = 60/(halfMesh p : ℝ) := by
    field_simp
  rw [he] at hsmall
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hb
  have he' : 2/(2*(halfMesh p : ℝ)) = 1/(halfMesh p : ℝ) := by ring
  rw [he'] at hb
  exact (mul_le_mul_of_nonneg_right hb (by norm_num)).trans (by simpa [div_eq_mul_inv, mul_comm] using hsmall)

theorem mesh_scale (p : Parameters) (hp : standing p) (q : ℕ) (hq : q < halfMesh p) :
    (delta p).val*(1-(OAI.HardSphere.PathCutoff.meshTime (meshIndex p q hq) 0).val)*
      (meshRemainder (meshIndex p q hq)).val ≤ r p^2 := by
  have hr := radius_pos p hp
  have hn : (0 : ℝ) < halfMesh p := by exact_mod_cast mesh_pos p hp
  have hc : p.t.val/(r p^2) ≤ (halfMesh p : ℝ) := Nat.le_ceil _
  have hτ : p.t.val/(halfMesh p : ℝ) ≤ r p^2 := by
    apply (div_le_iff₀ hn).2
    exact (div_le_iff₀ (sq_pos_of_pos hr)).1 hc |>.trans_eq (by ring)
  rw [mul_assoc, OAI.HardSphere.Bridge.mesh_remaining]
  convert hτ using 1
  simp only [delta, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem obstacle_increment (p : Parameters) (hp : standing p) (q : ℕ) (hq : q < halfMesh p)
    (z : Path) (hz : ∀ k ∈ Finset.range (halfMesh p), oscillation p z k ≤ D p^(1/12 : ℝ))
    (u : Time) (hu : u.val ≤ (meshRemainder (meshIndex p q hq)).val) :
    ‖(fun c => z (OAI.HardSphere.Wiener.suffixTime (OAI.HardSphere.PathCutoff.meshTime (meshIndex p q hq) 0) u) c) -
      (fun c => z (OAI.HardSphere.Wiener.suffixTime (OAI.HardSphere.PathCutoff.meshTime (meshIndex p q hq) 0) 0) c)‖ ≤
      r p * D p^(1/12 : ℝ) := by
  have hzero : OAI.HardSphere.Wiener.suffixTime (OAI.HardSphere.PathCutoff.meshTime (meshIndex p q hq) 0) 0 =
      OAI.HardSphere.PathCutoff.meshTime (meshIndex p q hq) 0 := by
    apply Subtype.ext
    simp [OAI.HardSphere.Wiener.suffixTime]
  rw [hzero]
  have hbounded : Bornology.IsBounded (z '' window p q) :=
    (isCompact_range z.continuous).isBounded.subset (Set.image_subset_range _ _)
  have hdiam := Metric.dist_le_diam_of_mem hbounded
    (Set.mem_image_of_mem z (mesh_suffix_mem p q hq u hu))
    (Set.mem_image_of_mem z (mesh_start_mem p q hq))
  have hosc := hz q (Finset.mem_range.2 hq)
  have hr := radius_pos p hp
  have hbound : diameterOn z (window p q) ≤ r p * D p^(1/12 : ℝ) := by
    exact (div_le_iff₀ hr).1 hosc |>.trans_eq (by ring)
  rw [dist_eq_norm] at hdiam
  exact (coordinate_sub_norm_le _ _).trans (hdiam.trans hbound)

end SFLean.Full.W.LNX028
