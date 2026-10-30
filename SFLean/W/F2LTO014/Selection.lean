module

public import SFLean.Full.Fix2.LTOR.SamplingNodes

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.F2LTO014
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem inCell_unique (p : SlabParams) (v w : Cell p) (x : Torus (side p))
    (hv : inCell p v x) (hw : inCell p w x) : v = w := by
  let : Fact (0 < (side p).val) := ⟨(side p).property⟩
  funext j
  obtain ⟨a, ha, hxa⟩ := hv j
  obtain ⟨b, hb, hxb⟩ := hw j
  have hvlo : (0 : ℝ) ≤ (v j).val := Nat.cast_nonneg _
  have hwlo : (0 : ℝ) ≤ (w j).val := Nat.cast_nonneg _
  have hvhi : ((v j).val : ℝ)+1 ≤ p.K.val := by exact_mod_cast (v j).isLt
  have hwhi : ((w j).val : ℝ)+1 ≤ p.K.val := by exact_mod_cast (w j).isLt
  have hva : ((v j).val : ℝ)+a ∈ Ico (-1/2 : ℝ) (-1/2+(side p).val) :=
    ⟨by linarith [ha.1], by dsimp [side]; linarith [ha.2]⟩
  have hwb : ((w j).val : ℝ)+b ∈ Ico (-1/2 : ℝ) (-1/2+(side p).val) :=
    ⟨by linarith [hb.1], by dsimp [side]; linarith [hb.2]⟩
  have he : ((v j).val : ℝ)+a = ((w j).val : ℝ)+b :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico hva hwb).mp (hxa.symm.trans hxb)
  have hlt : (v j).val < (w j).val+1 := by
    exact_mod_cast (show ((v j).val : ℝ) < (w j).val+1 by linarith [ha.1, hb.2])
  have hgt : (w j).val < (v j).val+1 := by
    exact_mod_cast (show ((w j).val : ℝ) < (v j).val+1 by linarith [hb.1, ha.2])
  apply Fin.ext
  omega

theorem listChoices_eligible (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (L : LabelList p) (hL : L ∈ listChoices p s v) (i : Row p)
    (hi : i ∈ L.entries) : i ∈ eligibleRows p s v := by
  unfold listChoices at hL
  split_ifs at hL
  · obtain ⟨l, hl, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hL)
    subst L
    have hperm : l.Perm (eligibleRows p s v).toList := List.mem_permutations.mp hl
    have hil : i ∈ l := List.mem_of_mem_take hi
    simpa using hperm.mem_iff.mp hil
  · have he : L = ⟨[]⟩ := Finset.mem_singleton.mp hL
    subst L
    simp at hi

theorem anchor_eq_source (p : SlabParams) (z : Marked p) (hz : selected p z)
    (v : Cell p) (i : Row p) (hi : i ∈ retained p z.2)
    (hv : inCell p v (z.1.1.1 i)) : anchor p (expose p z) i = v := by
  have hex : ∃ w, i ∈ (z.2 w).entries := by
    obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp hi
    exact ⟨w, List.mem_toFinset.mp hw⟩
  have hmem : i ∈ eligibleRows p z.1 hex.choose :=
    listChoices_eligible p z.1 hex.choose (z.2 hex.choose) (hz.2 hex.choose) i hex.choose_spec
  have hc : inCell p hex.choose (z.1.1.1 i) := (Finset.mem_filter.mp hmem).2.1
  have he : anchor p (expose p z) i = hex.choose := by
    unfold anchor expose
    rw [dif_pos hex]
  exact he.trans (inCell_unique p _ _ _ hc hv)

end SFLean.Full.W.F2LTO014
