module

public import SFLean.W.LTX044.Nearby

@[expose] public section

noncomputable section
open Set
open scoped Classical
namespace SFLean.Full.W.LTX044
open SFLean.Full.Torus SFLean.Full.Defs.Paths

theorem inCell_unique (p : SlabParams) (v w : Cell p) (x : Torus (side p))
    (hv : inCell p v x) (hw : inCell p w x) : v = w := by
  let : Fact (0 < (side p).val) := ⟨(side p).property⟩
  funext c
  obtain ⟨a, ha, hxa⟩ := hv c
  obtain ⟨b, hb, hxb⟩ := hw c
  have hvc : ((v c).val : ℝ) + 1 ≤ p.K.val := by
    exact_mod_cast (v c).isLt
  have hwc : ((w c).val : ℝ) + 1 ≤ p.K.val := by
    exact_mod_cast (w c).isLt
  have he : ((v c).val : ℝ) + a = (w c).val + b := by
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (p := (side p).val) (a := -(1/2 : ℝ))
      (x := (v c).val + a) (y := (w c).val + b) ?_ ?_).mp
    · exact hxa.symm.trans hxb
    · change -(1/2 : ℝ) ≤ (v c).val + a ∧
        (v c).val + a < -(1/2 : ℝ) + p.K.val
      constructor <;> linarith [ha.1, ha.2, (Nat.cast_nonneg (v c).val : (0 : ℝ) ≤ _)]
    · change -(1/2 : ℝ) ≤ (w c).val + b ∧
        (w c).val + b < -(1/2 : ℝ) + p.K.val
      constructor <;> linarith [hb.1, hb.2, (Nat.cast_nonneg (w c).val : (0 : ℝ) ≤ _)]
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hn : ((v c).val : ℝ) + 1 ≤ (w c).val := by exact_mod_cast hlt
    linarith [ha.2, hb.1]
  · have hn : ((w c).val : ℝ) + 1 ≤ (v c).val := by exact_mod_cast hlt
    linarith [hb.2, ha.1]

theorem listChoice_properties (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (L : LabelList p) (hL : L ∈ listChoices p s v) :
    L.entries.Nodup ∧ (L.entries.length = p.m * p.M ∨ L.entries = []) ∧
      ∀ i ∈ L.entries, inCell p v (s.1.1 i) ∧ eligible p s i := by
  unfold listChoices at hL
  split_ifs at hL with hn
  · obtain ⟨A, hA, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hL)
    subst L
    have hperm := List.perm_of_mem_permutations hA
    have hlen : A.length = (eligibleRows p s v).card := by
      simpa using hperm.length_eq
    refine ⟨(hperm.nodup_iff.mpr (Finset.nodup_toList _)).take,
      Or.inl ?_, ?_⟩
    · simp only [List.length_take, hlen, Nat.min_eq_left hn]
    · intro i hi
      have hm := hperm.mem_iff.mp (List.mem_of_mem_take hi)
      simpa only [Finset.mem_toList, eligibleRows, Finset.mem_filter,
        Finset.mem_univ, true_and] using hm
  · have he : L = ⟨[]⟩ := Finset.mem_singleton.mp hL
    subst L
    simp

theorem attained_validTables (p : SlabParams) (E : Exposed p) (hE : attained p E) :
    ValidTables p E := by
  obtain ⟨z, hz, rfl⟩ := hE
  have hl (v : Cell p) := listChoice_properties p z.1 v (z.2 v) (hz.2 v)
  refine ⟨fun v => ⟨(hl v).1, (hl v).2.1⟩, ?_, ?_⟩
  · intro v w hne
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hv := ((hl v).2.2 i (List.mem_toFinset.mp hi)).1
    have hw := ((hl w).2.2 i (List.mem_toFinset.mp hj)).1
    exact hne (inCell_unique p v w (z.1.1.1 i) hv hw)
  · intro i hi
    have hm := anchor_mem p (expose p z) i hi
    exact ((hl (anchor p (expose p z) i)).2.2 i hm).1

end SFLean.Full.W.LTX044
