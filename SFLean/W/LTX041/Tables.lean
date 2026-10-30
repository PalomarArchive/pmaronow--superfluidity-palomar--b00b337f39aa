module

public import SFLean.Full.Torus.MassNodes

@[expose] public section

noncomputable section
open Set
open scoped Classical

namespace SFLean.Full.W.LTX041

open SFLean.Full.Torus SFLean.Full.Defs.Paths

theorem inCell_unique (p : SlabParams) {v w : Cell p} {x : Torus (side p)}
    (hv : inCell p v x) (hw : inCell p w x) : v = w := by
  let : Fact (0 < (side p).val) := ⟨(side p).property⟩
  funext c
  obtain ⟨u, hu, hvu⟩ := hv c
  obtain ⟨t, ht, hwt⟩ := hw c
  have hvb : ((v c).val : ℝ) + 1 ≤ (p.K.val : ℝ) := by
    exact_mod_cast (v c).isLt
  have hwb : ((w c).val : ℝ) + 1 ≤ (p.K.val : ℝ) := by
    exact_mod_cast (w c).isLt
  have ha : ((v c).val : ℝ) + u ∈ Ico (-(1/2 : ℝ)) (-(1/2 : ℝ) + (side p).val) := by
    dsimp [side]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (v c).val, hu.1, hu.2]
  have hb : ((w c).val : ℝ) + t ∈ Ico (-(1/2 : ℝ)) (-(1/2 : ℝ) + (side p).val) := by
    dsimp [side]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (w c).val, ht.1, ht.2]
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico ha hb).mp (hvu.symm.trans hwt)
  have hlt : ((v c).val : ℝ) < (w c).val + 1 := by linarith [hu.1, hu.2, ht.1, ht.2]
  have hgt : ((w c).val : ℝ) < (v c).val + 1 := by linarith [hu.1, hu.2, ht.1, ht.2]
  have hn : (v c).val < (w c).val + 1 := by exact_mod_cast hlt
  have hm : (w c).val < (v c).val + 1 := by exact_mod_cast hgt
  exact Fin.ext (by omega)

theorem listChoice_properties (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (L : LabelList p) (hL : L ∈ listChoices p s v) :
    L.entries.Nodup ∧ (L.entries.length = p.m * p.M ∨ L.entries = []) ∧
      ∀ i ∈ L.entries, inCell p v (s.1.1 i) ∧ eligible p s i := by
  classical
  unfold listChoices at hL
  split_ifs at hL with hcard
  · obtain ⟨l, hl, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hL)
    subst L
    have hperm := List.perm_of_mem_permutations hl
    refine ⟨(hperm.nodup_iff.mpr (Finset.nodup_toList _)).take, Or.inl ?_, ?_⟩
    · simp only [List.length_take, hperm.length_eq, Finset.length_toList]
      exact Nat.min_eq_left hcard
    · intro i hi
      have himem := hperm.mem_iff.mp (List.mem_of_mem_take hi)
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp himem)).2
  · have he : L = ⟨[]⟩ := Finset.mem_singleton.mp hL
    subst L
    simp

theorem retained_exists_cell (p : SlabParams) (L : Allocation p) (i : Row p)
    (hi : i ∈ retained p L) : ∃ v, i ∈ (L v).entries := by
  simpa only [retained, Finset.mem_biUnion, Finset.mem_univ, true_and,
    List.mem_toFinset] using hi

theorem retained_eligible (p : SlabParams) (z : Marked p) (hz : selected p z)
    (i : Row p) (hi : i ∈ retained p z.2) : eligible p z.1 i := by
  obtain ⟨v, hv⟩ := retained_exists_cell p z.2 i hi
  exact (listChoice_properties p z.1 v (z.2 v) (hz.2 v)).2.2 i hv |>.2

theorem slot_retained_preimage (p : SlabParams) (z : Marked p) (j : Row p)
    (hj : j ∈ slots p (expose p z)) :
    ∃ i ∈ retained p z.2, z.1.2.1.val i = j := by
  obtain ⟨i, hi⟩ := z.1.2.1.property.2 j
  refine ⟨i, ?_, hi⟩
  by_contra hn
  have hs := (Finset.mem_filter.mp hj).2 i (pathOf p z.1 i)
  apply hs
  simp only [expose, ite_eq_right hn, hi]

theorem TableValidityStatement_holds : SFLean.Full.Torus.TableValidityStatement := by
  classical
  intro p _ E hE
  obtain ⟨z, hz, rfl⟩ := hE
  have hchoice := fun v => listChoice_properties p z.1 v (z.2 v) (hz.2 v)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v
    exact ⟨(hchoice v).1, (hchoice v).2.1⟩
  · intro v w hvw
    apply Finset.disjoint_left.mpr
    intro i hiv hiw
    have hv := (hchoice v).2.2 i (List.mem_toFinset.mp hiv)
    have hw := (hchoice w).2.2 i (List.mem_toFinset.mp hiw)
    exact hvw (inCell_unique p hv.1 hw.1)
  · intro i hi
    have hex : ∃ v, i ∈ (z.2 v).entries := retained_exists_cell p z.2 i hi
    have ha : i ∈ (z.2 (anchor p (expose p z) i)).entries := by
      change i ∈ (z.2 (if h : ∃ v, i ∈ (z.2 v).entries then h.choose
        else fun _ => ⟨0, p.K.property⟩)).entries
      rw [dite_eq_left hex]
      exact hex.choose_spec
    exact (hchoice _).2.2 i ha |>.1
  · intro i hi k hki
    exact (retained_eligible p z hz i hi).1 k hki
  · intro j hj l hlj
    obtain ⟨i, hi, hij⟩ := slot_retained_preimage p z j hj
    simpa only [hij, expose] using
      (retained_eligible p z hz i hi).2.1 l (by simpa [hij] using hlj)

end SFLean.Full.W.LTX041
