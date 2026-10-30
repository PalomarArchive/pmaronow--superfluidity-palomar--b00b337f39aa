module

public import SFLean.W.LNX048.AllocationBasics
public import SFLean.W.LNX048.Sampling

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LNX048
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem labelList_ext {p : Parameters} {L L' : LabelList p}
    (h : L.entries = L'.entries) : L = L' := by
  cases L
  cases L'
  cases h
  rfl

def embeddingList (p : Parameters) (E : Finset (Row p)) (r : ℕ) (f : Fin r ↪ E) :
    LabelList p := ⟨List.ofFn (fun i => (f i).val)⟩

theorem embeddingList_injective (p : Parameters) (E : Finset (Row p)) (r : ℕ) :
    Function.Injective (embeddingList p E r) := by
  intro f g h
  have hh := List.ofFn_inj.mp (congrArg LabelList.entries h)
  apply Function.Embedding.ext
  intro i
  exact Subtype.ext (congrFun hh i)

theorem listChoices_of_entries (p : Parameters) (s : SlabSample p) (v : ActiveCell p)
    (hr : p.groups*p.perCell ≤ (eligibleRows p s v.val).card)
    (L : LabelList p) (hnd : L.entries.Nodup)
    (hlen : L.entries.length = p.groups*p.perCell)
    (hsub : ∀ i ∈ L.entries, i ∈ eligibleRows p s v.val) :
    L ∈ listChoices p s v := by
  obtain ⟨full, hperm, hprefix⟩ := List.subperm_iff.mp
    (hnd.subperm (show L.entries ⊆ (eligibleRows p s v.val).toList from
      fun i hi => Finset.mem_toList.mpr (hsub i hi)))
  obtain ⟨tail, happend⟩ := hprefix.exists_perm_append
  have hfull : (L.entries++tail).Perm (eligibleRows p s v.val).toList :=
    happend.symm.trans hperm
  unfold listChoices
  rw [ite_eq_left hr]
  apply List.mem_toFinset.mpr
  apply List.mem_map.mpr
  refine ⟨L.entries++tail, List.mem_permutations.mpr hfull, ?_⟩
  have ht : (L.entries++tail).take (p.groups*p.perCell) = L.entries := by
    rw [← hlen]
    simp
  cases L
  simpa using congrArg LabelList.mk ht

theorem embeddingList_mem (p : Parameters) (s : SlabSample p) (v : ActiveCell p)
    (hr : p.groups*p.perCell ≤ (eligibleRows p s v.val).card)
    (f : Fin (p.groups*p.perCell) ↪ eligibleRows p s v.val) :
    embeddingList p (eligibleRows p s v.val) (p.groups*p.perCell) f ∈ listChoices p s v := by
  apply listChoices_of_entries p s v hr
  · exact List.nodup_ofFn.mpr (Subtype.val_injective.comp f.injective)
  · exact List.length_ofFn
  · intro i hi
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hi
    exact (f k).property

theorem embeddingList_image (p : Parameters) (s : SlabSample p) (v : ActiveCell p)
    (hr : p.groups*p.perCell ≤ (eligibleRows p s v.val).card) :
    Finset.univ.image (embeddingList p (eligibleRows p s v.val) (p.groups*p.perCell)) =
      listChoices p s v := by
  ext L
  constructor
  · intro hL
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hL
    exact embeddingList_mem p s v hr f
  · intro hL
    obtain ⟨hnd, hlen, hsub⟩ := listChoices_entries p s v L hL
    have hlen' : L.entries.length = p.groups*p.perCell := by
      unfold listChoices at hL
      rw [ite_eq_left hr] at hL
      obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hL)
      rw [List.length_take, (List.mem_permutations.mp hls).length_eq,
        Finset.length_toList, min_eq_left hr]
    let f : Fin (p.groups*p.perCell) ↪ eligibleRows p s v.val :=
      { toFun := fun i => ⟨L.entries.get (Fin.cast hlen'.symm i),
          hsub _ (List.get_mem _ _)⟩
        inj' := by
          intro i j hij
          have hh := hnd.get_inj_iff.mp (congrArg Subtype.val hij)
          exact Fin.ext (congrArg (fun k : Fin L.entries.length => k.val) hh) }
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ _, ?_⟩
    apply labelList_ext
    apply List.ext_getElem
    · simp [embeddingList, hlen']
    · intro i hi hi'
      simp [embeddingList, f]

theorem listLaw_eq_uniform_embeddings (p : Parameters) (s : SlabSample p) (v : ActiveCell p)
    (hr : p.groups*p.perCell ≤ (eligibleRows p s v.val).card) :
    let U := Fin (p.groups*p.perCell) ↪ eligibleRows p s v.val
    let _ : Nonempty U := Function.Embedding.nonempty_of_card_le (by simpa using hr)
    ∀ A : Set (LabelList p), listLaw p s v A = (PMF.uniformOfFintype U).toOuterMeasure
      ((embeddingList p (eligibleRows p s v.val) (p.groups*p.perCell)) ⁻¹' A) := by
  dsimp only
  let U := Fin (p.groups*p.perCell) ↪ eligibleRows p s v.val
  let : Nonempty U := Function.Embedding.nonempty_of_card_le (by simpa [U] using hr)
  let F := embeddingList p (eligibleRows p s v.val) (p.groups*p.perCell)
  have himage : Finset.univ.image F = listChoices p s v := embeddingList_image p s v hr
  have hinj : Function.Injective F := embeddingList_injective p _ _
  have hcard : (listChoices p s v).card = Fintype.card U := by
    rw [← himage, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  intro A
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  rw [PMF.toOuterMeasure_apply_fintype]
  simp only [listLaw, Measure.smul_apply, Measure.coe_finsetSum,
    Finset.sum_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  rw [hcard, ← himage, Finset.sum_image hinj.injOn]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  simp only [Set.indicator_apply, Set.mem_preimage]
  split <;> simp_all [U]

theorem ofFn_block {X : Type*} (r off M : ℕ) (h : off+M ≤ r) (f : Fin r → X) :
    ((List.ofFn f).drop off).take M =
      List.ofFn (fun k : Fin M => f ⟨off+k.val, by omega⟩) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro i hi hi'
    simp

theorem ofFn_marks_count {X : Type*} [DecidableEq X] (M : ℕ) (f : Fin M ↪ X)
    (marks : Finset X) :
    ((List.ofFn f).toFinset ∩ marks).card =
      (Finset.univ.filter (fun k => f k ∈ marks)).card := by
  have heq : (List.ofFn f).toFinset ∩ marks =
      (Finset.univ.filter (fun k => f k ∈ marks)).image f := by
    ext i
    simp only [Finset.mem_inter, List.mem_toFinset, List.mem_ofFn,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨k, rfl⟩, hk⟩
      exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, rfl⟩, hk⟩
  rw [heq, Finset.card_image_of_injective _ f.injective]

theorem restricted_marks_card {p : Parameters} (E marks : Finset (Row p)) :
    (Finset.univ.filter (fun i : E => i.val ∈ marks)).card = (E ∩ marks).card := by
  let B := Finset.univ.filter (fun i : E => i.val ∈ marks)
  have heq : B.image Subtype.val = E ∩ marks := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_inter.mpr ⟨j.property, (Finset.mem_filter.mp hj).2⟩
    · intro hi
      obtain ⟨hiE, hiM⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_image.mpr ⟨⟨i, hiE⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiM⟩, rfl⟩
  rw [← heq, Finset.card_image_of_injective _ Subtype.val_injective]

theorem listLaw_block_chernoff (p : Parameters) (s : SlabSample p) (v : ActiveCell p)
    (hr : p.groups*p.perCell ≤ (eligibleRows p s v.val).card)
    (off : ℕ) (hblock : off+p.perCell ≤ p.groups*p.perCell)
    (marks : Finset (Row p)) (f : ℝ) (hf : f ∈ Icc (0 : ℝ) 1)
    (hmarks : f*(eligibleRows p s v.val).card ≤
      (((eligibleRows p s v.val) ∩ marks).card : ℝ)) :
    listLaw p s v {L | ((((L.entries.drop off).take p.perCell).toFinset ∩ marks).card : ℝ) <
      f*p.perCell/2} ≤ ENNReal.ofReal (Real.exp (-f*p.perCell/8)) := by
  by_cases hzero : p.perCell = 0
  · simp [hzero]
  have hM : 0 < p.perCell := Nat.pos_of_ne_zero hzero
  let E := eligibleRows p s v.val
  let U := Fin (p.groups*p.perCell) ↪ E
  let : Nonempty U := Function.Embedding.nonempty_of_card_le (by simpa [U, E] using hr)
  let : Nonempty E := by
    rw [Finset.nonempty_coe_sort]
    apply Finset.card_pos.mp
    dsimp only [E]
    omega
  let B := Finset.univ.filter (fun i : E => i.val ∈ marks)
  let q : Fin p.perCell ↪ Fin (p.groups*p.perCell) :=
    { toFun := fun k => ⟨off+k.val, by omega⟩
      inj' := by
        intro i j hij
        apply Fin.ext
        have h := congrArg Fin.val hij
        dsimp at h
        omega }
  let : Nonempty (Fin p.perCell ↪ E) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_fin, Fintype.card_coe]
    dsimp [E]
    omega)
  let T : Set (Fin p.perCell ↪ E) :=
    {u | ((Finset.univ.filter (fun k => u k ∈ B)).card : ℝ) < f*p.perCell/2}
  have hrestrict := OAI.HardSphere.Sampling.embedding_restriction_uniform (V := E) q
  have hprob := congrArg (fun P : PMF (Fin p.perCell ↪ E) => P.toOuterMeasure T) hrestrict
  rw [PMF.toOuterMeasure_map_apply] at hprob
  have hcount (u : U) :
      ((((embeddingList p E (p.groups*p.perCell) u).entries.drop off).take p.perCell).toFinset ∩ marks).card =
        (Finset.univ.filter (fun k => (q.trans u) k ∈ B)).card := by
    change ((((List.ofFn (fun k => (u k).val)).drop off).take p.perCell).toFinset ∩ marks).card = _
    rw [ofFn_block _ _ _ hblock]
    let F : Fin p.perCell ↪ Row p := (q.trans u).trans ⟨Subtype.val, Subtype.val_injective⟩
    change ((List.ofFn F).toFinset ∩ marks).card = _
    rw [ofFn_marks_count]
    congr 1
    ext k
    simp [F, B]
  have hevent :
      (embeddingList p E (p.groups*p.perCell)) ⁻¹'
        {L | ((((L.entries.drop off).take p.perCell).toFinset ∩ marks).card : ℝ) < f*p.perCell/2} =
      (fun u : U => q.trans u) ⁻¹' T := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, hcount]
  have hmarks' : f*Fintype.card E ≤ (B.card : ℝ) := by
    simpa only [B, Fintype.card_coe, restricted_marks_card, E] using hmarks
  calc
    _ = (PMF.uniformOfFintype U).toOuterMeasure
        ((embeddingList p E (p.groups*p.perCell)) ⁻¹'
          {L | ((((L.entries.drop off).take p.perCell).toFinset ∩ marks).card : ℝ) < f*p.perCell/2}) :=
      listLaw_eq_uniform_embeddings p s v hr _
    _ = (PMF.uniformOfFintype (Fin p.perCell ↪ E)).toOuterMeasure T := by
      rw [hevent]
      exact hprob
    _ ≤ _ := by
      simpa only [T, B, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.card_fin]
        using uniform_marked_chernoff
        (A := Fin p.perCell) (V := E) B f hf hmarks'

theorem listLaw_group_chernoff (p : Parameters) (s : SlabSample p) (v : ActiveCell p)
    (hr : p.groups*p.perCell ≤ (eligibleRows p s v.val).card)
    (a : ℕ) (ha : a ∈ Finset.Icc 1 p.groups)
    (marks : Finset (Row p)) (f : ℝ) (hf : f ∈ Icc (0 : ℝ) 1)
    (hmarks : f*(eligibleRows p s v.val).card ≤
      (((eligibleRows p s v.val) ∩ marks).card : ℝ)) :
    listLaw p s v {L | ((((L.entries.drop ((a-1)*p.perCell)).take p.perCell).toFinset ∩ marks).card : ℝ) <
      f*p.perCell/2} ≤ ENNReal.ofReal (Real.exp (-f*p.perCell/8)) := by
  have ha' := Finset.mem_Icc.mp ha
  have hblock : (a-1)*p.perCell+p.perCell ≤ p.groups*p.perCell := by
    calc
      _ = a*p.perCell := by rw [← Nat.add_one_mul, Nat.sub_add_cancel ha'.1]
      _ ≤ _ := Nat.mul_le_mul_right _ ha'.2
  exact listLaw_block_chernoff p s v hr _ hblock marks f hf hmarks

end SFLean.Full.W.LNX048
