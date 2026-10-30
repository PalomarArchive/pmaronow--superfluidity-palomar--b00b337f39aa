module

-- Reused proof work from RTW076.
public import SFLean.Full.Routes.Fix.Reuse.RTW076.Paths

@[expose] public section

noncomputable section

open SFLean.Full.Routes
open scoped Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW076

lemma rangeAdj_symm {x y : Vertex} (h : rangeAdj 1 x y) : rangeAdj 1 y x :=
  (rangeAdj_iff y x).mpr (OAI.HardSphere.Lattice.starStep_symm ((rangeAdj_iff x y).mp h))

lemma face_symm {x y : Vertex} (h : face x y) : face y x :=
  (face_iff y x).mpr (OAI.HardSphere.Lattice.nearestStep_symm ((face_iff x y).mp h))

lemma face_dist {x y : Vertex} (h : face x y) : Routes.dist x y = 1 :=
  (dist_one_iff x y).mpr (OAI.HardSphere.Lattice.nearestStep_star ((face_iff x y).mp h))

lemma closure_symm {A : Type*} {r : A → A → Prop}
    (hs : ∀ a b, r a b → r b a) {a b : A} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a :=
  Relation.ReflTransGen.mono (fun x y hxy => hs y x hxy) b a
    (Relation.ReflTransGen.swap b a h)

lemma reaches_symm {B : Set Vertex} {x y : Vertex} (h : reaches 1 B x y) :
    reaches 1 B y x := by
  refine ⟨h.2.1, h.1, ?_⟩
  exact closure_symm (fun _ _ he => ⟨he.2.1, he.1, rangeAdj_symm he.2.2⟩) h.2.2

lemma component_path {B : Set Vertex} {x y : Vertex} (hx : x ∈ B)
    (hy : y ∈ component 1 B x) :
    Relation.ReflTransGen (fun a b => a ∈ component 1 B x ∧
      b ∈ component 1 B x ∧ rangeAdj 1 a b) x y := by
  obtain ⟨hx', hy', ht⟩ := hy
  clear hx' hy'
  induction ht with
  | refl => exact .refl
  | @tail a b hab he ih =>
    exact ih.tail ⟨⟨hx, he.1, hab⟩, ⟨hx, he.2.1, hab.tail he⟩, he.2.2⟩

lemma component_connected {B : Set Vertex} {x : Vertex} (hx : x ∈ B) :
    connected 1 (component 1 B x) := by
  refine ⟨⟨x, hx, hx, .refl⟩, ?_⟩
  intro a ha b hb
  refine ⟨ha, hb, ?_⟩
  have hrev := closure_symm
    (fun _ _ he => ⟨he.2.1, he.1, rangeAdj_symm he.2.2⟩) (component_path hx ha)
  exact hrev.trans (component_path hx hb)

lemma shell_good {B : Set Vertex} {x : Vertex} (hx : x ∈ B) :
    shell (component 1 B x) ⊆ Bᶜ := by
  rintro z ⟨hz, y, hy, hzy⟩ hzb
  apply hz.1
  refine ⟨hx, hzb, hy.2.2.tail ⟨hy.2.1, hzb, ?_⟩⟩
  exact (rangeAdj_iff y z).mpr
    (OAI.HardSphere.Lattice.starStep_symm ((dist_one_iff z y).mp hzy))

lemma nnReach_symm {S : Set Vertex} {a b : Vertex} (h : nnReach S a b) :
    nnReach S b a := by
  refine ⟨h.2.1, h.1, ?_⟩
  exact closure_symm (fun _ _ he => ⟨he.2.1, he.1, face_symm he.2.2⟩) h.2.2

lemma exterior_of_reach {C : Set Vertex} {a b : Vertex}
    (ha : a ∈ exterior C) (h : nnReach Cᶜ a b) : b ∈ exterior C := by
  refine ⟨h.2.1, ha.2.mono ?_⟩
  intro z hz
  exact ⟨h.2.1, hz.2.1, (nnReach_symm h).2.2.trans hz.2.2⟩

lemma reach_of_path {S : Set Vertex} {a b : Vertex} {W : List Vertex}
    (h : pathIn S a b W) : nnReach S a b := by
  have hn : W ≠ [] := by intro he; simpa [he] using h.2.1
  have ha : W.head hn = a := List.head_of_head?_eq_some h.2.1
  have hb : W.getLast hn = b := List.getLast_of_getLast?_eq_some h.2.2.1
  have hc := (openWalk_iff_chain W).mp h.1
  have hc' : W.IsChain (fun x y => x ∈ S ∧ y ∈ S ∧ face x y) :=
    hc.imp_of_mem_imp (fun x y hx hy hxy => ⟨h.2.2.2 hx, h.2.2.2 hy, hxy⟩)
  refine ⟨h.2.2.2 (List.mem_of_head? h.2.1), h.2.2.2 (List.mem_of_getLast? h.2.2.1), ?_⟩
  simpa only [ha, hb] using List.relationReflTransGen_of_exists_isChain W hc' hn

lemma replace_block {P M Q N : List Vertex}
    (h : (P ++ M ++ Q).IsChain face) (hN : N.IsChain face)
    (hh : N.head? = M.head?) (hl : N.getLast? = M.getLast?) :
    (P ++ N ++ Q).IsChain face ∧
      (P ++ N ++ Q).head? = (P ++ M ++ Q).head? ∧
      (P ++ N ++ Q).getLast? = (P ++ M ++ Q).getLast? := by
  have hPM := (List.isChain_append.mp h).1
  have hP := (List.isChain_append.mp hPM).1
  have hQ := (List.isChain_append.mp h).2.1
  have hPN : (P ++ N).IsChain face := hP.append hN (by
    rw [hh]
    exact (List.isChain_append.mp hPM).2.2)
  refine ⟨hPN.append hQ ?_, ?_, ?_⟩
  · simpa only [List.getLast?_append, hl] using (List.isChain_append.mp h).2.2
  · simp only [List.head?_append, hh]
  · simp only [List.getLast?_append, hl]

lemma middle_decomposition (W : List Vertex) {m n : ℕ} (hmn : m ≤ n) :
    W.take m ++ (W.drop m).take (n + 1 - m) ++ W.drop (n + 1) = W := by
  rw [List.take_drop, Nat.add_sub_of_le (by omega : m ≤ n + 1)]
  have ht : (W.take (n + 1)).take m = W.take m := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  rw [← ht]
  rw [List.take_append_drop, List.take_append_drop]

lemma middle_endpoints (W : List Vertex) {m n : ℕ} (hmn : m ≤ n) (hn : n < W.length) :
    ((W.drop m).take (n + 1 - m)).head? = some (atCell W m) ∧
      ((W.drop m).take (n + 1 - m)).getLast? = some (atCell W n) := by
  have hm : m < W.length := hmn.trans_lt hn
  constructor
  · rw [List.head?_eq_getElem?, List.getElem?_take_of_lt (by omega)]
    simp [List.getElem?_drop, atCell, hm]
  · rw [List.getLast?_eq_getElem?]
    have hlen : ((W.drop m).take (n + 1 - m)).length = n + 1 - m := by
      simp only [List.length_take, List.length_drop]
      omega
    rw [hlen, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    have he : m + (n + 1 - m - 1) = n := by omega
    simp [he, atCell, hn]

lemma replace_arc {W N : List Vertex} {m n : ℕ} (hW : openWalk W)
    (hmn : m ≤ n) (hn : n < W.length)
    (hN : openWalk N) (hh : N.head? = some (atCell W m))
    (hl : N.getLast? = some (atCell W n)) :
    openWalk (W.take m ++ N ++ W.drop (n + 1)) ∧
      (W.take m ++ N ++ W.drop (n + 1)).head? = W.head? ∧
      (W.take m ++ N ++ W.drop (n + 1)).getLast? = W.getLast? := by
  have he := middle_decomposition W hmn
  have hmid := middle_endpoints W hmn hn
  have hc : (W.take m ++ (W.drop m).take (n + 1 - m) ++ W.drop (n + 1)).IsChain face := by
    rw [he]
    exact (openWalk_iff_chain W).mp hW
  have hr := replace_block hc ((openWalk_iff_chain N).mp hN)
    (hh.trans hmid.1.symm) (hl.trans hmid.2.symm)
  rw [he] at hr
  exact ⟨(openWalk_iff_chain _).mpr hr.1, hr.2⟩

end SFLean.Full.Routes.Fix.Reuse.RTW076
