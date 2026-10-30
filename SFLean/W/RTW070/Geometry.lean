module

public import SFLean.W.RTW070.Splice
public import Mathlib.Data.List.Pairwise

@[expose] public section

noncomputable section
open scoped Classical
namespace SFLean.Full.W.RTW070
open SFLean.Full.Routes

theorem coordDist_symm {K : ℕ} (x y : Cell K) (i : Fin 3) :
    coordDist x y i = coordDist y x i := by
  cases K with
  | zero => dsimp [coordDist]; omega
  | succ K => simp only [coordDist, Nat.dist_comm]

theorem dist_symm_all {K : ℕ} (x y : Cell K) :
    SFLean.Full.Routes.dist x y = SFLean.Full.Routes.dist y x := by
  exact Finset.sup_congr rfl (fun i _ => coordDist_symm x y i)

theorem rangeAdj_symm {K r : ℕ} {x y : Cell K} (h : rangeAdj r x y) :
    rangeAdj r y x := ⟨h.1.symm, by rw [dist_symm_all]; exact h.2⟩

theorem reaches_trans {K r : ℕ} {B : Set (Cell K)} {x y z : Cell K}
    (hxy : reaches r B x y) (hyz : reaches r B y z) : reaches r B x z :=
  ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩

theorem reaches_symm {K r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (h : reaches r B x y) : reaches r B y x := by
  refine ⟨h.2.1, h.1, ?_⟩
  have hp := h.2.2
  clear h
  induction hp using Relation.ReflTransGen.trans_induction_on with
  | refl => exact .refl
  | single h => exact .single ⟨h.2.1, h.1, rangeAdj_symm h.2.2⟩
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

theorem component_eq_of_mem {K r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (hy : y ∈ component r B x) : component r B y = component r B x := by
  ext z
  exact ⟨fun hz => reaches_trans hy hz, fun hz => reaches_trans (reaches_symm hy) hz⟩

theorem component_connected {K r : ℕ} {B : Set (Cell K)} {x : Cell K} (hx : x ∈ B) :
    connected r (component r B x) := by
  refine ⟨⟨x, component_self hx⟩, ?_⟩
  intro y hy z hz
  have he := component_eq_of_mem hy
  have hp : z ∈ component r B y := by rwa [he]
  refine ⟨hy, hz, ?_⟩
  have hs : ∀ u v, u ∈ B ∧ v ∈ B ∧ rangeAdj r u v →
      u ∈ component r B x → v ∈ component r B x := by
    intro u v huv hu
    exact ⟨hx, huv.2.1, hu.2.2.tail huv⟩
  have hind : ∀ {u v}, Relation.ReflTransGen
      (fun a b => a ∈ B ∧ b ∈ B ∧ rangeAdj r a b) u v →
      u ∈ component r B x → Relation.ReflTransGen
      (fun a b => a ∈ component r B x ∧ b ∈ component r B x ∧ rangeAdj r a b) u v := by
    intro u v h
    induction h with
    | refl => intro _; exact .refl
    | @tail b c hbc hstep ih =>
      intro hu
      have hb : b ∈ component r B x := ⟨hx, hstep.1, hu.2.2.trans hbc⟩
      exact (ih hu).tail ⟨hb, hs _ _ hstep hb, hstep.2.2⟩
  exact hind hp.2.2 hy

theorem face_symm {K : ℕ} {x y : Cell K} (h : face x y) : face y x := by
  obtain ⟨i, hi, hrest⟩ := h
  exact ⟨i, (coordDist_symm y x i).trans hi, fun j hj => (hrest j hj).symm⟩

theorem face_dist_one {x y : Vertex} (h : face x y) : SFLean.Full.Routes.dist x y = 1 := by
  obtain ⟨i, hi, hrest⟩ := h
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    by_cases hj : j = i
    · subst j; exact hi.le
    · simp [coordDist, hrest j hj]
  · exact hi ▸ (Finset.le_sup (f := coordDist x y) (Finset.mem_univ i))

theorem nnReach_symm {C : Set Vertex} {x y : Vertex} (h : nnReach C x y) :
    nnReach C y x := by
  refine ⟨h.2.1, h.1, ?_⟩
  have hp := h.2.2
  clear h
  induction hp using Relation.ReflTransGen.trans_induction_on with
  | refl => exact .refl
  | single h => exact .single ⟨h.2.1, h.1, face_symm h.2.2⟩
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

theorem nnReach_trans {C : Set Vertex} {x y z : Vertex}
    (hxy : nnReach C x y) (hyz : nnReach C y z) : nnReach C x z :=
  ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩

theorem exterior_of_nnReach {C : Set Vertex} {x y : Vertex}
    (hx : x ∈ exterior C) (hxy : nnReach Cᶜ x y) : y ∈ exterior C := by
  refine ⟨hxy.2.1, hx.2.mono ?_⟩
  intro z hz
  exact nnReach_trans (nnReach_symm hxy) hz

theorem nnReach_of_walk {D : Set Vertex} {W : List Vertex} {a b : Vertex}
    (hW : openWalk W) (hD : cells W ⊆ D)
    (ha : W.head? = some a) (hb : W.getLast? = some b) : nnReach D a b := by
  induction W generalizing a b with
  | nil => simp at ha
  | cons x W ih =>
    have hax : x = a := Option.some.inj ha
    subst a
    cases W with
    | nil =>
      have hbx : x = b := Option.some.inj hb
      subst b
      exact ⟨hD (by simp [cells]), hD (by simp [cells]), .refl⟩
    | cons y L =>
      have hc := (openWalk_iff_isChain _).mp hW
      have hyb := ih ((openWalk_iff_isChain _).mpr hc.tail)
        (fun z hz => hD (List.mem_cons_of_mem x hz)) rfl (by simpa using hb)
      exact nnReach_trans
        ⟨hD (by simp [cells]), hD (by simp [cells]), .single
          ⟨hD (by simp [cells]), hD (by simp [cells]), hc.rel⟩⟩ hyb

theorem head_take {W : List Vertex} {k : ℕ} (hk : 0 < k) :
    (W.take k).head? = W.head? := by
  cases W <;> cases k <;> simp_all

theorem last_take {W : List Vertex} {k : ℕ} (hk : 0 < k) (hkl : k ≤ W.length) :
    (W.take k).getLast? = some (atCell W (k-1)) := by
  have hki : k-1 < W.length := by omega
  have hk' : k = (k-1)+1 := by omega
  rw [hk', List.take_succ_eq_append_getElem hki]
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
  congr 1
  rw [atCell_eq_getElem W (by omega)]
  congr 1

theorem last_drop {W : List Vertex} {k : ℕ} (hk : k < W.length) :
    (W.drop k).getLast? = W.getLast? := by
  induction k generalizing W with
  | zero => rfl
  | succ k ih =>
    cases W with
    | nil => simp at hk
    | cons x W =>
      rw [List.drop_succ_cons, ih (by simpa using hk)]
      cases W with
      | nil => simp at hk
      | cons y L => rfl

theorem last_component_max {B : Set Vertex} {W : List Vertex} {k : ℕ}
    {ks : List ℕ} (h : badIndices B W = k :: ks) :
    let C := component 1 B (atCell W k)
    let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
    ∀ i < W.length, atCell W i ∈ C → i ≤ j := by
  intro C j i hi hiC
  let L := (List.range W.length).filter fun l => atCell W l ∈ C
  have him : i ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simpa using hiC⟩
  have hL : L ≠ [] := List.ne_nil_of_mem him
  have hsort : L.Pairwise (· ≤ ·) :=
    (List.pairwise_lt_range.filter _).imp (fun h => le_of_lt h)
  have hil := hsort.rel_getLast him
  change i ≤ L.getLast?.getD k
  rw [List.getLast?_eq_some_getLast hL]
  exact hil

theorem splice_shell_endpoints {B : Set Vertex} {W : List Vertex}
    {k : ℕ} {ks : List ℕ} {a b : Vertex} (h : badIndices B W = k :: ks)
    (hW : openWalk W) (ha : W.head? = some a) (hb : W.getLast? = some b)
    (haB : a ∉ B) (hbB : b ∉ B)
    (haext : a ∈ exterior (component 1 B (atCell W k)))
    (hbext : b ∈ exterior (component 1 B (atCell W k))) :
    let C := component 1 B (atCell W k)
    let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
    atCell W (k-1) ∈ shell C ∧ atCell W (j+1) ∈ shell C := by
  let C := component 1 B (atCell W k)
  let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
  have hk := first_bad h
  have hj := last_component_index h
  have hhead : ∀ x ∈ W.head?, x ∉ B := by simp only [ha, Option.mem_some_iff]; rintro x rfl; exact haB
  have hlast : ∀ x ∈ W.getLast?, x ∉ B := by simp only [hb, Option.mem_some_iff]; rintro x rfl; exact hbB
  have hin := splice_indices_interior h hhead hlast
  have hc := (openWalk_iff_isChain W).mp hW
  have hpre : cells (W.take k) ⊆ Cᶜ := by
    intro x hx hxC
    exact take_before_first_bad h le_rfl hx (component_subset hxC)
  have hp := nnReach_of_walk ((openWalk_iff_isChain _).mpr (hc.take k)) hpre
    ((head_take hin.1).trans ha) (last_take hin.1 hk.1.le)
  have hsuf : cells (W.drop (j+1)) ⊆ Cᶜ := by
    intro x hx hxC
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hiW : j+1+i < W.length := by simp only [List.length_drop] at hi; omega
    have hix : atCell W (j+1+i) ∈ C := by
      simpa only [List.getElem_drop, atCell_eq_getElem W hiW] using hxC
    have hle := last_component_max h (j+1+i) hiW hix
    change j+1+i ≤ j at hle
    omega
  have hsh : (W.drop (j+1)).head? = some (atCell W (j+1)) := by
    rw [List.head?_eq_getElem?, List.getElem?_drop]
    simpa only [Nat.add_zero] using getElem?_eq_some_atCell W hin.2
  have hs := nnReach_of_walk ((openWalk_iff_isChain _).mpr (hc.drop (j+1))) hsuf
    hsh ((last_drop hin.2).trans hb)
  have hkpred : k-1+1 = k := by omega
  refine ⟨⟨exterior_of_nnReach haext hp, atCell W k, component_self hk.2.1, ?_⟩,
    ⟨exterior_of_nnReach hbext (nnReach_symm hs), atCell W j, hj.2.2, ?_⟩⟩
  · have hface := hW (k-1) (by omega)
    rw [hkpred] at hface
    exact face_dist_one hface
  · rw [integer_dist_symm]
    exact face_dist_one (hW j hin.2)

theorem shell_path_of_statement (hs : ShellPathStatement) {C : Set Vertex}
    (hfin : C.Finite) (hconn : connected 1 C) {a b : Vertex}
    (ha : a ∈ shell C) (hb : b ∈ shell C) :
    pathIn (shell C) a b (shellPath C a b) := by
  let F := hfin.toFinset
  have he : (F : Set Vertex) = C := hfin.coe_toFinset
  have hF : connected 1 (F : Set Vertex) := by rwa [he]
  have haF : a ∈ shell (F : Set Vertex) := by rwa [he]
  have hbF : b ∈ shell (F : Set Vertex) := by rwa [he]
  simpa only [he] using (hs F hF a haF b hbF).1

theorem detour_correct (hs : ShellPathStatement) (B : Set Vertex) (W : List Vertex)
    {a b : Vertex} (hW : openWalk W) (ha : W.head? = some a) (hb : W.getLast? = some b)
    (hcomp : ∀ z ∈ W, z ∈ B → (component 1 B z).Finite ∧
      a ∈ exterior (component 1 B z) ∧ b ∈ exterior (component 1 B z)) :
    openWalk (detour B W) ∧ (detour B W).head? = W.head? ∧
      (detour B W).getLast? = W.getLast? ∧ cells (detour B W) ⊆ Bᶜ := by
  have haB : a ∉ B := by
    intro hB
    have haW : a ∈ W := List.mem_of_mem_head? ha
    exact (hcomp a haW hB).2.1.1 (component_self hB)
  have hbB : b ∉ B := by
    intro hB
    have hbW : b ∈ W := List.mem_of_mem_getLast? hb
    exact (hcomp b hbW hB).2.2.1 (component_self hB)
  apply detour_correct_of_local_paths B W hW
    (by simp only [ha, Option.mem_some_iff]; rintro x rfl; exact haB)
    (by simp only [hb, Option.mem_some_iff]; rintro x rfl; exact hbB)
  intro V hV hVh hVt hsupport k ks hbad
  have hk := first_bad hbad
  have hzV : atCell V k ∈ V := by
    rw [atCell_eq_getElem V hk.1]
    exact List.getElem_mem hk.1
  have hzW := hsupport _ hzV hk.2.1
  obtain ⟨hfin, haext, hbext⟩ := hcomp _ hzW hk.2.1
  obtain ⟨hpre, hsuf⟩ := splice_shell_endpoints hbad hV
    (hVh.trans ha) (hVt.trans hb) haB hbB haext hbext
  exact shell_path_of_statement hs hfin (component_connected hk.2.1) hpre hsuf

end SFLean.Full.W.RTW070
