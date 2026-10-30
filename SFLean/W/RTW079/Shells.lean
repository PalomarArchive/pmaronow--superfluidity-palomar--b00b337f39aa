module

public import SFLean.W.RTW079.Lattice
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.List.OfFn

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW079

theorem rel_equiv {A D : Type*} (e : A ≃ D) (r : A → A → Prop)
    (s : D → D → Prop) (hs : ∀ a b, r a b ↔ s (e a) (e b)) (a b : A) :
    Relation.ReflTransGen r a b ↔ Relation.ReflTransGen s (e a) (e b) := by
  constructor
  · exact Relation.ReflTransGen.lift e (fun a b h => (hs a b).1 h) a b
  · intro h
    have h' := Relation.ReflTransGen.lift e.symm
      (fun a b h => (hs (e.symm a) (e.symm b)).2 (by simpa using h)) _ _ h
    simpa only [Function.onFun, Equiv.symm_apply_apply] using h'

def latticeFinset (F : Finset Vertex) : Finset (Fin 3 → ℤ) := F.image vertexEquiv

@[simp] theorem mem_latticeFinset (F : Finset Vertex) (x : Vertex) :
    vertexEquiv x ∈ latticeFinset F ↔ x ∈ F := by
  simp [latticeFinset, vertexEquiv.injective.eq_iff]

theorem avoiding_dictionary (F : Finset Vertex) (x y : Vertex) :
    Relation.ReflTransGen (fun a b => a ∉ F ∧ b ∉ F ∧ face a b) x y ↔
    OAI.HardSphere.Lattice.avoidingReach (latticeFinset F) (vertexEquiv x) (vertexEquiv y) := by
  apply rel_equiv vertexEquiv
  intro a b
  simp only [OAI.HardSphere.Lattice.avoidingStep, mem_latticeFinset, face_dictionary]

theorem nnReach_avoiding (F : Finset Vertex) (x y : Vertex) (hx : x ∉ F) :
    nnReach (F : Set Vertex)ᶜ x y ↔
    OAI.HardSphere.Lattice.avoidingReach (latticeFinset F) (vertexEquiv x) (vertexEquiv y) := by
  constructor
  · intro h
    exact (avoiding_dictionary F x y).1 h.2.2
  · intro h
    have h' := (avoiding_dictionary F x y).2 h
    have hy : y ∉ F := by
      induction h' with
      | refl => exact hx
      | tail _ hab _ => exact hab.2.1
    exact ⟨hx, hy, h'⟩

theorem exterior_dictionary (F : Finset Vertex) (x : Vertex) :
    x ∈ exterior (F : Set Vertex) ↔
    vertexEquiv x ∈ OAI.HardSphere.Lattice.exterior (latticeFinset F) := by
  by_cases hx : x ∈ F
  · simp [exterior, OAI.HardSphere.Lattice.exterior, hx]
  · have he : {y | OAI.HardSphere.Lattice.avoidingReach (latticeFinset F)
        (vertexEquiv x) y} = vertexEquiv '' {y | nnReach (F : Set Vertex)ᶜ x y} := by
      ext y
      obtain ⟨y, rfl⟩ := vertexEquiv.surjective y
      simp only [Set.mem_setOf_eq, Set.mem_image, vertexEquiv.injective.eq_iff,
        exists_eq_right, nnReach_avoiding F x y hx]
    simp only [exterior, Set.mem_setOf_eq, Set.mem_compl_iff,
      OAI.HardSphere.Lattice.exterior, mem_latticeFinset, he]
    rw [Set.infinite_image_iff vertexEquiv.injective.injOn]
    rfl

theorem shell_dictionary (F : Finset Vertex) (x : Vertex) :
    x ∈ shell (F : Set Vertex) ↔
    vertexEquiv x ∈ OAI.HardSphere.Lattice.exteriorShell (latticeFinset F) := by
  change (x ∈ exterior (F : Set Vertex) ∧ ∃ y ∈ F, SFLean.Full.Routes.dist x y = 1) ↔ _
  rw [exterior_dictionary]
  constructor
  · rintro ⟨hx, y, hy, hd⟩
    refine ⟨hx, vertexEquiv y, (mem_latticeFinset F y).2 hy, ?_⟩
    apply (range_dictionary y x).1
    refine ⟨?_, by simpa only [dist_symm] using hd.le⟩
    rintro rfl
    simpa [dist_refl] using hd
  · rintro ⟨hx, y, hy, hxy⟩
    obtain ⟨y, rfl⟩ := vertexEquiv.surjective y
    have h := (range_dictionary y x).2 hxy
    refine ⟨hx, y, (mem_latticeFinset F y).1 hy, ?_⟩
    have h0 : SFLean.Full.Routes.dist x y ≠ 0 := fun hzero =>
      h.1 ((dist_zero _ _).1 hzero).symm
    have h1 : SFLean.Full.Routes.dist x y ≤ 1 := by
      simpa only [dist_symm] using h.2
    omega

theorem shell_finite (F : Finset Vertex) : (shell (F : Set Vertex)).Finite := by
  have h := OAI.HardSphere.Lattice.exteriorShell_finite (latticeFinset F)
  exact (h.preimage vertexEquiv.injective.injOn).subset (fun x hx =>
    (shell_dictionary F x).1 hx)

theorem connected_dictionary (F : Finset Vertex) (hF : connected 1 (F : Set Vertex)) :
    OAI.HardSphere.Lattice.starConnected (latticeFinset F : Set (Fin 3 → ℤ)) := by
  intro x hx y hy
  obtain ⟨x, rfl⟩ := vertexEquiv.surjective x
  obtain ⟨y, rfl⟩ := vertexEquiv.surjective y
  have h := (hF.2 x ((mem_latticeFinset F x).1 hx)
    y ((mem_latticeFinset F y).1 hy)).2.2
  apply Relation.ReflTransGen.lift vertexEquiv _ _ _ h
  intro a b hab
  exact ⟨(mem_latticeFinset F a).2 hab.1,
    (mem_latticeFinset F b).2 hab.2.1, (range_dictionary a b).1 hab.2.2⟩

theorem shell_connected (F : Finset Vertex) (hF : connected 1 (F : Set Vertex))
    {a b : Vertex} (ha : a ∈ shell (F : Set Vertex)) (hb : b ∈ shell (F : Set Vertex)) :
    nnReach (shell (F : Set Vertex)) a b := by
  refine ⟨ha, hb, ?_⟩
  apply (rel_equiv vertexEquiv _
    (fun u v => u ∈ OAI.HardSphere.Lattice.exteriorShell (latticeFinset F) ∧
      v ∈ OAI.HardSphere.Lattice.exteriorShell (latticeFinset F) ∧
      OAI.HardSphere.Lattice.nearestStep u v) ?_ a b).2
  · exact OAI.HardSphere.Lattice.exteriorShell_NNConnected (latticeFinset F)
      (connected_dictionary F hF) _ ((shell_dictionary F a).1 ha)
      _ ((shell_dictionary F b).1 hb)
  · intro u v
    simp only [shell_dictionary, face_dictionary]

theorem nnReach_list {C : Set Vertex} {a b : Vertex} (h : nnReach C a b) :
    ∃ W, pathIn C a b W := by
  rcases h with ⟨ha, hb, h⟩
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨[b], by simp [pathIn, openWalk, cells, hb]⟩
  | @head a c hac hcb ih =>
    obtain ⟨W, hW, hhead, hlast, hC⟩ := ih hac.2.1
    refine ⟨a :: W, ?_, by simp, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        have hc : atCell W 0 = c := by
          simp only [atCell, ← List.head?_eq_getElem?, hhead, Option.getD_some]
        change face a (atCell W 0)
        rw [hc]
        exact hac.2.2
      | succ i =>
        simpa only [atCell, List.getElem?_cons_succ] using hW i (by simpa using hi)
    · have hne : W ≠ [] := by intro he; simp [he] at hhead
      simp only [List.getLast?_cons, hlast, Option.getD_some]
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hac.1
      · exact hC hz

def vertexKey (x : Vertex) : Lex (Fin 3 → ℤ) := toLex (vertexEquiv x)

theorem cellLT_key {x y : Vertex} (h : cellLT x y) : vertexKey x < vertexKey y := by
  exact h

theorem list_key {U W : List Vertex} (h : List.Lex cellLT U W) :
    U.map vertexKey < W.map vertexKey := by
  change List.Lex (· < ·) (U.map vertexKey) (W.map vertexKey)
  induction h with
  | nil => exact .nil
  | rel h => exact .rel (cellLT_key h)
  | cons _ ih => exact .cons ih

theorem finite_fixed_lists {C : Set Vertex} (hC : C.Finite) (n : ℕ) :
    {W : List Vertex | W.length = n ∧ cells W ⊆ C}.Finite := by
  letI : Fintype C := hC.fintype
  apply (Set.finite_range (fun f : Fin n → C => (List.ofFn f).map Subtype.val)).subset
  intro W hW
  have hn := hW.1
  subst n
  let f : Fin W.length → C := fun i => ⟨W[i], hW.2 (List.getElem_mem i.isLt)⟩
  refine ⟨f, ?_⟩
  simp only [List.map_ofFn]
  change (List.ofFn fun i : Fin W.length => W[i]) = W
  exact List.ofFn_getElem

theorem shellPath_spec (F : Finset Vertex) (hF : connected 1 (F : Set Vertex))
    {a b : Vertex} (ha : a ∈ shell (F : Set Vertex)) (hb : b ∈ shell (F : Set Vertex)) :
    pathIn (shell (F : Set Vertex)) a b (shellPath (F : Set Vertex) a b) := by
  obtain ⟨P, hP⟩ := nnReach_list (shell_connected F hF ha hb)
  have hex : ∃ n, ∃ W, pathIn (shell (F : Set Vertex)) a b W ∧ W.length = n :=
    ⟨P.length, P, hP, rfl⟩
  let n := Nat.find hex
  let S := {W : List Vertex | pathIn (shell (F : Set Vertex)) a b W ∧ W.length = n}
  have hS : S.Nonempty := Nat.find_spec hex
  have hfin : S.Finite := (finite_fixed_lists (shell_finite F) n).subset
    (fun _ h => ⟨h.2, h.1.2.2.2⟩)
  obtain ⟨W, hW, hmin⟩ := Set.exists_min_image S (fun W => W.map vertexKey) hfin hS
  have hwitness : ∃ W, pathIn (shell (F : Set Vertex)) a b W ∧
      ∀ W', pathIn (shell (F : Set Vertex)) a b W' → W.length ≤ W'.length ∧
        (W.length = W'.length → ¬ List.Lex cellLT W' W) := by
    refine ⟨W, hW.1, ?_⟩
    intro W' hW'
    refine ⟨?_, ?_⟩
    · rw [hW.2]
      exact Nat.find_min' hex ⟨W', hW', rfl⟩
    · intro he hlex
      exact (not_lt_of_ge (hmin W' ⟨hW', he ▸ hW.2⟩)) (list_key hlex)
  exact (Classical.epsilon_spec hwitness).1

end SFLean.Full.W.RTW079
