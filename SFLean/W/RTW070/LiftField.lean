module

public import SFLean.W.RTW070.Initial

@[expose] public section

noncomputable section
open scoped Classical
namespace SFLean.Full.W.RTW070
open SFLean.Full.Routes

theorem cyclic_one_bound {K : ℕ} (hK : 3 ≤ K) (u v : ZMod K) (h : v = u+1) :
    min (Nat.dist u.val v.val) (K-Nat.dist u.val v.val) ≤ 1 := by
  letI : NeZero K := ⟨by omega⟩
  have hu := ZMod.val_lt u
  have hv : v.val = (u.val+1)%K := by
    rw [h, ZMod.val_add, ZMod.val_one'' (by omega : K ≠ 1)]
  by_cases hs : u.val+1 < K
  · rw [Nat.mod_eq_of_lt hs] at hv
    rw [hv, Nat.dist_eq_sub_of_le (by omega)]
    omega
  · have huK : u.val+1 = K := by omega
    rw [huK, Nat.mod_self] at hv
    rw [hv, Nat.dist_zero_right]
    omega

theorem project_coordDist_one {K : ℕ} (hK : 3 ≤ K) (x y : Vertex) (i : Fin 3)
    (hi : (intCoord x i-intCoord y i).natAbs ≤ 1) :
    coordDist (project K x) (project K y) i ≤ 1 := by
  have he : intCoord y i = intCoord x i ∨ intCoord y i = intCoord x i+1 ∨
      intCoord x i = intCoord y i+1 := by omega
  cases K with
  | zero => omega
  | succ k =>
    rcases he with he | he | he
    · have hc : (project (k+1) x).coord i = (project (k+1) y).coord i := by
        exact congrArg (fun z : ℤ => (z : ZMod (k+1))) he.symm
      simp only [coordDist, hc, Nat.dist_self, Nat.zero_min]
      omega
    · apply cyclic_one_bound hK
      change ((intCoord y i : ℤ) : ZMod (k+1)) = (intCoord x i : ZMod (k+1))+1
      rw [he, Int.cast_add, Int.cast_one]
    · rw [coordDist_symm]
      apply cyclic_one_bound hK
      change ((intCoord x i : ℤ) : ZMod (k+1)) = (intCoord y i : ZMod (k+1))+1
      rw [he, Int.cast_add, Int.cast_one]

theorem project_dist_one {K : ℕ} (hK : 3 ≤ K) {x y : Vertex}
    (h : SFLean.Full.Routes.dist x y ≤ 1) :
    SFLean.Full.Routes.dist (project K x) (project K y) ≤ 1 := by
  apply Finset.sup_le
  intro i _
  apply project_coordDist_one hK
  exact (Finset.le_sup (f := coordDist x y) (Finset.mem_univ i)).trans h

theorem component_mono {K r : ℕ} {B C : Set (Cell K)} (hCB : C ⊆ B) (x : Cell K) :
    component r C x ⊆ component r B x := by
  intro y hy
  refine ⟨hCB hy.1, hCB hy.2.1, ?_⟩
  exact Relation.ReflTransGen.mono (fun _ _ h => ⟨hCB h.1, hCB h.2.1, h.2.2⟩) _ _ hy.2.2

theorem component_eq_of_closed_subset {K r : ℕ} {B C : Set (Cell K)}
    (hCB : C ⊆ B) (hclosed : ∀ u ∈ C, ∀ v ∈ B, rangeAdj r u v → v ∈ C)
    {x : Cell K} (hx : x ∈ C) : component r C x = component r B x := by
  apply Set.Subset.antisymm (component_mono hCB x)
  intro y hy
  have hp := hy.2.2
  have hind : ∀ {v}, Relation.ReflTransGen
      (fun a b => a ∈ B ∧ b ∈ B ∧ rangeAdj r a b) x v →
      v ∈ C ∧ Relation.ReflTransGen
        (fun a b => a ∈ C ∧ b ∈ C ∧ rangeAdj r a b) x v := by
    intro v hv
    induction hv with
    | refl => exact ⟨hx, .refl⟩
    | @tail u v huv hstep ih =>
      have hvC := hclosed u ih.1 v hstep.2.1 hstep.2.2
      exact ⟨hvC, ih.2.tail ⟨ih.1, hvC, hstep.2.2⟩⟩
  exact ⟨hx, (hind hp).1, (hind hp).2⟩

theorem lift_field_component : LiftFieldComponentStatement := by
  intro K B C hK _ hC D hD
  obtain ⟨r, hr, hCr⟩ := hC
  obtain ⟨a, ha, hDa⟩ := hD
  have hCB : (C : Set (Cell K)) ⊆ B := by rw [hCr]; exact component_subset
  have haB : a ∈ project K ⁻¹' B := hCB ha
  have hclosed : ∀ u ∈ project K ⁻¹' (C : Set (Cell K)),
      ∀ v ∈ project K ⁻¹' B, rangeAdj 1 u v → v ∈ project K ⁻¹' (C : Set (Cell K)) := by
    intro u hu v hv huv
    change project K v ∈ (C : Set (Cell K))
    change project K u ∈ (C : Set (Cell K)) at hu
    by_cases he : project K u = project K v
    · simpa only [he] using hu
    · have huC : project K u ∈ component 1 B r := by rwa [← hCr]
      rw [hCr]
      exact ⟨hr, hv, huC.2.2.tail ⟨hCB hu, hv, he, project_dist_one hK huv.2⟩⟩
  refine ⟨a, haB, hDa.trans ?_⟩
  exact component_eq_of_closed_subset (B := project K ⁻¹' B)
    (C := project K ⁻¹' (C : Set (Cell K))) (fun _ hx => hCB hx) hclosed ha

theorem windingDetourTermination_of_shell_and_smallLift
    (hshell : ShellPathStatement) (hsmall : SmallLiftStatement) :
    WindingDetourTerminationStatement :=
  windingDetourTermination_of_lifts hshell hsmall lift_field_component

end SFLean.Full.W.RTW070
