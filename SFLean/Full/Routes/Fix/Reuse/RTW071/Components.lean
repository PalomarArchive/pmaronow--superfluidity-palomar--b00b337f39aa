module

-- Reused proof work from RTW071.
public import SFLean.Full.Routes.RouterNodes
public import Mathlib.Data.ZMod.ValMinAbs

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.Routes.Fix.Reuse.RTW071

theorem dist_self {K : ℕ} (x : Cell K) : dist x x = 0 := by
  cases K <;> simp [Routes.dist, coordDist]

theorem dist_symm {K : ℕ} (x y : Cell K) : dist x y = dist y x := by
  cases K with
  | zero =>
    unfold Routes.dist
    congr 1
    funext i
    change (intCoord x i - intCoord y i).natAbs = (intCoord y i - intCoord x i).natAbs
    rw [← Int.natAbs_neg (intCoord y i - intCoord x i), neg_sub]
  | succ k =>
    unfold Routes.dist
    congr 1
    funext i
    change min (Nat.dist _ _) _ = min (Nat.dist _ _) _
    rw [Nat.dist_comm]

theorem reaches_refl {K r : ℕ} {B : Set (Cell K)} {x : Cell K} (hx : x ∈ B) :
    reaches r B x x := ⟨hx, hx, .refl⟩

theorem reaches_trans {K r : ℕ} {B : Set (Cell K)} {x y z : Cell K}
    (hxy : reaches r B x y) (hyz : reaches r B y z) : reaches r B x z :=
  ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩

theorem reaches_symm {K r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (hxy : reaches r B x y) : reaches r B y x := by
  rcases hxy with ⟨hx, hy, h⟩
  refine ⟨hy, hx, ?_⟩
  clear hx hy
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl => exact .refl
  | single h =>
    exact .single ⟨h.2.1, h.1, h.2.2.1.symm,
      by simpa only [SFLean.Full.Routes.Fix.Reuse.RTW071.dist_symm] using h.2.2.2⟩
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

theorem component_subset {K r : ℕ} (B : Set (Cell K)) (x : Cell K) :
    component r B x ⊆ B := fun _ hy => hy.2.1

theorem component_eq_of_mem {K r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (hy : y ∈ component r B x) : component r B y = component r B x := by
  ext z
  constructor
  · exact fun hz => reaches_trans hy hz
  · exact fun hz => reaches_trans (reaches_symm hy) hz

theorem reaches_mono {K r : ℕ} {B C : Set (Cell K)} (hBC : B ⊆ C)
    {x y : Cell K} (hxy : reaches r B x y) : reaches r C x y := by
  refine ⟨hBC hxy.1, hBC hxy.2.1, ?_⟩
  exact Relation.ReflTransGen.mono (fun _ _ h => ⟨hBC h.1, hBC h.2.1, h.2.2⟩) x y hxy.2.2

theorem component_restrict {K r : ℕ} {B C : Set (Cell K)} {x : Cell K}
    (hx : x ∈ B) (hCB : C ⊆ B) (hBC : component r B x ⊆ C) :
    component r C x = component r B x := by
  ext y
  constructor
  · exact reaches_mono hCB
  · intro hy
    refine ⟨hBC (reaches_refl hx), hBC hy, ?_⟩
    rcases hy with ⟨hxB, hyB, h⟩
    clear hxB hyB
    induction h with
    | refl => exact .refl
    | @tail u v hxu huv ih =>
      exact ih.tail ⟨hBC ⟨hx, huv.1, hxu⟩,
        hBC ⟨hx, huv.2.1, hxu.tail huv⟩, huv.2.2⟩

theorem component_connected {K r : ℕ} {B : Set (Cell K)} {x : Cell K} (hx : x ∈ B) :
    connected r (component r B x) := by
  have hre : ∀ z ∈ component r B x, reaches r (component r B x) x z := by
    intro z hz
    rcases hz with ⟨_, hz, h⟩
    refine ⟨reaches_refl hx, ⟨hx, hz, h⟩, ?_⟩
    clear hz
    induction h with
    | refl => exact .refl
    | @tail u v hxu huv ih =>
      exact ih.tail ⟨⟨hx, huv.1, hxu⟩, ⟨hx, huv.2.1, hxu.tail huv⟩, huv.2.2⟩
  exact ⟨⟨x, reaches_refl hx⟩, fun y hy z hz =>
    reaches_trans (reaches_symm (hre y hy)) (hre z hz)⟩

theorem mem_metComponents_iff {K : ℕ} {B : Set (Cell K)} {P : List (Cell K)}
    {C : Set (Cell K)} : C ∈ metComponents B P ↔
      ∃ x ∈ P, x ∈ B ∧ component 1 B x = C := by
  simp [metComponents, and_assoc]

theorem component_mem_metComponents {K : ℕ} {B : Set (Cell K)} {P : List (Cell K)}
    {x : Cell K} (hx : x ∈ P) (hxB : x ∈ B) : component 1 B x ∈ metComponents B P :=
  mem_metComponents_iff.mpr ⟨x, hx, hxB, rfl⟩

theorem shell_good {B C : Set Vertex} (hC : isComponent 1 B C) : shell C ⊆ Bᶜ := by
  rcases hC with ⟨a, ha, rfl⟩
  intro x hx hxB
  rcases hx with ⟨hx, y, hy, hxy⟩
  apply hx.1
  apply reaches_trans hy
  refine ⟨hy.2.1, hxB, .single ⟨hy.2.1, hxB, ?_, ?_⟩⟩
  · intro he
    subst y
    rw [dist_self] at hxy
    exact Nat.zero_ne_one hxy
  · rw [dist_symm]
    exact hxy.le

end SFLean.Full.Routes.Fix.Reuse.RTW071
