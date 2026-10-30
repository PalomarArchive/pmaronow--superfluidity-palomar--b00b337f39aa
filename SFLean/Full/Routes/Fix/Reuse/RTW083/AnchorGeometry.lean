module

-- Reused proof work from RTW083.
public import SFLean.Full.Routes.Fix.Reuse.RTW083.Tails
public import Mathlib.Data.Int.Interval

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW083

open SFLean.Full.Routes

theorem coord_le_dist (x y : Vertex) (i : Fin 3) :
    |intCoord x i-intCoord y i| ≤ (dist x y : ℤ) := by
  have h : (x.coord i-y.coord i).natAbs ≤ dist x y :=
    Finset.le_sup (f := coordDist x y) (Finset.mem_univ i)
  have hh : ((intCoord x i-intCoord y i).natAbs : ℤ) ≤ (dist x y : ℤ) := Int.ofNat_le.mpr h
  rwa [Int.natCast_natAbs] at hh

theorem integer_ball_finite (x : Vertex) (d : ℕ) : {y : Vertex | dist x y ≤ d}.Finite := by
  have hi : Function.Injective (Cell.coord (K := 0)) := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact congrArg Cell.mk h
  have hp : {f : Fin 3 → ℤ | ∀ i,
      f i ∈ Set.Icc (intCoord x i - (d:ℤ)) (intCoord x i + (d:ℤ))}.Finite :=
    Set.Finite.pi' fun i => Set.finite_Icc _ _
  apply (hp.preimage hi.injOn).subset
  intro y hy i
  have hd : (dist x y : ℤ) ≤ (d : ℤ) := Int.ofNat_le.mpr hy
  have hh := (coord_le_dist x y i).trans hd
  obtain ⟨hl, hu⟩ := abs_le.mp hh
  change intCoord x i - (d:ℤ) ≤ intCoord y i ∧ intCoord y i ≤ intCoord x i + (d:ℤ)
  constructor <;> linarith

def integerBall (x : Vertex) (d : ℕ) : Finset Vertex := (integer_ball_finite x d).toFinset

theorem mem_integerBall (x y : Vertex) (d : ℕ) : y ∈ integerBall x d ↔ dist x y ≤ d := by
  simp [integerBall]

theorem integerBall_card (hball : BallCountStatement) (x : Vertex) (d : ℕ) :
    (integerBall x d).card ≤ (2*d+1)^3 :=
  hball 0 (Or.inl rfl) d x (integerBall x d) fun y hy => (mem_integerBall x y d).mp hy

theorem box_dist_le_span (C : Finset Vertex) (d : ℕ)
    (hspan : ∀ z ∈ C, ∀ w ∈ C, dist z w ≤ d) (a : Vertex) (ha : a ∈ coordinateBox C)
    (z : Vertex) (hz : z ∈ C) : dist a z ≤ d := by
  apply Finset.sup_le
  intro i _
  obtain ⟨⟨lo, hlo, hloa⟩, ⟨hi, hhi, hahi⟩⟩ := ha i
  have hl : |intCoord z i-intCoord lo i| ≤ (d : ℤ) :=
    (coord_le_dist z lo i).trans (Int.ofNat_le.mpr (hspan z hz lo hlo))
  have hh : |intCoord z i-intCoord hi i| ≤ (d : ℤ) :=
    (coord_le_dist z hi i).trans (Int.ofNat_le.mpr (hspan z hz hi hhi))
  have habs : |intCoord a i-intCoord z i| ≤ (d : ℤ) := by
    obtain ⟨hl1, hl2⟩ := abs_le.mp hl
    obtain ⟨hh1, hh2⟩ := abs_le.mp hh
    apply abs_le.mpr
    constructor <;> linarith
  change (a.coord i-z.coord i).natAbs ≤ d
  apply Int.ofNat_le.mp
  change ((intCoord a i-intCoord z i).natAbs : ℤ) ≤ (d : ℤ)
  rwa [Int.natCast_natAbs]

theorem fill_dist_le_card (hshell : ShellBoundsStatement) (hspan : ComponentSpanStatement)
    (C : Finset Vertex) (hC : connected 1 (C : Set Vertex))
    (a : Vertex) (ha : a ∈ fill C) (z : Vertex) (hz : z ∈ C) :
    dist a z ≤ C.card-1 := by
  apply box_dist_le_span C (C.card-1) _ a ((hshell C hC).1 ha) z hz
  intro u hu v hv
  simpa only [one_mul] using hspan 0 1 C (Or.inl rfl) hC u hu v hv

theorem integer_dist_symm (x y : Vertex) : dist x y = dist y x := by
  unfold SFLean.Full.Routes.dist
  apply Finset.sup_congr rfl
  intro i _
  change (intCoord x i-intCoord y i).natAbs = (intCoord y i-intCoord x i).natAbs
  rw [← Int.natAbs_neg (intCoord x i-intCoord y i), neg_sub]

theorem component_root (r : ℕ) (B : Set Vertex) (x : Vertex) (hx : x ∈ B) :
    x ∈ component r B x := ⟨hx, hx, Relation.ReflTransGen.refl⟩

theorem lattice_path_symm (r : ℕ) (B : Set Vertex) {x y : Vertex}
    (h : Relation.ReflTransGen (fun a b => a ∈ B ∧ b ∈ B ∧ rangeAdj r a b) x y) :
    Relation.ReflTransGen (fun a b => a ∈ B ∧ b ∈ B ∧ rangeAdj r a b) y x := by
  induction h with
  | refl => exact .refl
  | tail h he ih =>
    apply ih.head
    exact ⟨he.2.1, he.1, he.2.2.1.symm, by rw [integer_dist_symm]; exact he.2.2.2⟩

theorem component_path (r : ℕ) (B : Set Vertex) (x : Vertex) (hx : x ∈ B) {y : Vertex}
    (h : Relation.ReflTransGen (fun a b => a ∈ B ∧ b ∈ B ∧ rangeAdj r a b) x y) :
    Relation.ReflTransGen
      (fun a b => a ∈ component r B x ∧ b ∈ component r B x ∧ rangeAdj r a b) x y := by
  induction h with
  | refl => exact .refl
  | tail h he ih => exact ih.tail ⟨⟨hx, he.1, h⟩, ⟨hx, he.2.1, h.tail he⟩, he.2.2⟩

theorem component_connected (r : ℕ) (B : Set Vertex) (x : Vertex) (hx : x ∈ B) :
    connected r (component r B x) := by
  refine ⟨⟨x, component_root r B x hx⟩, ?_⟩
  intro y hy z hz
  exact ⟨hy, hz, (lattice_path_symm r _ (component_path r B x hx hy.2.2)).trans
    (component_path r B x hx hz.2.2)⟩

end SFLean.Full.Routes.Fix.Reuse.RTW083
