module

public import SFLean.Full.Routes.StabilityNodes
public import SFLean.Proofs.Surgery.A13

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.W.RTW117

open SFLean.Full.Routes

theorem cyclicDistance {K : ℕ} [NeZero K] (a b : ZMod K) :
    min (Nat.dist a.val b.val) (K - Nat.dist a.val b.val) =
      (a - b).valMinAbs.natAbs := by
  by_cases h : b.val ≤ a.val
  · rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub h, Nat.dist_eq_sub_of_le_right h]
  · have h' : a.val ≤ b.val := by omega
    rw [← ZMod.natAbs_valMinAbs_neg (a - b), neg_sub,
      ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub h', Nat.dist_eq_sub_of_le h']

theorem distance_eq_torusDistance {K : ℕ} (x y : Cell K) :
    dist x y = (SFLean.Surgery.torusCellGeom K).dist x.coord y.coord := by
  cases K with
  | zero => rfl
  | succ k =>
    change Finset.univ.sup (coordDist x y) =
      Finset.univ.sup (fun i => (x.coord i - y.coord i).valMinAbs.natAbs)
    apply Finset.sup_congr rfl
    intro i _
    exact cyclicDistance (x.coord i) (y.coord i)

theorem distance_symm {K : ℕ} (x y : Cell K) : dist x y = dist y x := by
  simp only [distance_eq_torusDistance, SFLean.Surgery.torusCellGeom]
  apply Finset.sup_congr rfl
  intro i _
  rw [← ZMod.natAbs_valMinAbs_neg (x.coord i - y.coord i), neg_sub]

theorem ballCount : SFLean.Full.Routes.BallCountStatement := by
  intro K _ R x F hF
  have hinj : Function.Injective (Cell.coord (K := K)) := by
    rintro ⟨a⟩ ⟨b⟩ h
    cases h
    rfl
  have hbound := SFLean.Surgery.torus_cell_ball_bound K R x.coord
    (F.image Cell.coord) (by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      rw [← distance_eq_torusDistance]
      exact hF z hz)
  rwa [Finset.card_image_of_injective _ hinj] at hbound

end SFLean.Full.W.RTW117
