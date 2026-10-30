module

public import SFLean.W.RTW082.DonorCells

@[expose] public section

noncomputable section
open scoped Classical
namespace SFLean.Full.W.RTW082
open SFLean.Full.Routes

def projectedBox {K : ℕ} (r : ℕ) (a : Cell K) : Finset (Cell K) :=
  Finset.univ.image fun t : Fin 3 → Fin (2*r+1) =>
    Cell.mk (fun i => a.coord i+((t i).val:ℕ)-(r:ℕ))

theorem projectedBox_card {K : ℕ} (r : ℕ) (a : Cell K) :
    (projectedBox r a).card ≤ (2*r+1)^3 := by
  exact Finset.card_image_le.trans (by simp)

theorem mem_projectedBox {K : ℕ} (r : ℕ) (a : Cell K) (a' u : Vertex)
    (ha : project K a' = a) (h : ∀ i, |intCoord u i-intCoord a' i| ≤ (r:ℤ)) :
    project K u ∈ projectedBox r a := by
  have hlow (i : Fin 3) : 0 ≤ intCoord u i-intCoord a' i+r := by
    have := (abs_le.mp (h i)).1
    omega
  let t : Fin 3 → Fin (2*r+1) := fun i =>
    ⟨(intCoord u i-intCoord a' i+r).toNat, by
      have := (abs_le.mp (h i)).2
      omega⟩
  have ht (i : Fin 3) : intCoord u i = intCoord a' i+(t i).val-r := by
    dsimp only [t]
    have := hlow i
    omega
  apply Finset.mem_image.mpr
  refine ⟨t, Finset.mem_univ _, ?_⟩
  change Cell.mk _ = Cell.mk _
  congr 1
  funext i
  have ha' := congrArg (fun z : Cell K => z.coord i) ha
  change (intCoord a' i : ZMod K) = a.coord i at ha'
  have ht' := congrArg (fun n : ℤ => (n : ZMod K)) (ht i)
  push_cast at ht'
  rw [ha'] at ht'
  exact ht'.symm

end SFLean.Full.W.RTW082
