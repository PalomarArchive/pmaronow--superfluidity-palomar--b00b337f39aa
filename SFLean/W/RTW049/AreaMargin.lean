module

public import SFLean.Full.Routes.NominalNodes
public import SFLean.W.RTW049.CoordinateBounds
public import SFLean.W.RTW049.BaseBounds

@[expose] public section

namespace SFLean.Full.W.RTW049

open SFLean.Full.Routes

theorem polygon_box (H : ℕ) (hH : 2^14 ≤ H) (x : Vertex) (ω : AreaSeed H) :
    ∀ z ∈ polygon H x ω, ∀ i,
      intCoord (areaRoot H x ω) i - 3 * (H/64 : ℕ) ≤ intCoord z i ∧
      intCoord z i ≤ intCoord (areaRoot H x ω) i + 3 * (H/64 : ℕ) := by
  intro z hz i
  obtain ⟨b, _, hz⟩ := List.mem_flatMap.mp hz
  have hz' := List.mem_of_mem_dropLast hz
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz'
  have hb := segment_box (H/64) (areaBase H ω b) (fun _ => -3 * (H/64 : ℕ))
    (fun _ => 3 * (H/64 : ℕ)) (fun s hs j => areaBase_box H hH ω b s hs j) v hv i
  change intCoord (areaRoot H x ω) i - 3 * (H/64 : ℕ) ≤
      intCoord (areaRoot H x ω) i + intCoord v i ∧
    intCoord (areaRoot H x ω) i + intCoord v i ≤
      intCoord (areaRoot H x ω) i + 3 * (H/64 : ℕ)
  constructor <;> omega

theorem polygon_margin_coordinates (H : ℕ) (hH : 2^14 ≤ H) (x : Vertex) (ω : AreaSeed H)
    (z : Vertex) (hz : z ∈ polygon H x ω) (i : Fin 3) :
    (H : ℤ) ≤ 4 * (intCoord z i - intCoord x i) ∧
      (H : ℤ) ≤ 4 * (intCoord x i + H - intCoord z i) := by
  have hb := polygon_box H hH x ω z hz i
  have hr := areaRoot_bounds H hH x ω i
  constructor <;> omega

theorem AreaMarginStatement_holds : SFLean.Full.Routes.AreaMarginStatement := by
  classical
  intro H hH x ω z hz y hy
  change ¬ ∀ i, intCoord x i ≤ intCoord y i ∧ intCoord y i < intCoord x i + H at hy
  obtain ⟨i, hi⟩ := not_forall.mp hy
  have hm := polygon_margin_coordinates H hH x ω z hz i
  have hd : (intCoord z i - intCoord y i).natAbs ≤ dist z y := by
    change coordDist z y i ≤ Finset.univ.sup (coordDist z y)
    exact Finset.le_sup (Finset.mem_univ i)
  have hd' : ((intCoord z i - intCoord y i).natAbs : ℤ) ≤ (dist z y : ℤ) := by
    exact_mod_cast hd
  rw [Int.natCast_natAbs] at hd'
  have hpos := le_abs_self (intCoord z i - intCoord y i)
  have hneg := neg_le_abs (intCoord z i - intCoord y i)
  have hdist : (H : ℤ) ≤ 4 * (dist z y : ℤ) := by omega
  have hreal : (H : ℝ) ≤ 4 * (dist z y : ℝ) := by exact_mod_cast hdist
  linarith

end SFLean.Full.W.RTW049
