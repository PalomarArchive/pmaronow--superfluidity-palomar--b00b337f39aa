module

public import SFLean.W.LTX037.Union
public import SFLean.W.RTW010.MetricBounds

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators
open SFLean.Full.Defs.Paths SFLean.Full.Torus

namespace SFLean.Full.W.LTX037

def routeCell (K : ℕ) (v : Fin 3 → Fin K) : SFLean.Full.Routes.Cell K :=
  ⟨fun c => ((v c).val : ZMod K)⟩

theorem routeCell_injective (K : ℕ) (hK : 0 < K) :
    Function.Injective (routeCell K) := by
  have : NeZero K := ⟨hK.ne'⟩
  intro v w h
  funext c
  apply Fin.ext
  have hc := congrArg (fun z : SFLean.Full.Routes.Cell K => (z.coord c).val) h
  simpa only [routeCell, ZMod.val_cast_of_lt (v c).isLt,
    ZMod.val_cast_of_lt (w c).isLt] using hc

theorem routeCell_distance (K : ℕ) (hK : 0 < K) (v w : Fin 3 → Fin K) :
    SFLean.Full.Routes.dist (routeCell K v) (routeCell K w) =
      Finset.univ.sup (fun c => min (Nat.dist (v c).val (w c).val)
        (K - Nat.dist (v c).val (w c).val)) := by
  cases K with
  | zero => omega
  | succ K =>
    unfold SFLean.Full.Routes.dist
    apply Finset.sup_congr rfl
    intro c _
    simp only [SFLean.Full.Routes.coordDist, routeCell,
      ZMod.val_cast_of_lt (v c).isLt, ZMod.val_cast_of_lt (w c).isLt]

theorem nearby_cells_card (p : SlabParams) (hp : standing p) (v : Cell p) :
    (Finset.univ.filter (fun w => cellDist p v w ≤ 123)).card ≤ 247^3 := by
  classical
  let B := Finset.univ.filter (fun w => cellDist p v w ≤ 123)
  have hK : SFLean.Full.Routes.validPeriod p.K.val :=
    Or.inr (by linarith [hp.2.2.1])
  have hbound := SFLean.Full.W.RTW010.ballCount p.K.val hK 123
    (routeCell p.K.val v) (B.image (routeCell p.K.val)) (by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      rw [routeCell_distance p.K.val p.K.property v w]
      exact (Finset.mem_filter.mp hw).2)
  have hc : (B.image (routeCell p.K.val)).card = B.card :=
    Finset.card_image_of_injective B (routeCell_injective _ p.K.property)
  rw [hc] at hbound
  exact hbound

theorem anchor_mem_list (p : SlabParams) (E : Exposed p) (i : Row p)
    (hi : i ∈ rows p E) : i ∈ (E.2.2.1 (anchor p E i)).entries := by
  have hex : ∃ v, i ∈ (E.2.2.1 v).entries := by
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hi
    exact ⟨v, List.mem_toFinset.mp hv⟩
  simpa only [anchor, dite_eq_left hex] using Classical.choose_spec hex

theorem table_list_card (p : SlabParams) (E : Exposed p) (hE : ValidTables p E)
    (v : Cell p) : (E.2.2.1 v).entries.toFinset.card ≤ p.m*p.M := by
  rcases (hE.1 v).2 with hlen | hempty
  · exact hlen ▸ List.toFinset_card_le (E.2.2.1 v).entries
  · simp [hempty]

theorem NearbyRowsStatement_holds : NearbyRowsStatement := by
  classical
  intro p hp E hE i _
  let B := Finset.univ.filter (fun w => cellDist p (anchor p E i) w ≤ 123)
  have hsub : (rows p E).filter (fun k =>
      cellDist p (anchor p E i) (anchor p E k) ≤ 123) ⊆
      B.biUnion (fun v => (E.2.2.1 v).entries.toFinset) := by
    intro k hk
    obtain ⟨hkrow, hnear⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_biUnion.mpr ⟨anchor p E k,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnear⟩,
      List.mem_toFinset.mpr (anchor_mem_list p E k hkrow)⟩
  calc
    _ ≤ (B.biUnion (fun v => (E.2.2.1 v).entries.toFinset)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ v ∈ B, (E.2.2.1 v).entries.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ B, p.m*p.M := Finset.sum_le_sum (fun v _ => table_list_card p E hE v)
    _ = B.card*(p.m*p.M) := by simp
    _ ≤ 247^3*(p.m*p.M) := Nat.mul_le_mul_right _ (nearby_cells_card p hp _)
    _ = 247^3*p.m*p.M := (Nat.mul_assoc _ _ _).symm

theorem slabInsertion_of_collision
    (hcollision : ∃ C : ℝ, 0 < C ∧ collisionMassBound C) : SlabInsertionStatement := by
  intro α0 t ht
  obtain ⟨Ct, hCt, hOne⟩ := CollisionNormalizationStatement_holds hcollision α0 t ht
  refine ⟨Ct, hCt, ?_⟩
  intro p hp hα htime
  have hOne' := hOne p hp hα htime
  exact ⟨hOne', InsertionUnionStatement_holds PairChecksBorelStatement_holds
    NearbyRowsStatement_holds p hp Ct hCt.le hOne'⟩

end SFLean.Full.W.LTX037
