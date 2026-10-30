module

-- Reused proof work from RTW104.
public import SFLean.Full.Routes.Splits
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open scoped BigOperators Classical
open SFLean.Full.Routes

namespace SFLean.Full.Routes.Fix.Reuse.RTW104

def edgeArea (a b : Vertex) : ℝ :=
  (intCoord a 0 : ℝ) * ((intCoord b 1 : ℝ) - (intCoord a 1 : ℝ))

theorem arcArea_nil : arcArea [] = 0 := rfl

theorem arcArea_singleton (a : Vertex) : arcArea [a] = 0 := by
  simp [arcArea]

theorem arcArea_cons_cons (a b : Vertex) (W : List Vertex) :
    arcArea (a :: b :: W) = edgeArea a b + arcArea (b :: W) := by
  simp [arcArea, edgeArea]

theorem arcArea_dropLast_append (W V : List Vertex) (a : Vertex)
    (hlast : W.getLast? = some a) (hhead : V.head? = some a) :
    arcArea (W.dropLast ++ V) = arcArea W + arcArea V := by
  induction W with
  | nil => simp at hlast
  | cons w W ih =>
    cases W with
    | nil =>
      have hw : w = a := by simpa using hlast
      subst w
      simp [arcArea_singleton]
    | cons v W =>
      have hl : (v :: W).getLast? = some a := by simpa using hlast
      have he : ((v :: W).dropLast ++ V).head? = some v := by
        cases W with
        | nil => simpa only [List.dropLast_singleton, List.nil_append,
            (show v = a from by simpa using hl)] using hhead
        | cons u W => simp
      obtain ⟨T, hT⟩ := List.head?_eq_some_iff.mp he
      simp only [List.dropLast_cons_cons, List.cons_append, hT, arcArea_cons_cons]
      rw [← hT, ih hl]
      ring

theorem area_eq_arcArea_close (a : Vertex) (W : List Vertex) :
    area (a :: W) = arcArea ((a :: W) ++ [a]) := by
  unfold area edges arcArea
  simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.cons_append]
  have hz : (a :: (W ++ [a])).zip (W ++ [a]) = (a :: W).zip (W ++ [a]) := by
    rw [← List.cons_append]
    conv_lhs => rw [← List.append_nil (W ++ [a])]
    rw [List.zip_append (by simp)]
    simp
  rw [hz]

theorem area_dropLast_of_closed_arc (W : List Vertex) (a : Vertex)
    (hhead : W.head? = some a) (hlast : W.getLast? = some a) :
    area W.dropLast = arcArea W := by
  obtain ⟨T, rfl⟩ := List.head?_eq_some_iff.mp hhead
  cases T with
  | nil => simp [area, edges, arcArea]
  | cons b T =>
    have hw := List.dropLast_append_getLast? (a := a) (l := a :: b :: T)
      (by simpa using hlast)
    rw [List.dropLast_cons_cons, area_eq_arcArea_close]
    simpa only [List.dropLast_cons_cons, List.cons_append] using congrArg arcArea hw

theorem head_dropLast_append (W V : List Vertex) (a b : Vertex)
    (hhead : W.head? = some a) (hlast : W.getLast? = some b)
    (hV : V.head? = some b) : (W.dropLast ++ V).head? = some a := by
  obtain ⟨T, rfl⟩ := List.head?_eq_some_iff.mp hhead
  cases T with
  | nil =>
    have hab : a = b := by simpa using hlast
    simpa [hab] using hV
  | cons c T => simp

theorem area_four_arcs (W₀ W₁ W₂ W₃ : List Vertex) (a₀ a₁ a₂ a₃ : Vertex)
    (h₀ : W₀.head? = some a₀) (t₀ : W₀.getLast? = some a₁)
    (h₁ : W₁.head? = some a₁) (t₁ : W₁.getLast? = some a₂)
    (h₂ : W₂.head? = some a₂) (t₂ : W₂.getLast? = some a₃)
    (h₃ : W₃.head? = some a₃) (t₃ : W₃.getLast? = some a₀) :
    area (W₀.dropLast ++ W₁.dropLast ++ W₂.dropLast ++ W₃.dropLast) =
      arcArea W₀ + arcArea W₁ + arcArea W₂ + arcArea W₃ := by
  let V₂ := W₂.dropLast ++ W₃
  let V₁ := W₁.dropLast ++ V₂
  let V₀ := W₀.dropLast ++ V₁
  have hv₂ : V₂.head? = some a₂ := head_dropLast_append _ _ _ _ h₂ t₂ h₃
  have hv₁ : V₁.head? = some a₁ := head_dropLast_append _ _ _ _ h₁ t₁ hv₂
  have hv₀ : V₀.head? = some a₀ := head_dropLast_append _ _ _ _ h₀ t₀ hv₁
  have ne₃ : W₃ ≠ [] := by intro h; simp [h] at h₃
  have ne₂ : V₂ ≠ [] := by intro h; simp [h] at hv₂
  have ne₁ : V₁ ≠ [] := by intro h; simp [h] at hv₁
  have tv₀ : V₀.getLast? = some a₀ := by
    simpa [V₀, V₁, V₂, List.getLast?_append, ne₁, ne₂, ne₃] using t₃
  have hd : V₀.dropLast =
      W₀.dropLast ++ W₁.dropLast ++ W₂.dropLast ++ W₃.dropLast := by
    dsimp only [V₀]
    rw [List.dropLast_append_of_ne_nil ne₁]
    dsimp only [V₁]
    rw [List.dropLast_append_of_ne_nil ne₂]
    dsimp only [V₂]
    rw [List.dropLast_append_of_ne_nil ne₃]
    simp only [List.append_assoc]
  rw [← hd, area_dropLast_of_closed_arc _ _ hv₀ tv₀]
  dsimp [V₀, V₁, V₂]
  rw [arcArea_dropLast_append _ _ _ t₀ hv₁,
    arcArea_dropLast_append _ _ _ t₁ hv₂,
    arcArea_dropLast_append _ _ _ t₂ h₃]
  ring

theorem area_four_family (W : Fin 4 → List Vertex) (a : Fin 4 → Vertex)
    (hh : ∀ b, (W b).head? = some (a b))
    (ht : ∀ b, (W b).getLast? = some (a (b + 1))) :
    area ((List.finRange 4).flatMap fun b => (W b).dropLast) =
      ∑ b : Fin 4, arcArea (W b) := by
  have he := area_four_arcs (W 0) (W 1) (W 2) (W 3) (a 0) (a 1) (a 2) (a 3)
    (hh 0) (ht 0) (hh 1) (ht 1) (hh 2) (ht 2) (hh 3) (ht 3)
  have hfin : List.finRange 4 = [0, 1, 2, 3] := by decide
  rw [hfin]
  simpa [Fin.sum_univ_succ, List.append_assoc, add_assoc] using he

theorem area_four_family_loss (W V : Fin 4 → List Vertex) (a : Fin 4 → Vertex)
    (wh : ∀ b, (W b).head? = some (a b))
    (wt : ∀ b, (W b).getLast? = some (a (b + 1)))
    (vh : ∀ b, (V b).head? = some (a b))
    (vt : ∀ b, (V b).getLast? = some (a (b + 1)))
    (q : ℝ) (hc : ∀ b, |arcArea (V b) - arcArea (W b)| ≤ 64 * q) :
    area ((List.finRange 4).flatMap fun b => (W b).dropLast) - 256 * q ≤
      area ((List.finRange 4).flatMap fun b => (V b).dropLast) := by
  rw [area_four_family W a wh wt, area_four_family V a vh vt]
  have he := Finset.sum_le_sum fun (b : Fin 4) (_ : b ∈ Finset.univ) =>
    (abs_le.mp (hc b)).1
  simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_sub_distrib] at he
  norm_num at he
  linarith

end SFLean.Full.Routes.Fix.Reuse.RTW104
