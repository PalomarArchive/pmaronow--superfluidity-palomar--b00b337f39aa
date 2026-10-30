module

public import SFLean.Full.Contrib.RESID01.Occupation

@[expose] public section

noncomputable section
open Set

namespace SFLean.Full.W.RESID01
open SFLean.Full.Thermal.Energy

theorem distance_nonneg (g : Geometry) (x y : Point) : 0 ≤ distance g x y := by
  cases g <;> exact Real.sqrt_nonneg _

theorem allowed_free (g : Geometry) (j : ℕ) (O : Set Point) :
    allowed g (-1) j O = {X | ∀ i, X i ∈ physicalRegion g ∩ O} := by
  ext X
  constructor
  · exact And.left
  · intro h
    exact ⟨h, fun i k _ => lt_of_lt_of_le (by norm_num) (distance_nonneg g (X i) (X k))⟩

theorem hardCore_subset_free (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point)
    (b : Bool) : formDomain g r j O b ⊆ formDomain g (-1) j O b := by
  apply closure_mono
  rintro u ⟨f, hf, hp, hc, hs, hb, hLp, hd, hu⟩
  refine ⟨f, hf, hp, hc, ?_, hb, hLp, hd, hu⟩
  rw [allowed_free]
  exact fun X hX => (hs hX).1

end SFLean.Full.W.RESID01
