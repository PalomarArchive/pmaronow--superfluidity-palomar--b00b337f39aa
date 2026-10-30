module

public import SFLean.W.THW045.Counts
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.W.ACAL23

open SFLean.Full.Thermal.Energy

def torusSites (K : ℕ) : Finset Site :=
  Finset.univ.image (fun v : Fin 3 → Fin K => fun c => ((v c).val : ℤ))

theorem torusSites_card (K : ℕ) : (torusSites K).card = K ^ 3 := by
  have hinj : Function.Injective
      (fun v : Fin 3 → Fin K => fun c => ((v c).val : ℤ)) := by
    intro v w h
    funext c
    apply Fin.ext
    exact Int.ofNat_inj.mp (congrFun h c)
  simp [torusSites, Finset.card_image_of_injective _ hinj]

theorem cellIndex_mem_torusSites {K : ℕ} (hK : 0 < K)
    (L : OAI.HardSphere.Length) (hL : L.val = (K : ℝ)) (x : Point) :
    cellIndex (.torus L) x ∈ torusSites K := by
  have hfloor : ⌊L.val⌋ = (K : ℤ) := by rw [hL]; simp
  have hpos : (0 : ℤ) < K := by exact_mod_cast hK
  have hn (c : Fin 3) : 0 ≤ cellIndex (.torus L) x c := by
    simp only [cellIndex, hfloor]
    exact Int.emod_nonneg _ (ne_of_gt hpos)
  have hb (c : Fin 3) : cellIndex (.torus L) x c < (K : ℤ) := by
    simp only [cellIndex, hfloor]
    exact Int.emod_lt_of_pos _ hpos
  let v : Fin 3 → Fin K := fun c =>
    ⟨(cellIndex (.torus L) x c).toNat, by
      exact_mod_cast (show ((cellIndex (.torus L) x c).toNat : ℤ) < K by
        rw [Int.toNat_of_nonneg (hn c)]
        exact hb c)⟩
  apply Finset.mem_image.mpr
  refine ⟨v, Finset.mem_univ _, ?_⟩
  funext c
  exact Int.toNat_of_nonneg (hn c)

theorem torus_pairCount_lower {K : ℕ} (hK : 0 < K)
    (L : OAI.HardSphere.Length) (hL : L.val = (K : ℝ))
    {j : ℕ} (X : Config j) :
    (j : ℝ) ^ 2 / L.val ^ 3 - j ≤ pairCount (.torus L) Finset.univ X := by
  let S := torusSites K
  let n : Site → ℝ := fun v => cellCount (.torus L) Finset.univ v X
  have hmem (i : Fin j) : cellIndex (.torus L) (X i) ∈ S :=
    cellIndex_mem_torusSites hK L hL (X i)
  have htotal : ∑ v ∈ S, n v = (j : ℝ) := by
    calc
      _ = ∑ v ∈ S, ∑ i ∈ Finset.univ.filter
          (fun i => cellIndex (.torus L) (X i) = v), (1 : ℝ) := by
        simp [n, cellCount]
      _ = ∑ i : Fin j, (1 : ℝ) :=
        Finset.sum_fiberwise_of_maps_to (fun i _ => hmem i) _
      _ = _ := by simp
  have hpairs : pairCount (.torus L) Finset.univ X = ∑ v ∈ S, n v * (n v - 1) := by
    apply tsum_eq_sum
    intro v hv
    have hz : cellCount (.torus L) Finset.univ v X = 0 := by
      apply THW045.cellCount_eq_zero_of_not_mem_image
      intro himage
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himage
      exact hv (hmem i)
    simp [hz]
  have hsq := sq_sum_le_card_mul_sum_sq (s := S) (f := n)
  have hcard : (S.card : ℝ) = L.val ^ 3 := by
    simp [S, torusSites_card, hL]
  rw [htotal, hcard] at hsq
  have hidentity : (∑ v ∈ S, n v ^ 2) = pairCount (.torus L) Finset.univ X + j := by
    rw [hpairs, ← htotal, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    ring
  rw [hidentity] at hsq
  have hvolume : 0 < L.val ^ 3 := pow_pos L.property _
  have hdiv : (j : ℝ) ^ 2 / L.val ^ 3 ≤ pairCount (.torus L) Finset.univ X + j :=
    (div_le_iff₀ hvolume).mpr (by nlinarith [hsq])
  linarith

end SFLean.Full.W.ACAL23
