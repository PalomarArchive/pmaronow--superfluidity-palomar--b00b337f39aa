module

public import SFLean.W.RESID11.Multiplier
public import SFLean.W.ACAL25.Calculus

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Classical MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.RESID11

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def blockFactor {j : ℕ} (f : Point → ℝ) (X : Config j) : ℝ := ∏ i, f (X i)

theorem blockFactor_bound {j : ℕ} {f : Point → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (X : Config j) : |blockFactor f X| ≤ 1 := by
  rw [blockFactor, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hf (X i))

theorem blockFactor_lipschitz {j : ℕ} {f : Point → ℝ} {L : ℝ≥0}
    (hl : LipschitzWith L f) (hf : ∀ x, |f x| ≤ 1) :
    ∃ K : ℝ≥0, LipschitzWith K (blockFactor (j := j) f) := by
  have hs (s : Finset (Fin j)) :
      ∃ K : ℝ≥0, LipschitzWith K (fun X : Config j => ∏ i ∈ s, f (X i)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨K, hK⟩ := ih
      have he : LipschitzWith 1 (fun X : Config j => X a) := by
        apply LipschitzWith.of_dist_le_mul
        intro X Y
        simpa using dist_le_pi_dist X Y a
      refine ⟨L + K, ?_⟩
      simpa only [Finset.prod_insert ha, mul_one, Function.comp_def] using
        SFLean.Full.W.ACAL25.lipschitz_mul_unit (hl.comp he) hK
          (fun X => hf (X a)) (fun X => by
            rw [Finset.abs_prod]
            exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hf (X i)))
  exact hs Finset.univ

theorem blockFactor_periodic {g : Geometry} {j : ℕ} {f : Point → ℝ}
    (hf : periodicReal g 1 (fun X => f (X 0))) :
    periodicReal g j (blockFactor f) := by
  cases g with
  | container U => trivial
  | torus L =>
    intro z X
    apply congrArg Complex.ofReal
    simp only [blockFactor]
    apply Finset.prod_congr rfl
    intro i _
    exact Complex.ofReal_injective (hf (fun _ => z i) (fun _ => X i))

theorem blockFactor_symmetric {j : ℕ} (f : Point → ℝ) :
    symmetricReal j (blockFactor f) := by
  intro π X
  exact Equiv.prod_comp π (fun i => f (X i))

theorem masks_abs_bound {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (x : Point) :
    |m.inside x| ≤ 1 ∧ |m.outside x| ≤ 1 := by
  have h := hm.2.2.2.1 x
  constructor
  · exact (sq_le_one_iff_abs_le_one _).mp (by nlinarith [sq_nonneg (m.outside x)])
  · exact (sq_le_one_iff_abs_le_one _).mp (by nlinarith [sq_nonneg (m.inside x)])

theorem outsideMultiplier_exists {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (j : ℕ) :
    ∃ A : Jet g j →L[ℂ] Jet g j,
      (∀ u : Jet g j, ∀ᵐ X ∂configLaw g j,
        (A u).1 X = (blockFactor m.outside X : ℂ) * u.1 X) ∧
      ∀ r O' b (u : Jet g j), u ∈ formDomain g r j O' b →
        A u ∈ formDomain g r j O' b := by
  obtain ⟨L, _, ho⟩ := hm.1
  exact unitMultiplier_exists _ (blockFactor_periodic hm.2.2.1)
    (blockFactor_symmetric m.outside)
    (blockFactor_lipschitz ho (fun x => (masks_abs_bound hm x).2))
    (blockFactor_bound (fun x => (masks_abs_bound hm x).2))

theorem sectorFactor_append {a b : ℕ} (m : Masks) (Z : Config a) (X : Config b) :
    sectorFactor m a (Fin.append Z X) = blockFactor m.inside Z * blockFactor m.outside X := by
  simp [sectorFactor, blockFactor, Fin.prod_univ_add]

theorem sectorFactor_join {a J : ℕ} (ha : a ≤ J) (m : Masks)
    (Z : Config a) (X : Config (J-a)) :
    sectorFactor m a (joinConfig ha Z X) =
      blockFactor m.inside Z * blockFactor m.outside X := by
  unfold sectorFactor joinConfig
  rw [← Equiv.prod_comp (finCongr (Nat.add_sub_of_le ha))]
  simpa only [sectorFactor, Function.comp_apply, finCongr_apply, Fin.cast_cast,
    Fin.cast_refl, Fin.val_cast, id_eq] using sectorFactor_append m Z X

end SFLean.Full.W.RESID11
