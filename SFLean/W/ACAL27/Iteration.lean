module

public import SFLean.W.ACAL27.Support

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL27

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem localOccupancy_le {g : Geometry} {j : ℕ} (r : ℝ) (w : Orbital)
    (X : Config j) : localOccupancy g r w X ≤ j := by
  classical
  unfold localOccupancy
  calc
    _ ≤ (Finset.univ : Finset (Fin j)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = j := by simp

theorem labelled_filling (C : ℝ) (hins : NormalizedInsertionStatement C)
    (g : Geometry) (hg : geometryValid g) (r : ℝ) (hr : 0 < r)
    (w : Orbital) (hw : orbitalValid g w) (k : ℕ)
    (hsmall : C*w.bound*(k : ℝ)*r^3 ≤ 1/4)
    (S : Set Point) (hwS : tsupport w.value ⊆ S) :
    ∃ u ∈ formDomain g r k univ false, ‖u.1‖ = 1 ∧
      kinetic u ≤ C*(k : ℝ)*(w.cost+w.bound*(k : ℝ)*r) ∧
      ∀ᵐ X ∂configLaw g k, u.1 X ≠ 0 → ∀ i, X i ∈ S := by
  have hi : ∀ n : ℕ, n ≤ k →
      ∃ u ∈ formDomain g r n univ false, ‖u.1‖ = 1 ∧
        kinetic u ≤ C*(n : ℝ)*(w.cost+w.bound*(k : ℝ)*r) ∧
        ∀ᵐ X ∂configLaw g n, u.1 X ≠ 0 → ∀ i, X i ∈ S := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨SFLean.Full.W.THW025.vacuumJet g,
        SFLean.Full.W.THW025.vacuumJet_formDomain g r univ false,
        SFLean.Full.W.THW025.vacuumJet_norm g, ?_, ?_⟩
      · simp [kinetic, Direction]
      · exact Eventually.of_forall fun _ _ i => Fin.elim0 i
    | succ n ih =>
      intro hn
      obtain ⟨u, hu, hun, hue, huS⟩ := ih (by omega)
      obtain ⟨v, hv, hrel, hvn, hve, _, _⟩ := hins g hg r w n k u hr hw hsmall hu
        (Eventually.of_forall fun X _ => by
          exact_mod_cast
            (localOccupancy_le (g := g) (j := n) r w X).trans (Nat.le_of_succ_le hn))
      refine ⟨v, hv, hvn.trans hun, ?_, insertion_support hwS hrel huS⟩
      rw [hun, one_pow, mul_one] at hve
      calc
        kinetic v ≤ kinetic u + C*(w.cost+w.bound*(k : ℝ)*r) := hve
        _ ≤ C*(n : ℝ)*(w.cost+w.bound*(k : ℝ)*r) +
            C*(w.cost+w.bound*(k : ℝ)*r) := add_le_add hue le_rfl
        _ = C*((n+1 : ℕ) : ℝ)*(w.cost+w.bound*(k : ℝ)*r) := by
          push_cast
          ring
  exact hi k le_rfl

theorem symmetric_filling (C : ℝ) (hins : NormalizedInsertionStatement C)
    (hrms : RmsSymmetrizationStatement)
    (g : Geometry) (hg : geometryValid g) (r : ℝ) (hr : 0 < r)
    (w : Orbital) (hw : orbitalValid g w) (k : ℕ)
    (hsmall : C*w.bound*(k : ℝ)*r^3 ≤ 1/4)
    (S : Set Point) (hwS : tsupport w.value ⊆ S) :
    ∃ v ∈ formDomain g r k univ true, ‖v.1‖ = 1 ∧
      kinetic v ≤ C*(k : ℝ)*(w.cost+w.bound*(k : ℝ)*r) ∧
      ∀ᵐ X ∂configLaw g k, v.1 X ≠ 0 → ∀ i, X i ∈ S := by
  obtain ⟨u, hu, hun, hue, huS⟩ := labelled_filling C hins g hg r hr w hw k hsmall S hwS
  obtain ⟨v, hv, hvn, hve, hvS⟩ := hrms g hg r k u hu
  exact ⟨v, hv, hvn.trans hun, hve.trans hue, rms_support huS hvS⟩

end SFLean.Full.W.ACAL27
