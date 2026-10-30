module

public import SFLean.Full.Routes.StabilityNodes
public import SFLean.W.RTW116.Components

@[expose] public section

namespace SFLean.Full.W.RTW116

open SFLean.Full.Routes

lemma shared_symm {K : ℕ} (Rc : ℕ) (V : Finset (Cell K)) (P Q : List (Cell K)) :
    shared Rc V P Q = shared Rc V Q P := by
  classical
  ext x
  simp only [shared, Finset.mem_filter]
  constructor <;> rintro ⟨hx, hP, hQ⟩ <;> exact ⟨hx, hQ, hP⟩

/-- A new explored cell in an encounter is close to a shared component of the field. -/
lemma explored_encounter_localization {K R Rc : ℕ} {P Q : List (Cell K)}
    {V : Finset (Cell K)} {B₁ B₂ : Set (Cell K)} {x y : Cell K}
    (hB₁ : B₁ ⊆ (V : Set (Cell K))) (hB₂ : B₂ ⊆ (V : Set (Cell K)))
    (hR : R + 2 ≤ Rc) (hx : x ∈ explored B₁ P) (hy : y ∈ explored B₂ Q)
    (hxy : Routes.dist x y ≤ R) (hxP : x ∉ cells P) :
    x ∈ near 1 (shared Rc V P Q : Set (Cell K)) := by
  classical
  have h1Rc : 1 ≤ Rc := by omega
  rcases explored_new_cell hx hxP with ⟨a, ha, u, hu, hua, hxu⟩
  have huV : u ∈ (V : Set (Cell K)) := hB₁ hu
  have huP : ∃ z ∈ component Rc (V : Set (Cell K)) u, z ∈ near Rc (cells P) := by
    refine ⟨a, reaches_mono hB₁ h1Rc hua, a, ha, ?_⟩
    simp only [cell_dist_self, Nat.zero_le]
  have huQ : ∃ z ∈ component Rc (V : Set (Cell K)) u, z ∈ near Rc (cells Q) := by
    by_cases hyQ : y ∈ cells Q
    · refine ⟨u, reaches_self huV, y, hyQ, ?_⟩
      calc
        Routes.dist u y ≤ Routes.dist u x + Routes.dist x y := cell_dist_triangle u x y
        _ ≤ 1 + R := Nat.add_le_add ((cell_dist_symm u x).trans_le hxu) hxy
        _ ≤ Rc := by omega
    · rcases explored_new_cell hy hyQ with ⟨b, hb, v, hv, hvb, hyv⟩
      have huv : reaches Rc (V : Set (Cell K)) u v := by
        apply reaches_of_dist_le huV (hB₂ hv)
        calc
          Routes.dist u v ≤ Routes.dist u x + Routes.dist x v := cell_dist_triangle u x v
          _ ≤ Routes.dist u x + (Routes.dist x y + Routes.dist y v) :=
            Nat.add_le_add_left (cell_dist_triangle x y v) _
          _ ≤ 1 + (R + 1) :=
            Nat.add_le_add ((cell_dist_symm u x).trans_le hxu) (Nat.add_le_add hxy hyv)
          _ ≤ Rc := by omega
      refine ⟨b, reaches_trans huv (reaches_mono hB₂ h1Rc hvb), b, hb, ?_⟩
      simp only [cell_dist_self, Nat.zero_le]
  exact ⟨u, Finset.mem_filter.mpr ⟨huV, huP, huQ⟩, hxu⟩

theorem NewCellLocalizationStatement_holds :
    SFLean.Full.Routes.NewCellLocalizationStatement := by
  intro K P Q r s R Rc h V B₁ B₂ hB₁ hB₂ x hx y hy hxy
  rcases h with ⟨_, _, _, _, _, hr, hs, hR⟩
  have hxE := hr.2.2 (↑B₁) hx
  have hyE := hs.2.2 (↑B₂) hy
  constructor
  · exact explored_encounter_localization hB₁ hB₂ hR hxE hyE hxy
  · intro hyQ
    have h := explored_encounter_localization hB₂ hB₁ hR hyE hxE
      ((cell_dist_symm y x).trans_le hxy) hyQ
    rwa [shared_symm Rc V Q P] at h

end SFLean.Full.W.RTW116
