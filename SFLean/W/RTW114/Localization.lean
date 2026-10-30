module

public import SFLean.W.RTW114.Components
public import SFLean.Full.Routes.StabilityNodes

@[expose] public section

namespace SFLean.Full.W.RTW114

open SFLean.Full.Routes
open scoped Classical

theorem exploredAgreement : ExploredAgreementStatement := by
  intro K P B D _ _ h
  have hm := metComponents_eq_of_explored_agreement h
  exact ⟨hm, by simp only [explored, hm]⟩

theorem reachable_near_skeleton_of_near_explored {K Rc t : ℕ}
    {V : Finset (Cell K)} {B : Set (Cell K)} {P : List (Cell K)} {x : Cell K}
    (hBV : B ⊆ (V : Set (Cell K))) (hRc : t + 1 ≤ Rc) (hxV : x ∈ V)
    (hx : x ∈ near t (explored B P)) :
    ∃ y ∈ component Rc (V : Set (Cell K)) x, y ∈ near Rc (cells P) := by
  obtain ⟨z, hz, hxz⟩ := hx
  rcases mem_explored_iff.mp hz with hzP | ⟨a, haP, haB, y, hy, hzy⟩
  · exact ⟨x, reaches_refl hxV, z, hzP, hxz.trans (by omega)⟩
  · have hxy : dist x y ≤ Rc :=
      (dist_triangle x z y).trans ((Nat.add_le_add hxz hzy).trans hRc)
    have hya : reaches Rc (V : Set (Cell K)) y a :=
      reaches_mono hBV (by omega) (reaches_symm hy)
    exact ⟨a, reaches_trans (reaches_of_dist hxV (hBV hy.2.1) hxy) hya,
      a, haP, by simp [dist_self]⟩

theorem shared_of_explored_near_explored {K Rc : ℕ} {V : Finset (Cell K)}
    {B D : Set (Cell K)} {P Q : List (Cell K)} {x : Cell K}
    (hBV : B ⊆ (V : Set (Cell K))) (hDV : D ⊆ (V : Set (Cell K)))
    (hRc : 2 ≤ Rc) (hxV : x ∈ V) (hxP : x ∈ explored B P)
    (hxQ : x ∈ near 1 (explored D Q)) : x ∈ shared Rc V P Q := by
  apply Finset.mem_filter.mpr
  refine ⟨hxV, ?_, ?_⟩
  · exact reachable_near_skeleton_of_near_explored hBV (t := 0) (by omega) hxV
      ⟨x, hxP, (dist_self x).le⟩
  · exact reachable_near_skeleton_of_near_explored hDV hRc hxV hxQ

theorem localization : LocalizationStatement := by
  intro K P Q r s R Rc hctx V B D hBV hDV x hxP hxV hxQ
  rcases hctx with ⟨_, _, _, _, _, _, hs, hRc⟩
  apply shared_of_explored_near_explored hBV hDV (by omega) hxV hxP
  obtain ⟨z, hz, hxz⟩ := hxQ
  exact ⟨z, hs.2.2 D hz, hxz⟩

theorem shared_swap {K : ℕ} (Rc : ℕ) (V : Finset (Cell K))
    (P Q : List (Cell K)) : shared Rc V P Q = shared Rc V Q P := by
  ext x
  simp only [shared, Finset.mem_filter, and_comm]

end SFLean.Full.W.RTW114
