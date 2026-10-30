module

public import SFLean.W.RTW111.Components
public import SFLean.Full.Routes.StabilityNodes

@[expose] public section

namespace SFLean.Full.W.RTW111

open SFLean.Full.Routes

theorem explored_contact {K Rc : ℕ} (hK : validPeriod K) (hRc : 2 ≤ Rc)
    {V : Finset (Cell K)} {B : Set (Cell K)} (hBV : B ⊆ (V : Set (Cell K)))
    {P : List (Cell K)} {x : Cell K} (hxV : x ∈ V)
    (hx : x ∈ near 1 (explored B P)) :
    ∃ y ∈ component Rc (V : Set (Cell K)) x, y ∈ near Rc (cells P) := by
  obtain ⟨y, hy, hxy⟩ := hx
  rcases (mem_explored B P y).mp hy with hyP | ⟨a, ha, z, haz, hyz⟩
  · exact ⟨x, reaches_refl hxV, y, hyP, hxy.trans (by omega)⟩
  · have hxz : dist x z ≤ Rc :=
      (distance_triangle hK x y z).trans (by omega)
    have hxz' := reaches_of_distance hxV (hBV haz.2.1) hxz
    have haz' := reaches_mono (show 1 ≤ Rc by omega) hBV haz
    exact ⟨a, reaches_trans hxz' (reaches_reverse haz'), a, ha,
      by rw [distance_self]; omega⟩

theorem localization : LocalizationStatement := by
  classical
  intro K P Q r s R Rc hc V B B' hBV hB'V x hxE hxV hxNear
  obtain ⟨hK, _, _, _, _, _, hs, hRc⟩ := hc
  have hRc2 : 2 ≤ Rc := by omega
  refine Finset.mem_filter.mpr ⟨hxV, ?_, ?_⟩
  · exact explored_contact hK hRc2 (fun _ hy => hBV hy) hxV
      ⟨x, hxE, by rw [distance_self]; omega⟩
  · obtain ⟨y, hy, hxy⟩ := hxNear
    exact explored_contact hK hRc2 (fun _ hz => hB'V hz) hxV
      ⟨y, hs.2.2 B' hy, hxy⟩

theorem shared_comm {K : ℕ} (Rc : ℕ) (V : Finset (Cell K))
    (P Q : List (Cell K)) : shared Rc V P Q = shared Rc V Q P := by
  classical
  ext x
  simp only [shared, Finset.mem_filter, and_comm]

theorem reconstruct_one {K : ℕ} {P Q : List (Cell K)}
    {r s : Set (Cell K) → Option (List (Cell K))} {R Rc : ℕ}
    (hc : stabilityContext P Q r s R Rc) (V B₀ B B' : Finset (Cell K))
    (h0V : B₀ ⊆ V) (hBV : B ⊆ V) (hB'V : B' ⊆ V)
    (hch : (↑(symmDiff B B₀) : Set (Cell K)) ⊆ near 1 (outputCells (s B'))) :
    r (synthetic Rc V B₀ (B ∩ shared Rc V P Q) P Q) = r B := by
  classical
  have hag : ∀ x ∈ explored (B : Set (Cell K)) P,
      x ∈ (B : Set (Cell K)) ↔
        x ∈ (synthetic Rc V B₀ (B ∩ shared Rc V P Q) P Q : Set (Cell K)) := by
    intro x hxE
    change x ∈ B ↔ x ∈ synthetic Rc V B₀ (B ∩ shared Rc V P Q) P Q
    by_cases hxU : x ∈ shared Rc V P Q
    · simp [synthetic, hxU]
    · have hdiff : x ∉ symmDiff B B₀ := by
        intro hd
        have hxV : x ∈ V := by
          rcases Finset.mem_symmDiff.mp hd with h | h
          · exact hBV h.1
          · exact h0V h.1
        exact hxU (localization K P Q r s R Rc hc V B B' hBV hB'V
          x hxE hxV (hch hd))
      have hm : x ∈ B ↔ x ∈ B₀ := by
        simp only [Finset.mem_symmDiff] at hdiff
        tauto
      simpa only [synthetic, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_inter, hxU, not_false_eq_true, and_true, and_false,
        or_false] using hm
  exact hc.2.2.2.2.2.1.2.1 _ _ (metComponents_agreement hag)

theorem ListReconstructionStatement_holds :
    SFLean.Full.Routes.ListReconstructionStatement := by
  intro K P Q r s R Rc hc V B₀ B₁ B₂ h0 h1 h2 hch
  constructor
  · exact reconstruct_one hc V B₀ B₁ B₂ h0 h1 h2 hch.1
  · obtain ⟨hK, hP, hQ, hPl, hQl, hr, hs, hRc⟩ := hc
    have hc' : stabilityContext Q P s r R Rc :=
      ⟨hK, hQ, hP, hQl, hPl, hs, hr, hRc⟩
    have hs' := reconstruct_one hc' V B₀ B₂ B₁ h0 h2 h1 hch.2
    simpa only [synthetic, shared_comm Rc V Q P] using hs'

end SFLean.Full.W.RTW111
