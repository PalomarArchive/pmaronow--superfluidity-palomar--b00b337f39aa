module

public import SFLean.W.RTW112.Components
public import SFLean.Full.Routes.StabilityNodes

@[expose] public section

namespace SFLean.Full.W.RTW112

open SFLean.Full.Routes

variable {K : ℕ}

theorem component_approaches {Rc k : ℕ} {V B : Finset (Cell K)}
    {P : List (Cell K)} {x y : Cell K} (hB : B ⊆ V) (hx : x ∈ V)
    (hy : y ∈ explored B P) (hxy : dist x y ≤ k) (hk : k + 1 ≤ Rc) :
    ∃ z ∈ component Rc (V : Set (Cell K)) x, z ∈ near Rc (cells P) := by
  rcases hy with hyP | ⟨z, hz, hyz⟩
  · exact ⟨x, reaches_refl hx, y, hyP, hxy.trans (by omega)⟩
  · rcases Set.mem_iUnion.mp hz with ⟨C, hz⟩
    rcases Set.mem_iUnion.mp hz with ⟨hC, hz⟩
    obtain ⟨a, haP, haB, rfl⟩ := mem_met_iff.mp hC
    have hxz : dist x z ≤ Rc := (dist_triangle x y z).trans
      ((Nat.add_le_add hxy hyz).trans hk)
    have hza : reaches Rc (V : Set (Cell K)) z a :=
      reaches_symm (reaches_mono hB (by omega) hz)
    exact ⟨a, reaches_trans (reaches_of_dist hx (hB hz.2.1) hxz) hza,
      a, haP, by rw [dist_self]; omega⟩

theorem explored_near_shared {Rc : ℕ} {V B B' : Finset (Cell K)}
    {P Q : List (Cell K)} {s : Set (Cell K) → Option (List (Cell K))}
    (hs : componentLocal Q s) (hB : B ⊆ V) (hB' : B' ⊆ V) (hRc : 2 ≤ Rc)
    {x : Cell K} (hx : x ∈ explored B P) (hxV : x ∈ V)
    (hxnear : x ∈ near 1 (outputCells (s B'))) : x ∈ shared Rc V P Q := by
  classical
  rcases hxnear with ⟨y, hy, hxy⟩
  apply Finset.mem_filter.mpr
  refine ⟨hxV, ?_, ?_⟩
  · exact component_approaches (k := 0) hB hxV hx (by rw [dist_self]) (by omega)
  · exact component_approaches hB' hxV (hs.2.2 B' hy) hxy hRc

theorem localization : SFLean.Full.Routes.LocalizationStatement := by
  intro K P Q r s R Rc h V B B' hB hB' x hx hxV hxnear
  rcases h with ⟨_, _, _, _, _, _, hs, hRc⟩
  exact explored_near_shared hs hB hB' (by omega) hx hxV hxnear

theorem shared_swap (Rc : ℕ) (V : Finset (Cell K)) (P Q : List (Cell K)) :
    shared Rc V P Q = shared Rc V Q P := by
  classical
  ext x
  simp only [shared, Finset.mem_filter, and_comm]

theorem reconstruct_one {Rc : ℕ} {V B₀ B₁ B₂ : Finset (Cell K)}
    {P Q : List (Cell K)} {r s : Set (Cell K) → Option (List (Cell K))}
    (hr : componentLocal P r) (hs : componentLocal Q s)
    (hB₀ : B₀ ⊆ V) (hB₁ : B₁ ⊆ V) (hB₂ : B₂ ⊆ V) (hRc : 2 ≤ Rc)
    (hchange : (↑(symmDiff B₁ B₀) : Set (Cell K)) ⊆ near 1 (outputCells (s B₂))) :
    r (synthetic Rc V B₀ (B₁ ∩ shared Rc V P Q) P Q) = r B₁ := by
  classical
  apply hr.2.1
  apply met_eq_of_agreement
  intro x hx
  by_cases hxU : x ∈ shared Rc V P Q
  · simp [synthetic, hxU]
  · have hmem : x ∈ B₁ ↔ x ∈ B₀ := by
      constructor
      · intro hx₁
        by_contra hx₀
        have hdiff : x ∈ symmDiff B₁ B₀ :=
          Finset.mem_symmDiff.mpr (Or.inl ⟨hx₁, hx₀⟩)
        exact hxU (explored_near_shared hs hB₁ hB₂ hRc hx (hB₁ hx₁) (hchange hdiff))
      · intro hx₀
        by_contra hx₁
        have hdiff : x ∈ symmDiff B₁ B₀ :=
          Finset.mem_symmDiff.mpr (Or.inr ⟨hx₀, hx₁⟩)
        exact hxU (explored_near_shared hs hB₁ hB₂ hRc hx (hB₀ hx₀) (hchange hdiff))
    simpa [synthetic, hxU] using hmem

theorem listReconstruction : SFLean.Full.Routes.ListReconstructionStatement := by
  intro K P Q r s R Rc h V B₀ B₁ B₂ hB₀ hB₁ hB₂ hchange
  rcases h with ⟨_, _, _, _, _, hr, hs, hRc⟩
  constructor
  · exact reconstruct_one hr hs hB₀ hB₁ hB₂ (by omega) hchange.1
  · have heq := reconstruct_one (Rc := Rc) hs hr hB₀ hB₂ hB₁ (by omega) hchange.2
    simpa only [synthetic, shared_swap Rc V Q P] using heq

theorem FeasibleListMembershipStatement_holds :
    SFLean.Full.Routes.FeasibleListMembershipStatement := by
  classical
  intro K P Q r s R Rc h V B₀ hB₀ pair hpair
  obtain ⟨⟨B₁, B₂⟩, hB, rfl⟩ := Finset.mem_image.mp hpair
  obtain ⟨hB, hchange⟩ := Finset.mem_filter.mp hB
  obtain ⟨hB₁, hB₂⟩ := Finset.mem_product.mp hB
  obtain ⟨hr, hs⟩ := listReconstruction K P Q r s R Rc h V B₀ B₁ B₂ hB₀
    (Finset.mem_powerset.mp hB₁) (Finset.mem_powerset.mp hB₂) hchange
  apply Finset.mem_product.mpr
  constructor
  · exact Finset.mem_image.mpr ⟨B₁ ∩ shared Rc V P Q,
      Finset.mem_powerset.mpr Finset.inter_subset_right, hr⟩
  · exact Finset.mem_image.mpr ⟨B₂ ∩ shared Rc V P Q,
      Finset.mem_powerset.mpr Finset.inter_subset_right, hs⟩

end SFLean.Full.W.RTW112
