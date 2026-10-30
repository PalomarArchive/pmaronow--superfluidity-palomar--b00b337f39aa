module

public import SFLean.W.RTW113.Components
public import SFLean.Full.Routes.StabilityNodes

@[expose] public section

namespace SFLean.Full.W.RTW113

open SFLean.Full.Routes

theorem router_baseline_eq_of_zero_overlap {K Rc : ℕ}
    {P Q : List (Cell K)} {r s : Set (Cell K) → Option (List (Cell K))}
    (hr : componentLocal P r) (hs : componentLocal Q s) (hRc : 2 ≤ Rc)
    (V B₀ B₁ B₂ : Finset (Cell K)) (hB₀ : B₀ ⊆ V) (hB₁ : B₁ ⊆ V)
    (hB₂ : B₂ ⊆ V) (hz : shared Rc V P Q = ∅)
    (hch : (↑(symmDiff B₁ B₀) : Set (Cell K)) ⊆ near 1 (outputCells (s B₂))) :
    r B₀ = r B₁ := by
  classical
  apply router_eq_of_agreement hr
  intro x hx
  by_contra h
  have hd : x ∈ symmDiff B₁ B₀ := by
    rw [Finset.mem_symmDiff]
    tauto
  have hxV : x ∈ V := by
    rcases Finset.mem_symmDiff.mp hd with hd | hd
    · exact hB₁ hd.1
    · exact hB₀ hd.1
  have hBV : (↑B₁ : Set (Cell K)) ⊆ V := hB₁
  have hB'V : (↑B₂ : Set (Cell K)) ⊆ V := hB₂
  have hshared := localize_explored_near_output hBV hB'V hs hRc hx hxV (hch hd)
  simp [hz] at hshared

theorem ZeroOverlapForwardStatement_holds : SFLean.Full.Routes.ZeroOverlapForwardStatement := by
  intro K P Q r s R Rc hctx V B₀ B₁ B₂ γ γ' hB₀ hB₁ hB₂ hzero hch hout
  rcases hctx with ⟨hK, hP, hQ, hPlen, hQlen, hr, hs, hRRc⟩
  have hRc : 2 ≤ Rc := by omega
  have hz : shared Rc V P Q = ∅ := Finset.card_eq_zero.mp hzero
  have hch' : localChanges B₀ B₁ B₂ (r B₁) (s B₂) := by
    rwa [hout.1, hout.2]
  constructor
  · exact (router_baseline_eq_of_zero_overlap hr hs hRc V B₀ B₁ B₂
      hB₀ hB₁ hB₂ hz hch'.1).trans hout.1
  · have hz' : shared Rc V Q P = ∅ := (shared_comm Rc V Q P).trans hz
    exact (router_baseline_eq_of_zero_overlap hs hr hRc V B₀ B₂ B₁
      hB₀ hB₂ hB₁ hz' hch'.2).trans hout.2

end SFLean.Full.W.RTW113
