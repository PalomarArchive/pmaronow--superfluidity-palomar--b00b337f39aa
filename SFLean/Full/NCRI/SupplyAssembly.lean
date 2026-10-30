module

public import SFLean.Full.NCRI.BridgeNodes

@[expose] public section

/-! Proved deterministic usefulness and the H-before-time-before-density assembly. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.NCRI

theorem certificate_mono {N : ℕ} (s : Spatial) (H H' D α t : ℝ) (v : Cell)
    (x : ConfigurationPath N) (hH : H ≤ H') (hD : 0 ≤ D)
    (hc : certificate s H D α t v x) : certificate s H' D α t v x := by
  rcases hc with ⟨h1,h2,h3,h4,h5,h6⟩
  exact ⟨h1,h2,h3,h4.trans (mul_le_mul_of_nonneg_right hH hD),h5,h6⟩

theorem jointAt_Hmono {s : Spatial} {p H H' t D₀ : ℝ}
    (h : jointAt s p H t D₀) (hH : H ≤ H') : jointAt s p H' t D₀ := by
  intro Ω hΩ K hK N hN α hα T
  dsimp only
  intro hDD hDtwo hT ht hβ A hA
  apply (measure_mono ?_).trans (h Ω hΩ K hK N hN α hα T hDD hDtwo hT ht hβ A hA)
  intro x hx v hv hc
  exact hx v hv (certificate_mono s H H' _ α t v x hH (by linarith) hc)

def deterministicSupply (s : Spatial) (H t D₀ : ℝ) : Prop :=
  ∀ D ≥ D₀, ∀ α ∈ Icc (s.alpha0/2) (2*s.alpha0),
    ∀ (N : ℕ) (v : Cell) (x : ConfigurationPath N), certificate s H D α t v x →
    ((starters v (x 0)).card : ℝ) ≤ H*D ∧
    s.ell*D/2 ≤ ((eligibleLabels s D α t v x).card : ℝ) ∧
    (9/10 : ℝ)*((eligibleLabels s D α t v x).card : ℝ) ≤
      ((usefulLabels s D α t v x).card : ℝ)

def DeterministicSupplyStatement (s : Spatial) : Prop :=
  ∀ H : ℝ, 0 < H → ∃ tbar ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) tbar,
    ∃ D₀ : ℝ, 2 < D₀ ∧ deterministicSupply s H t D₀

theorem deterministic_supply (s : Spatial) (hs : bridgeSpatial s)
    (hEligible : EligibleCountStatement) (hList : UsefulListStatement) :
    DeterministicSupplyStatement s := by
  classical
  intro H hH
  obtain ⟨tbar, htbar, ht⟩ := hList s hs H hH
  refine ⟨tbar, htbar, ?_⟩
  intro t htt
  obtain ⟨D₀, hD₀, hD⟩ := ht t htt
  refine ⟨D₀, hD₀, ?_⟩
  intro D hDD α hα N v x hcert
  have hDpos : 2 < D := hD₀.trans_le hDD
  have hαpos : 0 < α := by have h := hs.1.1; linarith [hα.1]
  obtain ⟨hstart, helig⟩ := hEligible s H D α t hs.1 hDpos hαpos htt.1 N v x hcert
  refine ⟨hstart, helig, ?_⟩
  have hI : ∀ i ∈ eligibleLabels s D α t v x, eligible s D α t v x i := by
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  exact hD D hDD α hα N v x hcert.2.2.2.1 hcert.2.2.2.2.1
    (eligibleLabels s D α t v x) hI helig

theorem jointAt_mono {s : Spatial} {p H t D₀ D₁ : ℝ}
    (h : jointAt s p H t D₀) (hD : D₀ ≤ D₁) : jointAt s p H t D₁ := by
  intro Ω hΩ K hK N hN α hα T
  dsimp only
  intro hD₁ hDtwo hT ht hβ A hA
  exact h Ω hΩ K hK N hN α hα T (hD.trans hD₁) hDtwo hT ht hβ A hA

theorem deterministicSupply_mono {s : Spatial} {H t D₀ D₁ : ℝ}
    (h : deterministicSupply s H t D₀) (hD : D₀ ≤ D₁) : deterministicSupply s H t D₁ := by
  intro D hDD
  exact h D (hD.trans hDD)

def SupplySelectionStatement (s : Spatial) : Prop :=
  ContainerJointSupplyStatement s → DeterministicSupplyStatement s →
  ∀ p ∈ Ioo (0 : ℝ) 1, ∀ cap : ℝ → ℝ, (∀ H > 0, 0 < cap H) →
    ∃ H : ℝ, 0 < H ∧ ∃ t ∈ Ioc (0 : ℝ) 1, t ≤ cap H ∧
      ∃ D₀ : ℝ, 2 < D₀ ∧ jointAt s p H t D₀ ∧ deterministicSupply s H t D₀

theorem supply_selection (s : Spatial) : SupplySelectionStatement s := by
  intro hSupply hDet p hp cap hcap
  obtain ⟨H, hH, t₁, ht₁, hJ⟩ := hSupply p hp
  obtain ⟨t₂, ht₂, hD⟩ := hDet H hH
  let t := min (min t₁ t₂) (cap H)/2
  have hmpos : 0 < min (min t₁ t₂) (cap H) :=
    lt_min (lt_min ht₁.1 ht₂.1) (hcap H hH)
  have htpos : 0 < t := div_pos hmpos (by norm_num)
  have hhalf : t ≤ min (min t₁ t₂) (cap H) := by dsimp [t]; linarith
  have ht₁' : t ≤ t₁ := by
    exact hhalf.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht₂' : t ≤ t₂ := by
    exact hhalf.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htcap : t ≤ cap H := by
    exact hhalf.trans (min_le_right _ _)
  obtain ⟨D₁, hD₁, hJ₁⟩ := hJ t ⟨htpos, ht₁'⟩
  obtain ⟨D₂, hD₂, hDet₂⟩ := hD t ⟨htpos, ht₂'⟩
  exact ⟨H, hH, t, ⟨htpos, ht₁'.trans ht₁.2⟩, htcap,
    max D₁ D₂, hD₁.trans_le (le_max_left _ _),
      jointAt_mono hJ₁ (le_max_left _ _), deterministicSupply_mono hDet₂ (le_max_right _ _)⟩

theorem successful_stays_in_container {N : ℕ} (s : Spatial) (D α t : ℝ)
    (U : Set R3) (v : Cell) (x : ConfigurationPath N) (i : Fin N)
    (hv : interior U 64 v) {p : Path} (hp : p ∈ successful s D α t v x i) :
    ∀ a : Time, p a ∈ U := by
  intro a
  apply interior_closedBall hv (R := 10) (by norm_num)
  exact Metric.mem_closedBall.mpr (hp.1.2 a)

end SFLean.Full.NCRI
