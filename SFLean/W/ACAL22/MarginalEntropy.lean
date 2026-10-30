module

public import SFLean.Full.Contrib.ACAL.Energy
public import SFLean.W.ACAL22.EntropySequence
public import SFLean.W.THW025.RetainedMarginal
public import SFLean.W.THW024.StateEntropy
public import SFLean.W.THW051.TorusOrbital

@[expose] public section

noncomputable section

open Classical MeasureTheory Set

namespace SFLean.Full.W.ACAL22

open SFLean.Full.Thermal.Energy

/-- Retained-coordinate entropy concavity gives the guarded physical comparison. -/
theorem MarginalEntropyStatement_holds :
    SFLean.Full.Contrib.ACAL.MarginalEntropyStatement := by
  intro hke hret hssa p hg j i hi hipos σ hσ hkin hS
  obtain ⟨_, _, hbound⟩ := hke 1 zero_lt_one
  have hmeasure : pointLaw p.geometry (physicalRegion p.geometry ∩ univ) ≠ ⊤ := by
    simpa only [inter_univ] using (THW051.geometry_measure_of_valid p.geometry hg).1
  have hfinite (n : ℕ) (τ : State p.geometry n)
      (hτ : stateValid (radius p) univ τ) (hkτ : finiteKinetic τ) : finiteEntropy τ :=
    (hbound zero_lt_one p.geometry hg (radius p) n univ τ isOpen_univ hmeasure
      hτ hkτ 1 zero_lt_one).1
  have hfamily : ∀ n (hn : n ≤ j), ∃ ρ : State p.geometry n,
      stateValid (radius p) univ ρ ∧ finiteKinetic ρ ∧ finiteEntropy ρ ∧
      (j : ℝ)*stateKinetic ρ = (n : ℝ)*stateKinetic σ ∧
      coordinateMarginal hn σ ρ ∧ (n = j → entropy ρ = entropy σ) := by
    intro n hn
    by_cases hnj : n = j
    · subst n
      exact ⟨σ, hσ, hkin, hS, rfl, THW025.coordinateMarginal_self σ, fun _ => rfl⟩
    · obtain ⟨ρ, hρ, hkρ, heρ, hmρ⟩ := hret p hg j n hn σ hσ hkin
      exact ⟨ρ, hρ, hkρ, hfinite n ρ hρ hkρ, heρ, hmρ, fun he => (hnj he).elim⟩
  choose ρ hvalid hkinetic hentropy henergy hmarginal hterminal using hfamily
  let s : ℕ → ℝ := fun n => if hn : n ≤ j then entropy (ρ n hn) else 0
  have hs (n : ℕ) (hn : n ≤ j) : s n = entropy (ρ n hn) := dite_eq_left hn
  have hzero : s 0 = 0 :=
    (hs 0 (Nat.zero_le j)).trans (THW024.vacuum_entropy (hvalid 0 (Nat.zero_le j)))
  have hconcave : ∀ m, 1 ≤ m → m < j → s (m+1) + s (m-1) ≤ 2*s m := by
    intro m hm hmj
    rw [hs (m+1) (by omega), hs (m-1) (by omega), hs m (by omega)]
    exact hssa p hg j m hm hmj σ hσ hkin
      (ρ (m-1) (by omega)) (ρ m (by omega)) (ρ (m+1) (by omega))
      (hmarginal (m-1) (by omega)) (hmarginal m (by omega))
      (hmarginal (m+1) (by omega))
      (hvalid (m-1) (by omega)) (hvalid m (by omega)) (hvalid (m+1) (by omega))
      (hentropy (m-1) (by omega)) (hentropy m (by omega))
      (hentropy (m+1) (by omega))
  have hcomparison := entropySequence_perParticle s j hzero hconcave i hipos hi
  rw [hs j le_rfl, hterminal j le_rfl rfl, hs i hi] at hcomparison
  exact ⟨ρ i hi, hvalid i hi, hkinetic i hi, hentropy i hi,
    hmarginal i hi, henergy i hi, hcomparison⟩

end SFLean.Full.W.ACAL22
