module

public import SFLean.W.THX006.JetReconstruction
public import SFLean.W.THX002.Symmetry

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Classical MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.RESID11

open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW008 SFLean.Full.W.THX006

def blockSwap (i k : ℕ) : Equiv.Perm (Fin (i+k)) :=
  (finCongr (Nat.add_comm i k)).trans finAddFlip

theorem append_blockSwap (i k : ℕ) (X : Config i) (Z : Config k) :
    (fun t => Fin.append X Z (blockSwap i k t)) =
      Fin.append Z X ∘ Fin.cast (Nat.add_comm k i).symm := by
  have hh (t : Fin (k+i)) :
      Fin.append X Z (finAddFlip t) = Fin.append Z X t := by
    induction t using Fin.addCases with
    | left t => simp
    | right t => simp
  funext t
  exact hh (Fin.cast (Nat.add_comm i k) t)

theorem scalarSlice_right_coe {g : Geometry} {r : ℝ} {i k : ℕ}
    {u : Jet g (i+k)} (hu : u ∈ formDomain g r (i+k) univ true) :
    ∀ᵐ Z ∂configLaw g k, ∀ᵐ X ∂configLaw g i,
      scalarSlice g i k u.1 Z X =
        u.1 (Fin.append Z X ∘ Fin.cast (Nat.add_comm k i).symm) := by
  let := configLaw_sigmaFinite g i
  let := configLaw_sigmaFinite g k
  have hsym := SFLean.Full.W.THX002.formDomain_scalar_permute hu (blockSwap i k)
  have hprod := (append_measurePreserving g i k).quasiMeasurePreserving.ae hsym
  have hswap := (Measure.measurePreserving_swap
    (μ := configLaw g k) (ν := configLaw g i)).quasiMeasurePreserving.ae hprod
  have hsym' := Measure.ae_ae_of_ae_prod hswap
  filter_upwards [scalarSlice_coe g i k u.1, hsym'] with Z hZ hs
  filter_upwards [hZ, hs] with X hX hsymX
  change u.1 (fun t => Fin.append X Z (blockSwap i k t)) = u.1 (Fin.append X Z) at hsymX
  rw [append_blockSwap] at hsymX
  exact hX.trans hsymX.symm

theorem sliceEnsemble_right_coe {g : Geometry} {r : ℝ} {i k : ℕ}
    {σ : State g (i+k)} (hσ : stateValid r univ σ) (n : ℕ) :
    ∀ᵐ Z ∂configLaw g k, ∀ᵐ X ∂configLaw g i,
      (sliceEnsemble g i k σ (n,Z)).1 X =
        (Real.sqrt (σ.weight n) : ℂ) *
          (σ.vector n).1 (Fin.append Z X ∘ Fin.cast (Nat.add_comm k i).symm) := by
  by_cases hn : 0 < σ.weight n
  · filter_upwards [scalarSlice_right_coe (hσ.2.2.1 n hn).1] with Z hZ
    filter_upwards [hZ, Lp.coeFn_smul (Real.sqrt (σ.weight n) : ℂ)
      (scalarSlice g i k (σ.vector n).1 Z)] with X hX hsmul
    exact hsmul.trans (congrArg ((Real.sqrt (σ.weight n) : ℂ) * ·) hX)
  · have hz : σ.weight n = 0 := le_antisymm (le_of_not_gt hn) (hσ.1 n)
    filter_upwards [] with Z
    filter_upwards [Lp.coeFn_smul (Real.sqrt (σ.weight n) : ℂ)
      (scalarSlice g i k (σ.vector n).1 Z)] with X hX
    change ((Real.sqrt (σ.weight n) : ℂ) • scalarSlice g i k (σ.vector n).1 Z) X = _
    simpa only [hz, Real.sqrt_zero, Complex.ofReal_zero, Pi.smul_apply,
      smul_eq_mul, zero_mul] using hX

theorem rightEnsemble_exists {g : Geometry} {r : ℝ} {J i k : ℕ}
    (h : i+k = J) {σ : State g J} (hσ : stateValid r univ σ) (hk : finiteKinetic σ) :
    ∃ v : ℕ × Config k → Jet g i,
      MemLp v 2 (Measure.count.prod (configLaw g k)) ∧
      (∀ᵐ z ∂Measure.count.prod (configLaw g k),
        v z ∈ formDomain g r i univ true) ∧
      ∀ n, ∀ᵐ Z ∂configLaw g k, ∀ᵐ X ∂configLaw g i,
        (v (n,Z)).1 X = (Real.sqrt (σ.weight n) : ℂ) *
          (σ.vector n).1 (Fin.append Z X ∘ Fin.cast ((Nat.add_comm k i).trans h).symm) := by
  subst J
  exact ⟨sliceEnsemble g i k σ, sliceEnsemble_memLp hσ hk,
    sliceEnsemble_mem_formDomain hσ, sliceEnsemble_right_coe hσ⟩

end SFLean.Full.W.RESID11
