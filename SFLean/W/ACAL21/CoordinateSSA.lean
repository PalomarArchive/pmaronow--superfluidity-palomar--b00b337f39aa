module

public import SFLean.W.ACAL21.Triple
public import SFLean.W.ACAL21.TensorSwap
public import SFLean.W.BHYP.SSA

@[expose] public section

noncomputable section
open scoped BigOperators Topology

namespace SFLean.Full.W.ACAL21
open Thermal.Energy
open Contrib.ACAL21

theorem CoordinateSSAStatement_of_residuals
    (hTensor : TensorBasesStatement)
    (hComposition : MarginalCompositionStatement)
    (hTrace : ProductKernelTraceStatement) : Contrib.ACAL.CoordinateSSAStatement := by
  intro _hssa p hg j m hm hmj σ hσ _hkin ρ₀ ρ₁ ρ₂
    hm₀ hm₁ hm₂ h₀ h₁ h₂ hf₀ hf₁ hf₂
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨one, middle, left, full, hProduct₀, hProduct₁⟩ := hTensor p.geometry hg n
  have hswap := tensorBases_swap one middle left full hProduct₀ hProduct₁
  have hσs := THW016.stateValid_spectral hσ
  have h₀s := THW016.stateValid_spectral h₀
  have h₁s := THW016.stateValid_spectral h₁
  have h₂s := THW016.stateValid_spectral h₂
  have hret₁ : coordinateMarginal (Nat.le_add_right (n+1) 1) ρ₂ ρ₁ :=
    hComposition p.geometry (n+1) ((n+1)+1) j (by omega) (by omega)
      σ ρ₂ ρ₁ hσs h₂s h₁s hm₁ hm₂
  have hret₀ : coordinateMarginal (Nat.le_add_right n 1) ρ₁ ρ₀ :=
    hComposition p.geometry n (n+1) j (by omega) (by omega)
      σ ρ₁ ρ₀ hσs h₁s h₀s hm₀ hm₁
  have hleft := hTrace p.geometry (n+1) (ℕ × MiddleIndex n) ℕ
    left one full hProduct₁ ρ₂ ρ₁ h₂s h₁s hret₁
  have hmiddle : ∀ x y, statePair ρ₀ (middle x) (middle y) =
      ∑' a, statePair ρ₁ (left (a,x)) (left (a,y)) := by
    have ht := hTrace p.geometry n (MiddleIndex n) ℕ middle one
      (reindexBasis left (Equiv.prodComm _ _)) hProduct₀ ρ₁ ρ₀ h₁s h₀s hret₀
    simpa using ht
  let s := physicalTriple middle left full ρ₀ ρ₁ ρ₂
  have hc : Entropy.Compatible s :=
    physicalTriple_compatible middle left full h₀s h₁s h₂ hleft hmiddle hswap
  have hd : Entropy.TripleDensity s := physicalTriple_density middle left full h₀s h₁s h₂s
  have hf : Entropy.TripleFinite s :=
    physicalTriple_finite middle left full h₀s h₁s h₂s hf₀ hf₁ hf₂
  have hs := BHYP.StrongSubadditivityStatement_holds ℕ (MiddleIndex n) ℕ s hc hd hf
  have he := physicalTriple_entropy middle left full h₀s h₁s h₂s hf₀ hf₁ hf₂
  have he₀ := congrFun he 0
  have he₁ := congrFun he 1
  have he₂ := congrFun he 2
  have he₃ := congrFun he 3
  change Entropy.tripleEntropy s 0 = entropy ρ₂ at he₀
  change Entropy.tripleEntropy s 1 = entropy ρ₀ at he₁
  change Entropy.tripleEntropy s 2 = entropy ρ₁ at he₂
  change Entropy.tripleEntropy s 3 = entropy ρ₁ at he₃
  rw [he₀, he₁, he₂, he₃] at hs
  linarith

end SFLean.Full.W.ACAL21
