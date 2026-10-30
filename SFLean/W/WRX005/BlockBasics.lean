module

public import SFLean.Full.Response.BlockOperatorNodes
public import SFLean.Full.Operators.Fix.Reuse.OPW005.TorusTestLinearity

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace SFLean.Full.W.WRX005
open SFLean.Full.Response SFLean.Full.Operators

variable {N : ℕ} {L : Length} {a : ℝ}

def scalarLM : TorusJet N L →ₗ[ℂ] TorusL2 N L :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => TorusL2 N L) none).toLinearMap

@[simp] theorem scalarLM_apply (u : TorusJet N L) : scalarLM u = scalar u := rfl

def blockJetLM (B : EnergyBlocks N L a) (k : ℕ) :
    (Fin (B.size k) → ℂ) →ₗ[ℂ] TorusJet N L where
  toFun := blockJet B k
  map_add' c d := by simp [blockJet, add_smul, Finset.sum_add_distrib]
  map_smul' z c := by simp [blockJet, mul_smul, Finset.smul_sum]

def blockScalarLM (B : EnergyBlocks N L a) (k : ℕ) :
    (Fin (B.size k) → ℂ) →ₗ[ℂ] TorusL2 N L := scalarLM.comp (blockJetLM B k)

@[simp] theorem blockJetLM_apply (B : EnergyBlocks N L a) (k c) :
    blockJetLM B k c = blockJet B k c := rfl

@[simp] theorem blockScalarLM_apply (B : EnergyBlocks N L a) (k c) :
    blockScalarLM B k c = blockScalar B k c := rfl

theorem blockScalar_sum (B : EnergyBlocks N L a) (k c) :
    blockScalar B k c = ∑ i, c i • scalar (B.vector k i) := by
  change scalarLM (∑ i, c i • B.vector k i) = _
  simp only [map_sum, map_smul, scalarLM_apply]

theorem blockJet_mem (B : EnergyBlocks N L a) (hB : SpectralBlocks B) (k c) :
    blockJet B k c ∈ torusFormDomain N L a := by
  let Q := (SFLean.Full.Operators.Fix.Reuse.OPW005.torusSmoothSubmodule N L a).topologicalClosure
  change blockJet B k c ∈ Q
  exact Q.sum_mem (fun i _ => Q.smul_mem _ (hB.2.2.1 k i))

theorem blockScalar_mem (B : EnergyBlocks N L a) (hB : SpectralBlocks B) (k c) :
    blockScalar B k c ∈ torusSpace N L a :=
  subset_closure (Submodule.subset_span ⟨_, blockJet_mem B hB k c, rfl⟩)

def blockPhysicalLM (B : EnergyBlocks N L a) (hB : SpectralBlocks B) (k : ℕ) :
    (Fin (B.size k) → ℂ) →ₗ[ℂ] torusSpace N L a :=
  (blockScalarLM B k).codRestrict _ (blockScalar_mem B hB k)

@[simp] theorem blockPhysicalLM_coe (B : EnergyBlocks N L a) (hB : SpectralBlocks B) (k c) :
    (blockPhysicalLM B hB k c : TorusL2 N L) = blockScalar B k c := rfl

theorem blockScalar_single (B : EnergyBlocks N L a) (k : ℕ) (i : Fin (B.size k)) :
    blockScalar B k (Pi.single i 1) = scalar (B.vector k i) := by
  classical
  simp [blockScalar_sum, Pi.single_apply, ite_smul]

end SFLean.Full.W.WRX005
