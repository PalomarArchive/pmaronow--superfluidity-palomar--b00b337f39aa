module

public import SFLean.Full.Response.MomentumNodes
public import SFLean.Full.Operators.Fix.Reuse.OPW005.TorusTestLinearity
public import SFLean.Full.Operators.Fix.Reuse.OPW007.TorusInjective

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.W.WRX020

open SFLean.Full.Operators SFLean.Full.Response

theorem scalar_blockJet {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (k : ℕ) (c : Fin (B.size k) → ℂ) :
    blockScalar B k c = ∑ i, c i • scalar (B.vector k i) := by
  exact map_sum (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => TorusL2 N L)
    none) (fun i => c i • B.vector k i) Finset.univ |>.trans (by
      simp only [map_smul]
      rfl)

theorem block_orthonormal {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (hB : SpectralBlocks B) (k : ℕ) :
    Orthonormal ℂ (fun i : Fin (B.size k) => scalar (B.vector k i)) := by
  exact hB.2.2.2.1.comp (fun i => ⟨k, i⟩)
    (by intro i j h; exact eq_of_heq (Sigma.mk.inj h).2)

def formSubmodule (N : ℕ) (L : Length) (a : ℝ) : Submodule ℂ (TorusJet N L) :=
  (SFLean.Full.Operators.Fix.Reuse.OPW005.torusSmoothSubmodule N L a).topologicalClosure

theorem formSubmodule_coe (N : ℕ) (L : Length) (a : ℝ) :
    (formSubmodule N L a : Set (TorusJet N L)) = torusFormDomain N L a := by
  rfl

theorem blockJet_mem {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (hB : SpectralBlocks B) (k : ℕ)
    (c : Fin (B.size k) → ℂ) : blockJet B k c ∈ torusFormDomain N L a := by
  change blockJet B k c ∈ formSubmodule N L a
  exact Submodule.sum_mem _ (fun i _ =>
    (formSubmodule N L a).smul_mem (c i) (hB.2.2.1 k i))

theorem block_eigen_equation {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (hB : SpectralBlocks B) (k : ℕ)
    (c : Fin (B.size k) → ℂ) (v : TorusJet N L) (hv : v ∈ torusFormDomain N L a) :
    kineticPair v (blockJet B k c) =
      (B.energy k : ℂ) * inner ℂ (scalar v) (blockScalar B k c) := by
  have he : blockScalar B k c ∈ energyVectors N L a (B.energy k) :=
    (hB.2.2.2.2.2.1 k).le ⟨c, rfl⟩
  obtain ⟨u, hu, hs, heq⟩ := he
  have hu_eq : u = blockJet B k c :=
    SFLean.Full.Operators.Fix.Reuse.OPW007.TorusScalarInjectiveStatement_holds
      N L a hu (blockJet_mem B hB k c) hs
  subst u
  exact heq v hv

theorem block_kinetic {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (hB : SpectralBlocks B) (k : ℕ)
    (c : Fin (B.size k) → ℂ) :
    kinetic (blockJet B k c) = B.energy k * ‖blockScalar B k c‖ ^ 2 := by
  have h := block_eigen_equation B hB k c (blockJet B k c) (blockJet_mem B hB k c)
  have hr := congrArg Complex.re h
  simpa [kineticPair, kinetic, inner_self_eq_norm_sq_to_K, blockScalar,
    ← Complex.ofReal_pow] using hr

end SFLean.Full.W.WRX020
