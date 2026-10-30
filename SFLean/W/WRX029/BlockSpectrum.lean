module

public import SFLean.W.WRX029.Enumeration
public import SFLean.Full.Response.TraceNodes
public import SFLean.Full.Operators.Fix.Reuse.OPW005.TorusTestLinearity
public import SFLean.Full.Operators.Fix.Reuse.OPW007.TorusInjective
public import SFLean.Full.Operators.Fix.Reuse.OPW064.Minmax

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators

namespace SFLean.Full.W.WRX029
open SFLean.Full.Response SFLean.Full.Operators

theorem blockScalar_single {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (k : ℕ) (i : Fin (B.size k)) :
    blockScalar B k (Pi.single i 1) = scalar (B.vector k i) := by
  simp [blockScalar, blockJet, Pi.single_apply, ite_smul]

theorem block_vector_equation {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (hB : SpectralBlocks B) (k : ℕ) (i : Fin (B.size k))
    (v : TorusJet N L) (hv : v ∈ torusFormDomain N L a) :
    kineticPair v (B.vector k i) =
      (B.energy k : ℂ) * inner ℂ (scalar v) (scalar (B.vector k i)) := by
  have hmem : scalar (B.vector k i) ∈ energyVectors N L a (B.energy k) := by
    rw [← hB.2.2.2.2.2.1 k]
    exact ⟨Pi.single i 1, blockScalar_single B k i⟩
  obtain ⟨u, hu, heq, heig⟩ := hmem
  have hueq : u = B.vector k i :=
    Fix.Reuse.OPW007.TorusScalarInjectiveStatement_holds N L a hu (hB.2.2.1 k i) heq
  subst u
  exact heig v hv

theorem block_minmax_enumeration {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (hB : SpectralBlocks B) :
    ∃ e : ℕ ≃ Σ k, Fin (B.size k), ∀ n,
      minmax scalar (torusFormDomain N L a) kinetic n = (B.energy (e n).1 : EReal) := by
  let e := blockEnumeration B.size (fun k => (hB.2.1 k).2)
  let u : ℕ → TorusJet N L := fun n => B.vector (e n).1 (e n).2
  have hfamily : IsEigenfamily (torusFormDomain N L a) kineticPair
      (fun n => B.energy (e n).1) u := by
    refine ⟨fun n => hB.2.2.1 _ _, hB.2.2.2.1.comp e e.injective, ?_, ?_, ?_⟩
    · have hrange : range (fun n => scalar (u n)) =
          range (fun i : Σ k, Fin (B.size k) => scalar (B.vector i.1 i.2)) := by
        exact e.surjective.range_comp
          (fun i : Σ k, Fin (B.size k) => scalar (B.vector i.1 i.2))
      rw [hrange]
      exact hB.2.2.2.2.1
    · exact hB.1.monotone.comp (blockEnumeration_first_monotone _ _)
    · intro n v hv
      exact block_vector_equation B hB _ _ v hv
  have hclosed : IsClosedForm (torusFormDomain N L a) kinetic :=
    kineticClosedTransfer _ (Fix.Reuse.OPW005.TorusTestLinearityStatement_holds N L a)
      (Fix.Reuse.OPW007.TorusScalarInjectiveStatement_holds N L a)
  exact ⟨e, Fix.Reuse.OPW064.MinmaxCharacterizationStatement_holds
    _ _ _ _ _ hclosed (kineticPairLaws _) hfamily⟩

end SFLean.Full.W.WRX029
