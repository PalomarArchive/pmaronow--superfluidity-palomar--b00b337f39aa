module

public import SFLean.Full.Normal.FrameNodes
public import SFLean.Full.Operators.Fix.Generic
public import SFLean.Full.Operators.Fix.Reuse.OPW005.TorusTestLinearity
public import SFLean.Full.Operators.Fix.Reuse.OPW007.TorusInjective
public import SFLean.Full.Operators.Fix.Reuse.OPW011.InfiniteDimension
public import SFLean.W.OPW001.NamedLaw
public import SFLean.W.OPW002.ScalarTransport
public import SFLean.W.OPW003.FormDomainEquality
public import SFLean.W.OPW004.CompactTransfer
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.NIX006

open SFLean.Full.Operators SFLean.Full.Normal

theorem oldSpectrum : SFLean.Full.Normal.OldSpectrumStatement := by
  intro n hn L a ha hne
  have hclosed := kineticClosedTransfer (torusSmoothJets n L a)
    (Fix.Reuse.OPW005.TorusTestLinearityStatement_holds n L a)
    (Fix.Reuse.OPW007.TorusScalarInjectiveStatement_holds n L a)
  have hcompact := OPW004.OAICompactTransferStatement_holds
    OPW001.OAINamedLawStatement_holds OPW002.OAIScalarTransportStatement_holds
    OPW003.OAIFormDomainEqualityStatement_holds n L a ha
  have hinf := Fix.Reuse.OPW011.TorusInfiniteDimensionStatement_holds n hn L a ha hne
  exact spectralJets_spec _ _ _
    (Fix.minmaxSpectrum_v2 inferInstance _ _ _ hclosed (kineticPairLaws _) hcompact hinf)

theorem oldEigenbasis (n : ℕ) (hn : 0 < n) (L : Length) (a : ℝ) (ha : 0 < a)
    (hne : (torusAllowed n L a).Nonempty) :
    ∃ e : HilbertBasis ℕ ℂ (physicalSpace (torusFormDomain n L a)),
      ∀ k, (e k : TorusL2 n L) = scalar (eigenJet n L a k) := by
  have h := (oldSpectrum n hn L a ha hne).2
  let K := physicalSpace (torusFormDomain n L a)
  have hmem (k : ℕ) : scalar (eigenJet n L a k) ∈ K :=
    (Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨_, h.1 k, rfl⟩)
  let v : ℕ → K := fun k => ⟨scalar (eigenJet n L a k), hmem k⟩
  have hv : Orthonormal ℂ v := h.2.1.codRestrict K hmem
  have hbot : (Submodule.span ℂ (range v))ᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply Subtype.ext
    change (x : TorusL2 n L) = 0
    have hxort : (x : TorusL2 n L) ∈
        (Submodule.span ℂ (range (fun k => scalar (eigenJet n L a k))))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      apply Submodule.span_induction (p := fun y _ => inner ℂ y (x : TorusL2 n L) = 0)
        ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨k, rfl⟩
        exact (Submodule.mem_orthogonal _ _).mp hx (v k) (Submodule.subset_span ⟨k, rfl⟩)
      · simp
      · intro y z hy hz ihy ihz
        simp [inner_add_left, ihy, ihz]
      · intro c y hy ih
        simp [inner_smul_left, ih]
    have hxK : (x : TorusL2 n L) ∈
        (Submodule.span ℂ (range (fun k => scalar (eigenJet n L a k)))).topologicalClosure := by
      rw [h.2.2.1]
      exact x.property
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp
      (show (x : TorusL2 n L) ∈
        ((Submodule.span ℂ (range (fun k => scalar (eigenJet n L a k)))).topologicalClosure)ᗮ by
          simpa using hxort) _ hxK)
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot hv hbot, fun k => by
    change ((HilbertBasis.mkOfOrthogonalEqBot hv hbot) k : TorusL2 n L) = _
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]⟩

theorem CoefficientParsevalStatement_holds :
    SFLean.Full.Normal.CoefficientParsevalStatement := by
  intro n hn L a ha hne g
  obtain ⟨e, he⟩ := oldEigenbasis n hn L a ha hne
  have hp : HasSum (fun k => ‖inner ℂ (e k) g‖ ^ 2) (‖g‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, HilbertBasis.repr_apply_apply,
      Real.rpow_two, e.repr.norm_map] using
      lp.hasSum_norm (p := 2) (by norm_num) (e.repr g)
  have hsum := ENNReal.ofReal_tsum_of_nonneg
    (fun k => sq_nonneg ‖inner ℂ (e k) g‖) hp.summable
  rw [hp.tsum_eq] at hsum
  simpa only [Submodule.coe_inner, he, Submodule.norm_coe] using hsum.symm

end SFLean.Full.W.NIX006
