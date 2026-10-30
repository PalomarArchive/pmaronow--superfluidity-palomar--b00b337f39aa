module

public import SFLean.W.RESID301.Eigenvector
public import SFLean.Full.Contrib.RESID301.Transport
public import SFLean.W.THX001.SpectralLower

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology

namespace SFLean.Full.W.RESID301
open Contrib Contrib.CFD Contrib.RESID301 Thermal.Energy

theorem native_family_weakEigenvector
    (q : SUPC.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : boundedField (fieldOnCell W))
    (P : ℝ → nativeSpace q J →L[ℂ] nativeSpace q J) (M : ℝ)
    (hP : FormEnergyFamily (H := Scalar (energy q).geometry J) (ι := Direction J)
      (nativeDomain q J : Set _)
      (fun u => fieldEnergy (fieldOnCell W) (THW007.jetEquiv (energy q).geometry J u)) P M)
    (e : ℝ) (u : Jet (energy q).geometry J)
    (hu : weakEigenvector (energy q).geometry (radius (energy q)) J (fieldOnCell W) e u)
    (f : nativeSpace q J) (hs : u.1 = f.val) (t : ℝ) (ht : 0 ≤ t) :
    (P t f).val = (Real.exp (-t*e) : ℂ) • u.1 := by
  let v : THW007.HilbertJet (energy q).geometry J := THW007.liftJet u hu.1
  have hv : v ∈ nativeDomain q J := (THW007.liftJet u hu.1).property
  have he : ∀ w ∈ (nativeDomain q J : Set _),
      formPair (fieldOnCell W) (THW007.jetEquiv (energy q).geometry J w)
        (THW007.jetEquiv (energy q).geometry J v) =
      (e : ℂ) * inner ℂ (Operators.scalar w) (Operators.scalar v) := by
    intro w hw
    rw [THW007.jetEquiv_liftJet, THX001.scalar_liftJet]
    exact hu.2 _ hw
  have h := family_weakEigenvector_action ⟨nativeDomain q J, rfl⟩
    (THX001.hilbert_formPairLaws hW) hP v hv e he f
    ((THX001.scalar_liftJet u hu.1).trans hs) t ht
  exact (congrArg Subtype.val h).trans (congrArg (fun z => (Real.exp (-t*e) : ℂ) • z) hs.symm)

theorem eigenvector_mem_nativeSpace (q : SUPC.Job) (J : ℕ)
    (u : Jet (energy q).geometry J)
    (hu : u ∈ Thermal.Energy.formDomain (energy q).geometry (radius (energy q)) J univ true) :
    u.1 ∈ nativeSpace q J := by
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  exact ⟨THW007.liftJet u hu, (THW007.liftJet u hu).property, THX001.scalar_liftJet u hu⟩

end SFLean.Full.W.RESID301
