module

public import SFLean.W.ARM1801.LiftInsertion
public import SFLean.W.ARM1801.Periodicity
public import SFLean.W.THW003.Identification
public import SFLean.W.ARM18.Symmetry

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace SFLean.Full.W.ARM1801

open SFLean.Full.Thermal.Energy
open SFLean.Full.Operators (TorusJet torusLaw scalar gradient)
open SFLean.Full.Normal (HasWeakGradient)

theorem namedProject_preserving (j : ℕ) (L : OAI.HardSphere.Length) :
    MeasurePreserving (OAI.HardSphere.project j L) (configLaw (.torus L) j) (torusLaw j L) := by
  rw [SFLean.Full.W.NIX024.torusLaw_eq]
  exact SFLean.Full.W.THW003.project_preserving j L

theorem namedRepresentative_preserving (j : ℕ) (L : OAI.HardSphere.Length) :
    MeasurePreserving (OAI.HardSphere.representative j L) (torusLaw j L)
      (configLaw (.torus L) j) := by
  rw [SFLean.Full.W.NIX024.torusLaw_eq]
  exact SFLean.Full.W.THW003.representative_preserving j L

def cellNamedJet (j : ℕ) (L : OAI.HardSphere.Length) :
    Jet (.torus L) j →L[ℂ] TorusJet j L :=
  (SFLean.Full.W.NIX024.namedJetMap j L).comp
    (SFLean.Full.W.THW003.jetTransport j L).toContinuousLinearMap

theorem cell_scalarTransport_ae {L : OAI.HardSphere.Length} {j : ℕ} (u : Scalar (.torus L) j) :
    (SFLean.Full.W.THW003.scalarTransport j L u : OAI.HardSphere.Configuration j L → ℂ)
      =ᵐ[torusLaw j L] fun Z => u (OAI.HardSphere.representative j L Z) := by
  have h := Lp.coeFn_compMeasurePreserving u
    (SFLean.Full.W.THW003.representative_preserving j L)
  rw [SFLean.Full.W.NIX024.torusLaw_eq]
  exact h

theorem cellNamedJet_representative_ae {L : OAI.HardSphere.Length} {j : ℕ}
    (u : Jet (.torus L) j) :
    ∀ᵐ Z ∂torusLaw j L,
      scalar (cellNamedJet j L u) Z = u.1 (OAI.HardSphere.representative j L Z) ∧
      ∀ p : Direction j,
        gradient (cellNamedJet j L u) p Z = u.2 p (OAI.HardSphere.representative j L Z) := by
  have hs : scalar (cellNamedJet j L u) =ᵐ[torusLaw j L]
      fun Z => u.1 (OAI.HardSphere.representative j L Z) := by
    exact (SFLean.Full.W.NIX024.coe_scalarLawEquiv_symm
      (SFLean.Full.W.THW003.scalarTransport j L u.1)).trans (cell_scalarTransport_ae u.1)
  have hg (p : Direction j) : gradient (cellNamedJet j L u) p =ᵐ[torusLaw j L]
      fun Z => u.2 p (OAI.HardSphere.representative j L Z) := by
    exact (SFLean.Full.W.NIX024.coe_scalarLawEquiv_symm
      (SFLean.Full.W.THW003.scalarTransport j L (u.2 p))).trans
        (cell_scalarTransport_ae (u.2 p))
  filter_upwards [hs, ae_all_iff.mpr hg] with Z hZ hgZ
  exact ⟨hZ, hgZ⟩

theorem cellNamedJet_project_ae {L : OAI.HardSphere.Length} {j : ℕ}
    (u : Jet (.torus L) j) :
    ∀ᵐ X ∂configLaw (.torus L) j,
      scalar (cellNamedJet j L u) (OAI.HardSphere.project j L X) = u.1 X ∧
      ∀ p : Direction j,
        gradient (cellNamedJet j L u) p (OAI.HardSphere.project j L X) = u.2 p X := by
  filter_upwards [(namedProject_preserving j L).quasiMeasurePreserving.ae
    (cellNamedJet_representative_ae u), SFLean.Full.W.THW003.representative_project_ae j L]
    with X hX hrep
  exact ⟨hX.1.trans (congrArg u.1 hrep),
    fun p => (hX.2 p).trans (congrArg (u.2 p) hrep)⟩

theorem cellJet_donor_domain {L : OAI.HardSphere.Length} {r : ℝ} {j : ℕ}
    {u : Jet (.torus L) j} (hu : u ∈ formDomain (.torus L) r j univ false) :
    SFLean.Full.W.THW003.jetTransport j L u ∈ OAI.HardSphere.dirichletDomain j L r := by
  rw [← SFLean.Full.W.THW003.jetTransport_formDomain]
  exact ⟨u, hu, rfl⟩

theorem cellNamedJet_weak {L : OAI.HardSphere.Length} {r : ℝ} {j : ℕ}
    {u : Jet (.torus L) j} (hu : u ∈ formDomain (.torus L) r j univ false) :
    HasWeakGradient j L (fun Z => scalar (cellNamedJet j L u) Z)
      (gradient (cellNamedJet j L u)) := by
  apply SFLean.Full.W.NIX024.hasWeakGradient_of_donorJetMap_mem
  change SFLean.Full.W.NIX024.donorJetMap j L
    (SFLean.Full.W.NIX024.namedJetMap j L (SFLean.Full.W.THW003.jetTransport j L u)) ∈ _
  rw [SFLean.Full.W.NIX024.donorJetMap_namedJetMap]
  exact cellJet_donor_domain hu

theorem insertionRelation_named {L : OAI.HardSphere.Length} {r : ℝ} {w : Orbital}
    {j : ℕ} {u : Jet (.torus L) j} {v : Jet (.torus L) (j+1)}
    (hrel : insertionRelation r w u v) :
    (fun Z => scalar (cellNamedJet (j+1) L v) Z) =ᵐ[torusLaw (j+1) L]
      (fun Z => scalar (cellNamedJet j L u) (SFLean.Full.Normal.tailConfiguration Z) *
        quotientMultiplier L r w Z) := by
  have ht := (SFLean.Full.W.NIX024.tail_quasiPreserving j L).ae
    (cellNamedJet_representative_ae u)
  have hp := (namedRepresentative_preserving (j+1) L).quasiMeasurePreserving.ae hrel
  filter_upwards [cellNamedJet_representative_ae v, ht, hp] with Z hv hu hZ
  rw [hv.1, hu.1]
  exact hZ

end SFLean.Full.W.ARM1801
