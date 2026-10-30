module

public import SFLean.W.LTX082.Coordinates
public import SFLean.Full.Torus.UpstreamContracts

@[expose] public section

noncomputable section
open Set
open scoped BigOperators
namespace SFLean.Full.W.LTX082
open Defs.Paths

theorem certificate_iff (p : Torus.SlabParams) (hK : 1 ≤ (Torus.side p).val)
    (hD : 0 < Torus.D p) (H : ℝ) (v : Torus.Cell p) (x : Torus.SlabSample p) :
    Torus.certificate p H v x ↔
      ThermalLocal.certificate (Torus.side p) (localParams p H) v x.2.2 := by
  classical
  have hi : Torus.initial p x = x.2.2 zeroTime := rfl
  have ht : Torus.terminal p x = x.2.2 oneTime := rfl
  have ho : Torus.occupancy p (Torus.initial p x) v =
      (ThermalLocal.starts (Torus.side p)
        (ThermalLocal.cellCenter (Torus.side p) v) (x.2.2 zeroTime)).card := by
    unfold Torus.occupancy ThermalLocal.starts
    rw [hi]
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, inCell_iff p hK]
  have hc (X : Configuration p.N (Torus.side p)) : Torus.closeCount p X v =
      (ThermalLocal.closeLabels (Torus.side p) (Torus.s0 p)
        (ThermalLocal.cellCenter (Torus.side p) v) X).card := rfl
  have hv : Torus.visitors p x v =
      ThermalLocal.visitors (Torus.side p) (ThermalLocal.cellCenter (Torus.side p) v)
        x.2.2 := rfl
  have hl : ((Torus.visitors p x v).filter
      (fun i => 1 < Torus.diameterOn p (Torus.pathOf p x i) univ)) =
      ThermalLocal.longVisitors (Torus.side p)
        (ThermalLocal.cellCenter (Torus.side p) v) x.2.2 := by
    ext i
    simp only [Torus.visitors, ThermalLocal.longVisitors, Finset.mem_filter,
      Finset.mem_univ, true_and, diameterOn_univ]
    rfl
  have hr : (∀ i ∈ Torus.visitors p x v, Torus.regular p (Torus.pathOf p x i)) ↔
      (∀ i, ThermalLocal.visits (Torus.side p)
        (ThermalLocal.cellCenter (Torus.side p) v) i x.2.2 →
        ThermalLocal.regular (Torus.side p) (localParams p H)
          (particlePath p.N (Torus.side p) x.2.2 i)) := by
    simp only [Torus.visitors, Finset.mem_filter, Finset.mem_univ, true_and,
      regular_iff p H hD]
    rfl
  unfold Torus.certificate ThermalLocal.certificate
  rw [ho, hl, hr]
  simp only [hc, hi, ht, hv]
  rfl

theorem SpecCertificateAgreementStatement_holds : Torus.SpecCertificateAgreementStatement := by
  intro s hs p hp hK hD ha H v x
  rw [Challenge.CorrespondenceSCThermal.StiffnessCopy.certificate_eq]
  have he : Challenge.CorrespondenceSCThermal.StiffnessCopy.parameters
      (Challenge.Stiffness.localParameters s H (Torus.D p) p.α p.t.val) =
      localParams p H := by
    simp only [Challenge.CorrespondenceSCThermal.StiffnessCopy.parameters,
      Challenge.Stiffness.localParameters, localParams, hp, Torus.spatialFromSpec]
  rw [he]
  apply certificate_iff p _ (by linarith)
  change 1 ≤ (p.K.val : ℝ)
  exact_mod_cast (show 1 ≤ p.K.val by omega)

end SFLean.Full.W.LTX082
