module

public import SFLean.Full.Contrib.ARM.Insertion
public import SFLean.W.DEDUP05.TorusDomain
public import SFLean.W.DEDUP05.TorusMultiplier

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP05
open SFLean.Full.Thermal.Energy

theorem scalarTransport_project_ae (n : ℕ) (L : OAI.HardSphere.Length)
    (f : Scalar (.torus L) n) :
    (fun X => THW003.scalarTransport n L f (OAI.HardSphere.project n L X))
      =ᵐ[configLaw (.torus L) n] f := by
  have he : Lp.compMeasurePreserving (OAI.HardSphere.project n L)
      (THW003.project_preserving n L) (THW003.scalarTransport n L f) = f :=
    THW003.scalar_roundtrip_cell n L f
  have h := Lp.coeFn_compMeasurePreserving (THW003.scalarTransport n L f)
    (THW003.project_preserving n L)
  filter_upwards [h] with X hX
  exact hX.symm.trans (congrArg (fun g : Scalar (.torus L) n => g X) he)

theorem tail_quasi_preserving (n : ℕ) (L : OAI.HardSphere.Length) :
    Measure.QuasiMeasurePreserving (Fin.tail : Config (n+1) → Config n)
      (configLaw (.torus L) (n+1)) (configLaw (.torus L) n) := by
  let := pointLaw_finite L
  let : IsFiniteMeasure (configLaw (.torus L) n) := by unfold configLaw; infer_instance
  have hs : MeasurePreserving (Prod.snd : Point × Config n → Config n)
      ((pointLaw (.torus L)).prod (configLaw (.torus L) n))
      ((pointLaw (.torus L) univ) • configLaw (.torus L) n) :=
    ⟨measurable_snd, Measure.map_snd_prod⟩
  have hp : MeasurePreserving (Fin.tail : Config (n+1) → Config n)
      (configLaw (.torus L) (n+1))
      ((pointLaw (.torus L) univ) • configLaw (.torus L) n) := by
    simpa only [configLaw, Function.comp_def, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.zero_succAbove, Fin.insertNthEquiv_zero, Fin.consEquiv_symm_apply] using
      hs.comp (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => pointLaw (.torus L)) 0)
  refine ⟨hp.measurable, ?_⟩
  rw [hp.map_eq]
  exact Measure.smul_absolutelyContinuous

theorem torus_InsertionDomainStatement_holds : SFLean.Full.Contrib.ARM.InsertionDomainStatement := by
  intro L _ r w n u hr hw hu _
  have huq : THW003.jetTransport n L u ∈ OAI.HardSphere.dirichletDomain n L r := by
    rw [← THW003.jetTransport_formDomain n L r]
    exact ⟨u, hu, rfl⟩
  obtain ⟨K,hK⟩ := quotientMultiplier_lipschitz_lift L r w hw n
  obtain ⟨v,hv,hrel⟩ := insertion_of_lipschitz_lift
    (quotientMultiplier_continuous L r w hw n) hK
    (quotientMultiplier_clearance L r w hr n) huq
  rw [← THW003.jetTransport_formDomain (n+1) L r] at hv
  obtain ⟨vcell,hvcell,htransport⟩ := hv
  refine ⟨vcell,hvcell,?_⟩
  have hrel' := (THW003.project_preserving (n+1) L).quasiMeasurePreserving.ae hrel
  have hold := (tail_quasi_preserving n L).ae_eq_comp (scalarTransport_project_ae n L u.1)
  filter_upwards [hrel', scalarTransport_project_ae (n+1) L vcell.1, hold]
    with Y hY hvY huY
  have he : v.1 = THW003.scalarTransport (n+1) L vcell.1 :=
    (congrArg Prod.fst htransport).symm
  rw [he, hvY, quotientMultiplier_project L r w hw n Y] at hY
  change vcell.1 Y = THW003.scalarTransport n L u.1
    (OAI.HardSphere.project n L (Fin.tail Y)) *
      (normalizedOrbital (.torus L) r w (Fin.tail Y) (Y 0) : ℂ) at hY
  exact hY.trans (congrArg (fun c => c *
    (normalizedOrbital (.torus L) r w (Fin.tail Y) (Y 0) : ℂ)) huY)

end SFLean.Full.W.DEDUP05
