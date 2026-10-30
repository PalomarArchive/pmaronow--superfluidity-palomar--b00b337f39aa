module

public import SFLean.Full.Contrib.ARM.Dict
public import SFLean.W.F2SAN006.Kernels
public import SFLean.W.F2OP007.KilledPairing
public import SFLean.W.OPW001.NamedLaw

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace SFLean.Full.W.ARM06

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.ARM

theorem scalarTransport_project_ae (j : ℕ) (L : OAI.HardSphere.Length)
    (f : Scalar (.torus L) j) :
    (fun X => THW003.scalarTransport j L f (OAI.HardSphere.project j L X))
      =ᵐ[configLaw (.torus L) j] f := by
  have ht : THW003.scalarTransport j L f =ᵐ[THW003.quotientLaw j L]
      fun X => f (OAI.HardSphere.representative j L X) :=
    Lp.coeFn_compMeasurePreserving f (THW003.representative_preserving j L)
  filter_upwards [(THW003.project_preserving j L).quasiMeasurePreserving.ae_eq_comp ht,
    THW003.representative_project_ae j L] with X hX hrep
  exact hX.trans (congrArg f hrep)

theorem zeroKernel_project (L : OAI.HardSphere.Length) (r : ℝ) (j : ℕ)
    (u : ℝ) (hu : 0 < u) (X Y : Config j) :
    (zeroKernel L).labelled r j (fun _ => 0) u X Y =
      (SFLean.Full.Defs.Paths.killedKernel j L r ⟨u, hu⟩
        (OAI.HardSphere.project j L X) (OAI.HardSphere.project j L Y)).toReal := by
  change (SFLean.Full.Thermal.Slab.labelledKernel (.torus L) j r u
    (toStart X) (toStart Y)).toReal = _
  rw [F2SAN006.labelled_torus]
  have hd : SFLean.Full.Thermal.Slab.duration u = ⟨u, hu⟩ := by
    apply Subtype.ext
    simp [SFLean.Full.Thermal.Slab.duration, hu]
  rw [hd]
  unfold SFLean.Full.Defs.Paths.killedKernel
  apply congrArg (fun μ : Measure (SFLean.Full.Defs.Paths.ConfigurationPath j L) =>
    (μ (SFLean.Full.Defs.Paths.survives j L r)).toReal)
  apply PATH010.BridgeRepresentativeStatement_holds
  · exact (PATH024.project_representative j L _).symm
  · exact (PATH024.project_representative j L _).symm

theorem nativeHeat_pairing (L : OAI.HardSphere.Length) (r : ℝ) (j : ℕ)
    (u : ℝ) (hu : 0 < u) (f g : Scalar (.torus L) j) :
    Integrable (fun xy : Config j × Config j => star (f xy.1) *
      ((zeroKernel L).labelled r j (fun _ => 0) u xy.1 xy.2 : ℂ) * g xy.2)
      ((configLaw (.torus L) j).prod (configLaw (.torus L) j)) ∧
    (∫ xy : Config j × Config j, star (f xy.1) *
      ((zeroKernel L).labelled r j (fun _ => 0) u xy.1 xy.2 : ℂ) * g xy.2
      ∂((configLaw (.torus L) j).prod (configLaw (.torus L) j))) =
        inner ℂ f (nativeHeat L r j u g) := by
  let : SigmaFinite (configLaw (.torus L) j) := by
    unfold configLaw pointLaw realLaw
    infer_instance
  let P (xy : Config j × Config j) :=
    (OAI.HardSphere.project j L xy.1, OAI.HardSphere.project j L xy.2)
  let F (xy : OAI.HardSphere.Configuration j L × OAI.HardSphere.Configuration j L) :=
    star (THW003.scalarTransport j L f xy.1) *
      ((SFLean.Full.Defs.Paths.killedKernel j L r ⟨u, hu⟩ xy.1 xy.2).toReal : ℂ) *
        THW003.scalarTransport j L g xy.2
  have hP : MeasurePreserving P
      ((configLaw (.torus L) j).prod (configLaw (.torus L) j))
      ((THW003.quotientLaw j L).prod (THW003.quotientLaw j L)) :=
    (THW003.project_preserving j L).prod (THW003.project_preserving j L)
  obtain ⟨hi, he⟩ := F2OP007.killedKernel_pairs_formHeat j L r ⟨u, hu⟩
    (THW003.scalarTransport j L g) (THW003.scalarTransport j L f)
  rw [OPW001.OAINamedLawStatement_holds j L] at hi he
  change Integrable F ((THW003.quotientLaw j L).prod (THW003.quotientLaw j L)) at hi
  have hf := (Measure.quasiMeasurePreserving_fst
    (μ := configLaw (.torus L) j) (ν := configLaw (.torus L) j)).ae_eq_comp
      (scalarTransport_project_ae j L f)
  have hg := (Measure.quasiMeasurePreserving_snd
    (μ := configLaw (.torus L) j) (ν := configLaw (.torus L) j)).ae_eq_comp
      (scalarTransport_project_ae j L g)
  have hc : F ∘ P =ᵐ[(configLaw (.torus L) j).prod (configLaw (.torus L) j)]
      fun xy : Config j × Config j => star (f xy.1) *
        ((zeroKernel L).labelled r j (fun _ => 0) u xy.1 xy.2 : ℂ) * g xy.2 := by
    filter_upwards [hf, hg] with xy hfx hgy
    dsimp only [Function.comp_def] at hfx hgy
    dsimp only [Function.comp_def, F, P]
    rw [hfx, hgy, zeroKernel_project L r j u hu]
  refine ⟨(hP.integrable_comp_of_integrable hi).congr hc, ?_⟩
  calc
    _ = ∫ xy, F (P xy)
        ∂((configLaw (.torus L) j).prod (configLaw (.torus L) j)) :=
      integral_congr_ae hc.symm
    _ = ∫ xy, F xy ∂((THW003.quotientLaw j L).prod (THW003.quotientLaw j L)) := by
      have hm : AEStronglyMeasurable F
          (((configLaw (.torus L) j).prod (configLaw (.torus L) j)).map P) := by
        rw [hP.map_eq]
        exact hi.aestronglyMeasurable
      exact (integral_map hP.measurable.aemeasurable hm).symm.trans
        (by rw [hP.map_eq])
    _ = inner ℂ (THW003.scalarTransport j L f)
        (OAI.HardSphere.killedTransition j L r u (THW003.scalarTransport j L g)) := by
      rw [OAI.HardSphere.killedTransition_eq_formHeat j L r hu]
      exact he.symm
    _ = inner ℂ f (nativeHeat L r j u g) := by
      rw [← (THW003.scalarTransport j L).inner_map_map f (nativeHeat L r j u g)]
      simp only [nativeHeat, LinearIsometryEquiv.apply_symm_apply]

theorem NativeHeatActionStatement_holds :
    SFLean.Full.Contrib.ARM.NativeHeatActionStatement := by
  intro _ _ _ L r j u _ hu f g
  exact nativeHeat_pairing L r j u hu f g

end SFLean.Full.W.ARM06
