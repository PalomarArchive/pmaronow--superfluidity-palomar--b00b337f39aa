module

public import SFLean.W.F2LTO027.AllocationLaw
public import SFLean.Full.Defs.Paths.OAIBridge
public import SFLean.W.PATH010.Representative
public import SFLean.W.SLW018.BridgeMeasurable
public import SFLean.W.FOX010.KernelFinite

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO027
open SFLean.Full.Defs.Paths SFLean.Full.Torus
set_option backward.isDefEq.respectTransparency false

theorem project_representative (N : ℕ) (L : Length) (X : Configuration N L) :
    projectConfiguration N L (representative N L X) = X := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  funext i c
  change ((AddCircle.equivIco L.val 0 (X i c)).val : AddCircle L.val) = X i c
  exact AddCircle.coe_equivIco

theorem project_lifted_representative (N : ℕ) (L : Length) (Y : Configuration N L)
    (k : Sector N) :
    projectConfiguration N L (liftedEndpoint N L (representative N L Y) k) = Y := by
  funext i c
  change (((representative N L Y i c + L.val*(k i c : ℝ) : ℝ)) : AddCircle L.val) = Y i c
  rw [PATH010.coe_lattice_shift]
  exact congrFun (congrFun (project_representative N L Y) i) c

theorem torusBridge_endpoints (N : ℕ) (L : Length) (β : Duration)
    (X Y : Configuration N L) :
    ∀ᵐ ω ∂torusBridge N L β (representative N L X) (representative N L Y),
      ω zeroTime = X ∧ ω oneTime = Y := by
  have hevent : MeasurableSet {ω : ConfigurationPath N L | ω zeroTime = X ∧ ω oneTime = Y} :=
    (measurableSet_eq_fun (ContinuousMap.measurable_eval zeroTime) measurable_const).inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval oneTime) measurable_const)
  unfold torusBridge
  apply Measure.ae_sum_iff.mpr
  intro k
  apply (ae_map_iff (SLW018.continuous_projectedPath N L).measurable.aemeasurable hevent).mpr
  have he := Measure.ae_smul_measure
    (OAIBridge.euclidean_endpoint N β (representative N L X)
      (liftedEndpoint N L (representative N L Y) k)).2
    (endpointWeight N β (representative N L X) (liftedEndpoint N L (representative N L Y) k))
  filter_upwards [he] with x hx
  constructor
  · change projectConfiguration N L (x zeroTime) = X
    rw [hx.1,project_representative]
  · change projectConfiguration N L (x oneTime) = Y
    rw [hx.2,project_lifted_representative]

def cutBridge (p : SlabParams) (π : Equiv.Perm (Row p)) (yz : Cuts p) :
    Measure (ConfigurationPath p.N (side p)) :=
  torusBridge p.N (side p) (slabDuration p) (representative p.N (side p) yz.1)
    (representative p.N (side p) (fun i => yz.2 (π i)))

theorem measurable_cutBridge (p : SlabParams) (π : Equiv.Perm (Row p)) :
    Measurable (cutBridge p π) := by
  unfold cutBridge
  have hr : Measurable (fun yz : Cuts p => (representative p.N (side p) yz.1,
      representative p.N (side p) (fun i => yz.2 (π i)))) :=
    ((SLW018.measurable_representative p.N (side p)).comp measurable_fst).prodMk
      ((SLW018.measurable_representative p.N (side p)).comp
        (Measurable.of_eval fun i => (measurable_pi_apply (π i)).comp measurable_snd))
  simpa only [Function.comp_def] using
    (SLW018.measurable_torusBridge_family p.N (side p) (slabDuration p)).comp hr

theorem cutBridge_finite (p : SlabParams) (π : Equiv.Perm (Row p)) (yz : Cuts p) :
    IsFiniteMeasure (cutBridge p π yz) :=
  FOX010.torusBridge_finite _ _ _ _ _

theorem measurable_cut_mapped (p : SlabParams) (π : Equiv.Perm (Row p)) :
    Measurable (fun yz : Cuts p =>
      ((cutBridge p π yz).restrict (survives p.N (side p) (r p))).map
        (fun ω => (yz,((⟨π,π.bijective⟩ : PermCode p.N),ω)))) := by
  have hsurv := (PATH013.DomainMeasurableStatement_holds.1 p.N (side p) (r p)).2.measurableSet
  have hκ : Measurable (fun yz : Cuts p =>
      (cutBridge p π yz).restrict (survives p.N (side p) (r p))) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [Measure.restrict_apply hs]
    exact (Measure.measurable_coe (hs.inter hsurv)).comp (measurable_cutBridge p π)
  have hfin (yz : Cuts p) :
      IsFiniteMeasure ((cutBridge p π yz).restrict (survives p.N (side p) (r p))) := by
    letI := cutBridge_finite p π yz
    infer_instance
  let F : Cuts p × ConfigurationPath p.N (side p) → SlabSample p :=
    fun q => (q.1,((⟨π,π.bijective⟩ : PermCode p.N),q.2))
  have hF : Measurable F := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hh := (Measure.measurable_map F hF).comp (measurable_pair_map _ hκ hfin)
  simpa only [Measure.map_map hF measurable_prodMk_left,Function.comp_def,F] using hh

theorem measurable_rest_weight (p : SlabParams) :
    Measurable (fun yz : Cuts p =>
      symmetrizedKernel p.N (side p) (r p) (restDuration p) yz.2 yz.1) := by
  have hh := PATH025.KernelBorelStatement_holds
    (fun N β => SLW018.measurable_euclideanBridge_family N β)
    PATH010.BridgeRepresentativeStatement_holds PATH013.DomainMeasurableStatement_holds
    p.N (side p) (r p) (restDuration p)
  simpa only [Function.comp_def,Prod.fst_swap,Prod.snd_swap] using hh.comp measurable_swap

theorem measurable_raw_family (p : SlabParams) (π : Equiv.Perm (Row p)) :
    Measurable (fun yz : Cuts p =>
      symmetrizedKernel p.N (side p) (r p) (restDuration p) yz.2 yz.1 •
        (((cutBridge p π yz).restrict (survives p.N (side p) (r p))).map
          (fun ω => (yz,((⟨π,π.bijective⟩ : PermCode p.N),ω))))) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [Measure.smul_apply,smul_eq_mul]
  exact (measurable_rest_weight p).mul ((Measure.measurable_coe hs).comp (measurable_cut_mapped p π))

theorem ordinarySlab_valid (p : SlabParams) : ∀ᵐ s ∂ordinarySlab p, validSample p s := by
  have hsurv := (PATH013.DomainMeasurableStatement_holds.1 p.N (side p) (r p)).2.measurableSet
  unfold ordinarySlab
  apply Measure.ae_smul_measure
  unfold rawSlab
  apply Measure.ae_sum_iff.mpr
  intro π
  have hbad : MeasurableSet {s | ¬validSample p s} := (validSample_measurable p).compl
  have hf := measurable_raw_family p π
  dsimp only [cutBridge] at hf
  rw [ae_iff,Measure.bind_apply hbad hf.aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply ae_of_all
  intro yz
  have hω : ∀ᵐ ω ∂(cutBridge p π yz).restrict (survives p.N (side p) (r p)),
      validSample p (yz,((⟨π,π.bijective⟩ : PermCode p.N),ω)) := by
    filter_upwards [ae_restrict_mem hsurv,ae_restrict_of_ae
      (torusBridge_endpoints p.N (side p) (slabDuration p) yz.1 (fun i => yz.2 (π i)))] with ω hω he
    exact ⟨hω,fun i => ⟨congrFun he.1 i,congrFun he.2 i⟩⟩
  have hm : Measurable (fun ω : ConfigurationPath p.N (side p) =>
      (yz,((⟨π,π.bijective⟩ : PermCode p.N),ω)) : ConfigurationPath p.N (side p) → SlabSample p) := by fun_prop
  have hmapped := (ae_map_iff hm.aemeasurable (validSample_measurable p)).mpr hω
  exact ae_iff.mp (Measure.ae_smul_measure hmapped
    (symmetrizedKernel p.N (side p) (r p) (restDuration p) yz.2 yz.1))

theorem markedSlab_selected (p : SlabParams) : ∀ᵐ z ∂markedSlab p, selected p z := by
  have hbad : MeasurableSet {z | ¬selected p z} := (selected_measurable p).compl
  rw [ae_iff,markedSlab,Measure.bind_apply hbad
    (measurable_marked_family p).aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ordinarySlab_valid p] with s hs
  have hh : ∀ᵐ z ∂(allocationLaw p s).map (fun L => (s,L)), selected p z := by
    apply (ae_map_iff (measurable_prodMk_left : Measurable (Prod.mk s)).aemeasurable
      (selected_measurable p)).mpr
    exact (allocationLaw_selected p s).mono (fun L hL => ⟨hs,hL⟩)
  exact ae_iff.mp hh

end SFLean.Full.W.F2LTO027
