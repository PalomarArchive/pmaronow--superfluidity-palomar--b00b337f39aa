module

public import SFLean.W.CC01.Factor.FreeRows
public import SFLean.W.CC01.Factor.FiberWeights
public import SFLean.Full.Contrib.CC01.Factor.FrozenStrata

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.CC01.Factor
open SFLean.Full.NCRI SFLean.Full.NCRI.Local
open SFLean.Full.W.CC01.Dens (finiteClass measurable_graph_family)

attribute [local irreducible] bridgeMeasure

def cutFrame (p : Parameters) (L : Allocation p) (yz : Cuts p) : Exposed p :=
  (yz, (fun _ => false, (L, fun _ => Sum.inl ())))

def frozenRow (p : Parameters) (L : Allocation p) (σ : Equiv.Perm (Row p))
    (yz : Cuts p) (i : Row p) : Measure (Path) :=
  if i ∈ retained p L then Measure.dirac (ContinuousMap.const Time 0)
  else bridgeMeasure (delta p) (yz.1 i) (yz.2 (σ i))

def frame (p : Parameters) (L : Allocation p) (σ : Equiv.Perm (Row p))
    (yz : Cuts p) (ω : Row p → Path) : Exposed p :=
  (yz, (fun i => if i ∈ retained p L then true else decide (eligible p (rowSample p yz σ ω) i),
    (L, fun i => if i ∈ retained p L then Sum.inl () else Sum.inr (σ i, ω i))))

def frameComponent (p : Parameters) (L : Allocation p) (σ : Equiv.Perm (Row p))
    (yz : Cuts p) : Measure (Exposed p) :=
  symmetricKernel p (rest p) yz.2 yz.1 •
    (Measure.pi (frozenRow p L σ yz)).map (frame p L σ yz)

def referenceBase (p : Parameters) (L : Allocation p) (σ : Equiv.Perm (Row p)) :
    Measure (Exposed p) :=
  ((finiteClass (agreesOutside p L) σ).card : ℝ≥0∞)⁻¹ •
    (((p.N.factorial : ℝ≥0∞) * mass p.Ω p.N (side p) (r p) p.temperature)⁻¹ •
      ((SFLean.Full.Defs.Paths.configurationLebesgue p.N).prod (SFLean.Full.Defs.Paths.configurationLebesgue p.N)).bind
        (frameComponent p L σ))

def referenceMeasure (p : Parameters) (L : Allocation p) (σ : Equiv.Perm (Row p)) :
    Measure (Exposed p) :=
  (referenceBase p L σ).withDensity (exposedWeight p L)

theorem measurable_cutFrame (p : Parameters) (L : Allocation p) : Measurable (cutFrame p L) :=
  measurable_id.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_const))

theorem frozenRow_finite (p : Parameters) (L : Allocation p) (σ : Equiv.Perm (Row p))
    (yz : Cuts p) (i : Row p) : IsFiniteMeasure (frozenRow p L σ yz i) := by
  unfold frozenRow
  split_ifs
  · infer_instance
  · exact SFLean.Full.W.LNX038.bridge_finite (delta p) (yz.1 i) (yz.2 (σ i))

theorem measurable_frozenRow (p : Parameters) (L : Allocation p) (σ : Equiv.Perm (Row p))
    (i : Row p) : Measurable (fun yz => frozenRow p L σ yz i) := by
  unfold frozenRow
  split_ifs
  · exact measurable_const
  · have hend : Measurable (fun yz : Cuts p => (yz.1 i, yz.2 (σ i))) := by fun_prop
    exact (SFLean.Full.W.LNX039.measurable_bridgeMeasure (delta p)).comp hend

theorem measurable_frame (p : Parameters) (L : Allocation p) (σ : Equiv.Perm (Row p)) :
    Measurable (fun q : Cuts p × (Row p → Path) => frame p L σ q.1 q.2) := by
  have hsample : Measurable (fun q : Cuts p × (Row p → Path) => rowSample p q.1 σ q.2) :=
    measurable_fst.prodMk (measurable_const.prodMk
      ((SFLean.Full.W.LNX038.continuous_joinRows p).measurable.comp measurable_snd))
  have hb : Measurable (fun q : Cuts p × (Row p → Path) =>
      fun i => if i ∈ retained p L then true else decide (eligible p (rowSample p q.1 σ q.2) i)) := by
    apply Measurable.of_eval
    intro i
    split_ifs
    · exact measurable_const
    · exact (SFLean.Full.W.LNX035.measurable_eligible_bit p i).comp hsample
  have hf : Measurable (fun q : Cuts p × (Row p → Path) =>
      fun i => if i ∈ retained p L then Sum.inl () else Sum.inr (σ i, q.2 i)) := by
    apply Measurable.of_eval
    intro i
    split_ifs
    · exact measurable_const
    · exact measurable_inr.comp (measurable_const.prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  exact measurable_fst.prodMk (hb.prodMk (measurable_const.prodMk hf))

theorem measurable_frameComponent (p : Parameters) (hΩ : IsOpen p.Ω) (L : Allocation p) (σ : Equiv.Perm (Row p)) :
    Measurable (frameComponent p L σ) := by
  have hpi : Measurable (fun yz => Measure.pi (frozenRow p L σ yz)) :=
    SFLean.Full.W.LNX039.measurable_finite_pi (frozenRow p L σ)
      (measurable_frozenRow p L σ) (frozenRow_finite p L σ)
  have hfin (yz : Cuts p) : IsFiniteMeasure (Measure.pi (frozenRow p L σ yz)) := by
    letI := frozenRow_finite p L σ yz
    infer_instance
  have hgraph := measurable_graph_family _ hpi hfin
  have hm := (Measure.measurable_map _ (measurable_frame p L σ)).comp hgraph
  have hmap : Measurable (fun yz => (Measure.pi (frozenRow p L σ yz)).map (frame p L σ yz)) := by
    convert hm using 1
    funext yz
    exact (Measure.map_map (measurable_frame p L σ) measurable_prodMk_left).symm
  have hw := (SFLean.Full.W.LNX034.symmetricKernel_measurable p hΩ (rest p)).comp measurable_swap
  exact SFLean.Full.W.PATH018.measurable_weighted_measure hw hmap

end SFLean.Full.W.CC01.Factor
