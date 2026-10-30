module

public import SFLean.W.CC01.Dens.FreeRows
public import SFLean.W.CC01.Dens.Rectangles
public import SFLean.W.CC01.Dens.FiberWeights
public import SFLean.Full.Contrib.CC01.Dens.FrozenStrata
public import SFLean.W.LTX012.ExposureBorel

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.CC01.Dens
open SFLean.Full.Defs.Paths SFLean.Full.Torus

def cutFrame (p : SlabParams) (L : Allocation p) (yz : Cuts p) : Exposed p :=
  (yz, (fun _ => false, (L, fun _ => Sum.inl ())))

def frozenRow (p : SlabParams) (L : Allocation p) (σ : Equiv.Perm (Row p))
    (yz : Cuts p) (i : Row p) : Measure (RowPath p) :=
  if i ∈ retained p L then Measure.dirac (ContinuousMap.const Time 0)
  else singleBridge p (cutFrame p L yz) i (σ i)

def frame (p : SlabParams) (L : Allocation p) (σ : Equiv.Perm (Row p))
    (yz : Cuts p) (ω : Row p → RowPath p) : Exposed p :=
  (yz, (fun i => if i ∈ retained p L then true else decide (eligible p (rowSample p yz σ ω) i),
    (L, fun i => if i ∈ retained p L then Sum.inl () else Sum.inr (σ i, ω i))))

def frameComponent (p : SlabParams) (L : Allocation p) (σ : Equiv.Perm (Row p))
    (yz : Cuts p) : Measure (Exposed p) :=
  symmetrizedKernel p.N (side p) (r p) (restDuration p) yz.2 yz.1 •
    (Measure.pi (frozenRow p L σ yz)).map (frame p L σ yz)

def referenceBase (p : SlabParams) (L : Allocation p) (σ : Equiv.Perm (Row p)) :
    Measure (Exposed p) :=
  ((finiteClass (agreesOutside p L) σ).card : ℝ≥0∞)⁻¹ •
    (((p.N.factorial : ℝ≥0∞) * partition p.N (side p) (r p) p.β)⁻¹ •
      ((torusLebesgue p.N (side p)).prod (torusLebesgue p.N (side p))).bind
        (frameComponent p L σ))

def referenceMeasure (p : SlabParams) (L : Allocation p) (σ : Equiv.Perm (Row p)) :
    Measure (Exposed p) :=
  (referenceBase p L σ).withDensity (exposedWeight p L)

theorem measurable_cutFrame (p : SlabParams) (L : Allocation p) : Measurable (cutFrame p L) :=
  measurable_id.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_const))

theorem frozenRow_finite (p : SlabParams) (L : Allocation p) (σ : Equiv.Perm (Row p))
    (yz : Cuts p) (i : Row p) : IsFiniteMeasure (frozenRow p L σ yz i) := by
  unfold frozenRow
  split_ifs
  · infer_instance
  · exact SFLean.Full.W.LTX020.singleBridge_finite p (cutFrame p L yz) i (σ i)

theorem measurable_frozenRow (p : SlabParams) (L : Allocation p) (σ : Equiv.Perm (Row p))
    (i : Row p) : Measurable (fun yz => frozenRow p L σ yz i) := by
  unfold frozenRow
  split_ifs
  · exact measurable_const
  · exact (SFLean.Full.W.LTX021.measurable_singleBridge p i (σ i)).comp (measurable_cutFrame p L)

theorem measurable_frame (p : SlabParams) (L : Allocation p) (σ : Equiv.Perm (Row p)) :
    Measurable (fun q : Cuts p × (Row p → RowPath p) => frame p L σ q.1 q.2) := by
  have hsample : Measurable (fun q : Cuts p × (Row p → RowPath p) => rowSample p q.1 σ q.2) :=
    measurable_fst.prodMk (measurable_const.prodMk
      ((SFLean.Full.W.LTX020.continuous_joinRows p).measurable.comp measurable_snd))
  have hb : Measurable (fun q : Cuts p × (Row p → RowPath p) =>
      fun i => if i ∈ retained p L then true else decide (eligible p (rowSample p q.1 σ q.2) i)) := by
    apply Measurable.of_eval
    intro i
    split_ifs
    · exact measurable_const
    · exact (SFLean.Full.W.LTX012.measurable_eligibilityBit p i).comp hsample
  have hf : Measurable (fun q : Cuts p × (Row p → RowPath p) =>
      fun i => if i ∈ retained p L then Sum.inl () else Sum.inr (σ i, q.2 i)) := by
    apply Measurable.of_eval
    intro i
    split_ifs
    · exact measurable_const
    · exact measurable_inr.comp (measurable_const.prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  exact measurable_fst.prodMk (hb.prodMk (measurable_const.prodMk hf))

theorem measurable_frameComponent (p : SlabParams) (L : Allocation p) (σ : Equiv.Perm (Row p)) :
    Measurable (frameComponent p L σ) := by
  have hpi : Measurable (fun yz => Measure.pi (frozenRow p L σ yz)) :=
    SFLean.Full.W.LTX021.measurable_pi_finite (frozenRow p L σ)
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
  have hw := (SFLean.Full.W.PATH024.measurable_symmetrizedKernel
    SFLean.Full.W.PATH013.measurable_euclideanBridge
    SFLean.Full.W.PATH013.DomainMeasurableStatement_holds
    p.N (side p) (r p) (restDuration p)).comp measurable_swap
  exact SFLean.Full.W.LTX021.measurable_smul_measure hw hmap

end SFLean.Full.W.CC01.Dens
