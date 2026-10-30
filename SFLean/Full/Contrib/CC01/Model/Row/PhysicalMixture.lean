module

public import SFLean.Full.Contrib.CC01.Model.Row.JointReduction
public import SFLean.W.LNX049.RowNormalizer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

abbrev OneRowKey (d : Context) := SourceKey d.parameters × Local.Row d.parameters

def keyPermutation (d : Context) (k : OneRowKey d) : Equiv.Perm (Local.Row d.parameters) :=
  Equiv.ofBijective k.1.2.1.val k.1.2.1.property

def keyEndpoints (d : Context) (k : OneRowKey d) : R3 × R3 :=
  (k.1.1.1.1 k.2, k.1.1.1.2 (k.1.2.1.val k.2))

theorem measurable_keyEndpoints (d : Context) : Measurable (keyEndpoints d) :=
  measurable_from_prod_countable_left fun i =>
    SFLean.Full.W.LNX045.measurable_sourceEndpoints d.parameters i

def oneRowKernel (d : Context) : Kernel (OneRowKey d) Path where
  toFun k := sourceRowKernel d.parameters k.2 k.1
  measurable' := measurable_from_prod_countable_left fun i => (sourceRowKernel d.parameters i).measurable

theorem oneRowKernel_markov (d : Context) : IsMarkovKernel (oneRowKernel d) := by
  constructor
  intro k
  letI := SFLean.Full.W.LNX045.sourceRowKernel_markov d.parameters k.2
  change IsProbabilityMeasure (sourceRowKernel d.parameters k.2 k.1)
  infer_instance

/-- The deterministic hypotheses of the already proved physical row normalizer. -/
def GoodOneRowKey (d : Context) (k : OneRowKey d) : Prop :=
  let p := d.parameters
  let E := k.1.1
  let π := keyPermutation d k
  validTables p E ∧ separated p E ∧ matchesFrozen p E π ∧
    Set.BijOn π (rows p E) (slots p E) ∧ k.2 ∈ rows p E ∧
    ENNReal.ofReal (lowerRowMass d.choices.t.val) ≤ rowKernel p E k.2 (π k.2) univ ∧
    ∀ j ∈ rows p E, j ≠ k.2 → k.1.2.2 j ∈ permitted p E j (π j)

theorem good_key_bounds (d : Context) (hd : d.ready) (k : OneRowKey d)
    (hk : GoodOneRowKey d k) :
    dist (keyEndpoints d k).1 (keyEndpoints d k).2 ≤ 40 ∧
      ENNReal.ofReal (lowerRowMass d.choices.t.val/2) • oneRowKernel d k ≤
        bridgeMeasure d.duration (keyEndpoints d k).1 (keyEndpoints d k).2 := by
  let p := d.parameters
  let E := k.1.1
  let π := keyPermutation d k
  obtain ⟨hT,hS,hF,hB,hi,hM,hω⟩ := hk
  have hs := d.standing hd
  have hD0 : d.choices.D0 ≤ D p := le_trans hd.1.1.2.1 hd.2.2.2.2.2.2.2.1
  have hIns := (hd.1.2.1.2.2 p hs rfl rfl hD0).2
  have hCt : 0 < d.choices.Ct := hd.1.1.1.1.2.2.2.2.2.2.1
  have hErr := (hd.1.1.2.2.2.2.2.2.2 d.D hd.2.2.2.2.2.2.2.1).2.2.1
  have hnorm := SFLean.Full.W.LNX049.RowNormalizerStatement_holds p hs d.choices.Ct
    hCt.le hIns hErr E hT hS π hF hB k.2 hi hM k.1.2.2 hω
  change sourceRowRaw p k.2 k.1 ≤ bridgeMeasure d.duration
      (keyEndpoints d k).1 (keyEndpoints d k).2 ∧
    sourceRowRaw p k.2 k.1 univ ≠ ⊤ ∧
    lowerRowMass d.choices.t.val/2 ≤ (sourceRowRaw p k.2 k.1 univ).toReal at hnorm
  have hmass : ENNReal.ofReal (lowerRowMass d.choices.t.val/2) ≤ sourceRowRaw p k.2 k.1 univ :=
    (ENNReal.ofReal_le_iff_le_toReal hnorm.2.1).mpr hnorm.2.2
  have hpos : 0 < sourceRowRaw p k.2 k.1 univ :=
    (ENNReal.ofReal_pos.mpr (half_pos (lowerRowMass_pos d.choices.t.property))).trans_le hmass
  have heq : oneRowKernel d k = normalize (sourceRowRaw p k.2 k.1) := by
    change sourceRowKernel p k.2 k.1 = _
    rw [SFLean.Full.W.LNX045.sourceRowKernel_eq_law, sourceRowLaw,
      if_pos ⟨hpos.ne', hnorm.2.1⟩]
  refine ⟨?_, ?_⟩
  · have hkmass : 0 < rowKernel p E k.2 (π k.2) univ :=
      (ENNReal.ofReal_pos.mpr (lowerRowMass_pos d.choices.t.property)).trans_le hM
    rw [rowKernel, Measure.restrict_apply_univ] at hkmass
    obtain ⟨w,hm,hp,_⟩ := nonempty_of_measure_ne_zero hkmass.ne'
    have hh := (half_range p _ _ w hm hp).1
    rw [hm.1,hp.1] at hh
    simpa only [keyEndpoints, keyPermutation, π, E, p, Equiv.ofBijective_apply,
      dist_eq_norm, norm_sub_rev] using hh
  · rw [heq]
    exact fixed_mass_normalize_le _ _ _ hmass hnorm.1

/-- Only the finite physical rate mixture remains; each conditional law is the named one-row law. -/
def WeightedOneRowMixtureStatement : Prop :=
  Local.PackageStatement → ∀ d, d.ready → ∀ side : Bool,
    ∃ η : Measure (OneRowKey d), IsFiniteMeasure η ∧
      (∀ᵐ k ∂η, GoodOneRowKey d k) ∧
      Concrete.rowIntensity (Concrete.F d).moves side =
        (η.compProd (oneRowKernel d)).map (fun p => (keyEndpoints d p.1,p.2))

theorem joint_intensity_of_weighted_mixtures (h : WeightedOneRowMixtureStatement) :
    JointIntensityStatement := by
  intro hLocal d hd side
  obtain ⟨η,hη,hgood,heq⟩ := h hLocal d hd side
  letI := hη
  letI := oneRowKernel_markov d
  let J := (η.compProd (oneRowKernel d)).map (fun p => (keyEndpoints d p.1,p.2))
  letI : IsFiniteMeasure J := inferInstance
  have hdom : ∀ᵐ k ∂η, ENNReal.ofReal (lowerRowMass d.choices.t.val/2) • oneRowKernel d k ≤
      boundedRowKernel d.duration (keyEndpoints d k) := by
    filter_upwards [hgood] with k hk
    have hb := good_key_bounds d hd k hk
    rw [boundedRowKernel_of_near _ _ hb.1]
    exact hb.2
  refine ⟨heq.symm ▸ (inferInstance : IsFiniteMeasure J), ?_⟩
  rw [heq, mixture_fst η (oneRowKernel d) (keyEndpoints d) (measurable_keyEndpoints d)]
  exact scaled_mixture_le η (oneRowKernel d) (keyEndpoints d) (measurable_keyEndpoints d)
    d.duration _ hdom

theorem row_bounds_of_weighted_mixtures (h : WeightedOneRowMixtureStatement) :
    Concrete.RowBoundsStatement := row_bounds_of_joint (joint_intensity_of_weighted_mixtures h)

end SFLean.Full.Contrib.CC01.Model.Row
