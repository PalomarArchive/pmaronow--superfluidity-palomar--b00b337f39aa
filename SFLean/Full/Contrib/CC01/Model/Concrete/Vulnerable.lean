module

public import SFLean.Full.Contrib.CC01.Model.Concrete.VulnerableCoordinates
public import SFLean.W.F2LTO027.RareTransport

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Concrete
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem joint_bound (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready) :
    jointBound d.parameters d.choices.H d.choices.p1 := by
  let p := d.parameters
  have hs := d.standing hd
  have hD0 : d.choices.D0 ≤ D p := le_trans hd.1.1.2.1 hd.2.2.2.2.2.2.2.1
  have hactive : ActiveCellsStatement := hLocal.1
  intro A hA
  have hJ := hd.1.2.1.1 p.Ω hs.1 p.K hs.2.2.2.1 p.N hs.2.2.1 p.alpha hs.2.2.2.2.2.1
    p.temperature hD0 hs.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.1 p.t.property hs.2.2.2.2.2.2.2.1 A
    (fun v hv => (hactive p hs.1 v).mp (hA hv))
  have hpath := SFLean.Full.W.LNX034.ordinarySlab_path p hs.1.1 hs.2.2.2.2.2.2.2.1
  calc
    _ ≤ ((ordinarySlab p).map (fun z => z.2.2))
        {x | ∀ v ∈ A, ¬certificate p.spatial d.choices.H (D p) p.alpha p.t.val v x} :=
      Measure.le_map_apply (show Measurable (fun z : SlabSample p => z.2.2) by fun_prop).aemeasurable _
    _ = _ := congrArg (fun μ => μ
      {x | ∀ v ∈ A, ¬certificate p.spatial d.choices.H (D p) p.alpha p.t.val v x}) hpath
    _ ≤ _ := hJ

theorem physical_pair_bound (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready)
    (a : ℕ) (ha : a ∈ Finset.Icc 1 d.parameters.groups)
    (b : ℕ) (hb : b ∈ Finset.Icc 1 d.parameters.groups) (A : Finset Cell) :
    markedSlab d.parameters {z | A ⊆
      vulnerable d.parameters (badThreshold d.spatial d.choices.toGroupChoice) a z ∪
      vulnerable d.parameters (badThreshold d.spatial d.choices.toGroupChoice) b z} ≤
      ENNReal.ofReal ((crossBase d.spatial d.choices.toGroupChoice)^A.card) := by
  let p := d.parameters
  have hs := d.standing hd
  have hD0 : d.choices.D0 ≤ D p := le_trans hd.1.1.2.1 hd.2.2.2.2.2.2.2.1
  have hdet := deterministicSupply_mono hd.1.2.1.2.1 hD0
  have hr := hd.1.1.1.1
  have hH : 0 < d.choices.H := hr.2.2.1
  have hp1 : d.choices.p1 ∈ Ioo (0 : ℝ) 1 := by
    have h := hr.1
    exact ⟨h.2.2.2.1, by linarith [h.2.1,h.2.2.1,h.2.2.2.2.1]⟩
  have halloc := (hd.1.1.2.2.2.2.2.2.2 d.D hd.2.2.2.2.2.2.2.1).2.1
  have hh := SFLean.Full.W.CC01.VulnerableTailStatement_holds p hs
    d.choices.H d.choices.p1 hH hp1 hdet (joint_bound hLocal d hd)
    halloc hd.1.1.1.2.1 a ha b hb A
  exact hh

def PairAt (d : Context) (B : Bundle d) : Prop :=
  (base d B.data).H4plus (crossBase d.spatial d.choices.toGroupChoice)

theorem ready_pair (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready) :
    PairAt d (readyBundle d hd) := by
  let p := d.parameters
  let hs := d.standing hd
  let e := stateEquiv p hs
  intro a ha b hb _ A
  change (markedSlab p).map e
    {x | A ⊆ (seed d hs e).vulnerable a x ∪ (seed d hs e).vulnerable b x} ≤ _
  rw [e.map_apply]
  have hsub : {z | A ⊆ (seed d hs e).vulnerable a (e z) ∪ (seed d hs e).vulnerable b (e z)} ≤ᵐ[markedSlab p]
      {z | A.image routeCellEquiv.symm ⊆
        vulnerable p (badThreshold d.spatial d.choices.toGroupChoice) a z ∪
        vulnerable p (badThreshold d.spatial d.choices.toGroupChoice) b z} := by
    filter_upwards [SFLean.Full.W.LNX034.markedSlab_selected p hs.1.1] with z hz
    intro hzA
    apply (SFLean.Full.W.F2LTO027.inverse_image_subset_iff routeCellEquiv A _).mp
    rw [Finset.image_union]
    exact hzA.trans (Finset.union_subset_union
      (vulnerable_inclusion d hs z hz a (Finset.mem_Icc.mp ha).1)
      (vulnerable_inclusion d hs z hz b (Finset.mem_Icc.mp hb).1))
  apply (measure_mono_ae hsub).trans
  simpa only [Finset.card_image_of_injective _ routeCellEquiv.symm.injective] using
    physical_pair_bound hLocal d hd a ha b hb (A.image routeCellEquiv.symm)

theorem pair_vulnerable : PairVulnerableStatement F := by
  intro hLocal d hd
  change PairAt d (bundle d)
  exact (congrArg (PairAt d) (bundle_ready d hd)).mpr (ready_pair hLocal d hd)

end SFLean.Full.Contrib.CC01.Model.Concrete
