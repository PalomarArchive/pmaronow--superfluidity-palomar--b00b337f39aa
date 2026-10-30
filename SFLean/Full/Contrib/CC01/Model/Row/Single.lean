module

public import SFLean.Full.Contrib.CC01.Model.Row.SingleConditional

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem single_tail (p : Parameters) (hp : standing p) (H b : ℝ)
    (hH : 0 < H) (hb : 0 ≤ b)
    (hdet : deterministicSupply p.spatial H p.t.val (D p))
    (hjoint : jointBound p H b)
    (halloc : (p.groups : ℝ)*p.perCell ≤ p.spatial.ell*D p/2)
    (hsize : 16 ≤ (9*p.spatial.ell/(20*H))*p.perCell)
    (a : ℕ) (ha : a ∈ Finset.Icc 1 p.groups) (A : Finset Cell) :
    markedSlab p {z | A ⊆ vulnerable p ⌊(9*p.spatial.ell/(20*H))*p.perCell/4⌋₊ a z} ≤
      ENNReal.ofReal ((b+Real.exp (-(9*p.spatial.ell/(20*H))*p.perCell/8))^A.card) := by
  let q : ℝ := 9*p.spatial.ell/(20*H)
  let e : ℝ := Real.exp (-q*p.perCell/8)
  have he : 0 ≤ e := (Real.exp_pos _).le
  by_cases hA : A ⊆ active p
  · let T : Finset (ActiveCell p) := Finset.univ.filter (fun v => v.val ∈ A)
    have himage : T.image Subtype.val = A := by
      ext v
      simp only [Finset.mem_image, T, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hv
        exact ⟨⟨v, hA hv⟩, hv, rfl⟩
    have hcard : T.card = A.card := by
      rw [← himage, Finset.card_image_of_injective _ Subtype.val_injective]
    let cert (v : ActiveCell p) (s : SlabSample p) :=
      certificate p.spatial H (D p) p.alpha p.t.val v.val s.2.2
    let bad (_ : Unit) (v : ActiveCell p) (z : Marked p) :=
      (((groupRows p z.2 a v) ∩ usefulLabels p.spatial (D p) p.alpha p.t.val v.val z.1.2.2).card : ℝ)
        < q*p.perCell/2
    have hJ (S : Finset (ActiveCell p)) :
        ordinarySlab p {s | ∀ v ∈ S, ¬cert v s} ≤ (ENNReal.ofReal b)^S.card := by
      have hs : S.image Subtype.val ⊆ active p := by
        intro v hv
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
        exact w.property
      simpa only [cert, Finset.forall_mem_image,
        Finset.card_image_of_injective _ Subtype.val_injective,
        ENNReal.ofReal_pow hb] using hjoint (S.image Subtype.val) hs
    have hC (s : SlabSample p) (hs : SFLean.Full.W.LNX034.ordinaryGood p s)
        (S : Finset (ActiveCell p)) (hc : ∀ v ∈ S, cert v s)
        (g : ActiveCell p → Unit) (_hg : ∀ v ∈ S, g v ∈ ({()} : Finset Unit)) :
        allocationLaw p s {L | ∀ v ∈ S, bad (g v) v (s,L)} ≤
          (ENNReal.ofReal e)^S.card := by
      rw [← ENNReal.ofReal_pow he]
      exact conditional_single_bound p hp H hH hdet halloc s hs S hc a ha
    have hmeas : MeasurableSet {z : Marked p | A ⊆ vulnerable p ⌊q*p.perCell/4⌋₊ a z} := by
      simpa only [Finset.union_self] using
        SFLean.Full.W.CC01.Vuln.vulnerable_event_measurable p ⌊q*p.perCell/4⌋₊ a a A
    have hbound := SFLean.Full.W.LTX063.bind_correlated_bound_ae
      (ordinarySlab p) (allocationLaw p)
      (SFLean.Full.W.LNX034.markedKernel_measurable p).aemeasurable
      cert (SFLean.Full.W.LNX034.ordinaryGood p) (selected p) bad {()} (Finset.singleton_nonempty ())
      (ENNReal.ofReal b) (ENNReal.ofReal e) hJ hC
      (SFLean.Full.W.LNX034.markedSlab_selected p hp.1.1) T
      {z | A ⊆ vulnerable p ⌊q*p.perCell/4⌋₊ a z} hmeas (by
        intro z hz hsel
        refine ⟨⟨hsel.1, hsel.2.1⟩, ?_⟩
        intro v hv
        by_cases hc : cert v z.1
        · right
          refine ⟨(), Finset.mem_singleton_self (), ?_⟩
          exact SFLean.Full.W.LNX048.vulnerable_implies_mark_shortage p q hsize a z v _
            (fun i hi hu => SFLean.Full.W.CC01.Vuln.useful_accessible p hp z hsel v.val i
              (SFLean.Full.W.CC01.Vuln.group_subset_retained p z.2 a v hi) hu)
            (hz (Finset.mem_filter.mp hv).2)
        · exact Or.inl hc)
    have hbase : (ENNReal.ofReal b + (({()} : Finset Unit).card : ℝ≥0∞)*
        ENNReal.ofReal e)^T.card = ENNReal.ofReal ((b+e)^A.card) := by
      rw [hcard]
      simp only [Finset.card_singleton, Nat.cast_one, one_mul]
      rw [← ENNReal.ofReal_add hb he, ← ENNReal.ofReal_pow (add_nonneg hb he)]
    exact hbound.trans_eq hbase
  · have h := SFLean.Full.W.LNX048.vulnerable_bound_outside_active p ⌊q*p.perCell/4⌋₊ a a A hA
      (b+e)
    simpa only [Finset.union_self] using h

theorem physical_single_bound (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready)
    (a : ℕ) (ha : a ∈ Finset.Icc 1 d.parameters.groups) (A : Finset Cell) :
    markedSlab d.parameters {z | A ⊆
      vulnerable d.parameters (badThreshold d.spatial d.choices.toGroupChoice) a z} ≤
      ENNReal.ofReal ((groupBase d.spatial d.choices.toGroupChoice)^A.card) := by
  let p := d.parameters
  have hs := d.standing hd
  have hD0 : d.choices.D0 ≤ D p := le_trans hd.1.1.2.1 hd.2.2.2.2.2.2.2.1
  have hdet := deterministicSupply_mono hd.1.2.1.2.1 hD0
  have hr := hd.1.1.1.1
  have hH : 0 < d.choices.H := hr.2.2.1
  have hp1 : 0 ≤ d.choices.p1 := hr.1.2.2.2.1.le
  have halloc := (hd.1.1.2.2.2.2.2.2.2 d.D hd.2.2.2.2.2.2.2.1).2.1
  exact single_tail p hs d.choices.H d.choices.p1 hH hp1 hdet
    (Concrete.joint_bound hLocal d hd) halloc hd.1.1.1.2.1 a ha A

def SingleAt (d : Context) (B : Concrete.Bundle d) : Prop :=
  (base d B.data).H4 (groupBase d.spatial d.choices.toGroupChoice)

theorem ready_single (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready) :
    SingleAt d (Concrete.readyBundle d hd) := by
  let p := d.parameters
  let hs := d.standing hd
  let e := Concrete.stateEquiv p hs
  intro a ha A
  change (markedSlab p).map e
    {x | A ⊆ (Concrete.seed d hs e).vulnerable a x} ≤ _
  rw [e.map_apply]
  have hsub : {z | A ⊆ (Concrete.seed d hs e).vulnerable a (e z)} ≤ᵐ[markedSlab p]
      {z | A.image Concrete.routeCellEquiv.symm ⊆
        vulnerable p (badThreshold d.spatial d.choices.toGroupChoice) a z} := by
    filter_upwards [SFLean.Full.W.LNX034.markedSlab_selected p hs.1.1] with z hz
    intro hzA
    apply (SFLean.Full.W.F2LTO027.inverse_image_subset_iff Concrete.routeCellEquiv A _).mp
    exact hzA.trans (Concrete.vulnerable_inclusion d hs z hz a (Finset.mem_Icc.mp ha).1)
  apply (measure_mono_ae hsub).trans
  simpa only [Finset.card_image_of_injective _ Concrete.routeCellEquiv.symm.injective] using
    physical_single_bound hLocal d hd a ha (A.image Concrete.routeCellEquiv.symm)

theorem single_vulnerable : SingleVulnerableStatement Concrete.F := by
  intro hLocal d hd
  change SingleAt d (Concrete.bundle d)
  exact (congrArg (SingleAt d) (Concrete.bundle_ready d hd)).mpr (ready_single hLocal d hd)

end SFLean.Full.Contrib.CC01.Model.Row
