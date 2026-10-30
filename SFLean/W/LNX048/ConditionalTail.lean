module

public import SFLean.W.LNX048.ListSampling
public import OAI.Analysis.HardSphere.Allocation.GroupJoint

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LNX048
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem allocationLaw_two_group_chernoff (p : Parameters) (s : SlabSample p)
    (T : Finset (ActiveCell p)) (a b : ℕ)
    (ha : a ∈ Finset.Icc 1 p.groups) (hb : b ∈ Finset.Icc 1 p.groups)
    (marks : ActiveCell p → Finset (Row p)) (f : ℝ) (hf : f ∈ Icc (0 : ℝ) 1)
    (hsize : ∀ v ∈ T, p.groups*p.perCell ≤ (eligibleRows p s v.val).card)
    (hmarks : ∀ v ∈ T, f*(eligibleRows p s v.val).card ≤
      (((eligibleRows p s v.val) ∩ marks v).card : ℝ)) :
    allocationLaw p s {L | ∀ v ∈ T,
      (((groupRows p L a v) ∩ marks v).card : ℝ) < f*p.perCell/2 ∨
      (((groupRows p L b v) ∩ marks v).card : ℝ) < f*p.perCell/2} ≤
      ENNReal.ofReal ((2*Real.exp (-f*p.perCell/8))^T.card) := by
  have htail := allocationLaw_two_groups p s
    (fun v => {L | ((((L.entries.drop ((a-1)*p.perCell)).take p.perCell).toFinset ∩ marks v).card : ℝ) <
      f*p.perCell/2})
    (fun v => {L | ((((L.entries.drop ((b-1)*p.perCell)).take p.perCell).toFinset ∩ marks v).card : ℝ) <
      f*p.perCell/2}) T (ENNReal.ofReal (Real.exp (-f*p.perCell/8)))
    (fun v hv => listLaw_group_chernoff p s v (hsize v hv) a ha (marks v) f hf (hmarks v hv))
    (fun v hv => listLaw_group_chernoff p s v (hsize v hv) b hb (marks v) f hf (hmarks v hv))
  have he : ENNReal.ofReal (Real.exp (-f*p.perCell/8))+
      ENNReal.ofReal (Real.exp (-f*p.perCell/8)) =
      ENNReal.ofReal (2*Real.exp (-f*p.perCell/8)) := by
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
    congr 1
    ring
  simpa only [groupRows, Set.mem_ofPred_eq, he,
    ENNReal.ofReal_pow (by positivity : 0 ≤ 2*Real.exp (-f*p.perCell/8))] using htail

theorem mem_vulnerable_iff (p : Parameters) (mst a : ℕ) (z : Marked p) (v : ActiveCell p) :
    v.val ∈ vulnerable p mst a z ↔ accessibleCount p z a v < mst+2 := by
  constructor
  · intro hv
    obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hv
    have hsame : w = v := Subtype.ext heq
    subst w
    exact (Finset.mem_filter.mp hw).2
  · intro hv
    exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩

theorem vulnerable_implies_mark_shortage (p : Parameters) (q : ℝ)
    (hlarge : 16 ≤ q*p.perCell) (a : ℕ) (z : Marked p) (v : ActiveCell p)
    (marks : Finset (Row p))
    (haccessible : ∀ i ∈ groupRows p z.2 a v, i ∈ marks →
      accessible p (expose p z) i (z.1.2.1.val i))
    (hv : v.val ∈ vulnerable p ⌊q*p.perCell/4⌋₊ a z) :
    (((groupRows p z.2 a v) ∩ marks).card : ℝ) < q*p.perCell/2 := by
  have hsub : (groupRows p z.2 a v) ∩ marks ⊆
      (groupRows p z.2 a v).filter
        (fun i => accessible p (expose p z) i (z.1.2.1.val i)) := by
    intro i hi
    obtain ⟨hig, him⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_filter.mpr ⟨hig, haccessible i hig him⟩
  have hcount : (((groupRows p z.2 a v) ∩ marks).card : ℝ) ≤ accessibleCount p z a v :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hbad : (accessibleCount p z a v : ℝ) < (⌊q*p.perCell/4⌋₊ : ℝ)+2 := by
    exact_mod_cast (mem_vulnerable_iff p _ a z v).mp hv
  have hthreshold := (threshold_bounds q p.perCell hlarge).2.1
  linarith

theorem certificate_expansion {W Z V : Type*} [MeasurableSpace W] [MeasurableSpace Z]
    [Fintype V] [DecidableEq V] (μ : Measure W) [SFinite μ]
    (κ : Kernel W Z) [IsSFiniteKernel κ]
    (cert : V → W → Prop) (bad : V → W × Z → Prop)
    (hcert : ∀ v, MeasurableSet {w | cert v w})
    (hbad : ∀ v, MeasurableSet {z | bad v z})
    (base e : ℝ) (hbase : 0 ≤ base) (he : 0 ≤ e)
    (hjoint : ∀ A : Finset V, μ {w | ∀ v ∈ A, ¬cert v w} ≤ ENNReal.ofReal (base^A.card))
    (hcond : ∀ w, ∀ T : Finset V, (∀ v ∈ T, cert v w) →
      κ w {z | ∀ v ∈ T, bad v (w,z)} ≤ ENNReal.ofReal ((2*e)^T.card))
    (A : Finset V) :
    μ.compProd κ {z | ∀ v ∈ A, ¬cert v z.1 ∨ bad v z} ≤
      ENNReal.ofReal ((base+2*e)^A.card) := by
  have h := OAI.HardSphere.Groups.certified_allocated_joint μ κ cert bad hcert hbad
    (ENNReal.ofReal base) (ENNReal.ofReal (2*e))
    (fun S => by simpa only [ENNReal.ofReal_pow hbase] using hjoint S)
    (fun w T hT => by
      simpa only [ENNReal.ofReal_pow (by positivity : 0 ≤ 2*e)] using hcond w T hT) A
  simpa only [← ENNReal.ofReal_add hbase (by positivity : 0 ≤ 2*e),
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ base+2*e)] using h

end SFLean.Full.W.LNX048
