module

public import SFLean.W.LTX063.CertificateExpansion
public import SFLean.Full.Fix2.LTOR.SamplingNodes
public import SFLean.W.F2LTO005.Access
public import SFLean.W.F2LTO004.HalfProbabilities
public import SFLean.W.LTX009.HalfEvents
public import SFLean.Full.Release.Winding.Package

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.Contrib.CC01.Stiffness
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR
open SFLean.Full.W.LTX063

theorem vulnerable_event_measurable (p : SlabParams) (hp : standing p) (mst : ℕ)
    (groups : Finset ℕ) (A : Finset (Cell p)) :
    MeasurableSet {z | ∀ v ∈ A, ∃ a ∈ groups, v ∈ vulnerableV2 p mst a z} := by
  have hm := (SFLean.Full.W.F2LTO005.AccessBorelStatementV2_holds
    SFLean.Full.W.F2LTO004.HalfProbabilitiesBorelStatementV2_holds
    SFLean.Full.W.LTX009.HalfEventsBorelStatement_holds
    SFLean.Full.W.PATH008.EuclideanKernelMeasurableStatement_holds p hp).2
  have he : {z | ∀ v ∈ A, ∃ a ∈ groups, v ∈ vulnerableV2 p mst a z} =
      ⋂ v ∈ A, ⋃ a ∈ groups, {z | v ∈ vulnerableV2 p mst a z} := by
    ext z
    simp
  rw [he]
  apply MeasurableSet.iInter
  intro v
  apply MeasurableSet.iInter
  intro _
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.iUnion
  intro _
  simpa only [Finset.singleton_subset_iff] using hm mst a {v}

theorem grouped_vulnerable_bound (hcond : conditionalJointShortageV2)
    (hd : VulnerableDominationStatementV2) (hu : UsefulAccessibleStatementV2)
    (hh : RegularToHalfStatement) (hprob : SlabProbabilityStatement)
    (p : SlabParams) (hp : standing p) (H : ℝ) (hH : 0 < H)
    (b : ℝ) (hb : 0 ≤ b) (huse : UsefulAtV2 p H)
    (halloc : (p.m : ℝ)*p.M ≤ p.sc.ℓ*D p/2) (hsize : 16 ≤ qu p H*p.M)
    (hjoint : jointBound p H b) (groups : Finset ℕ) (hg : groups.Nonempty)
    (hgroups : ∀ a ∈ groups, a ∈ Finset.Icc 1 p.m) (A : Finset (Cell p)) :
    (markedSlab p) {z | ∀ v ∈ A, ∃ a ∈ groups, v ∈ vulnerableV2 p (mstar p H) a z} ≤
      ENNReal.ofReal ((b + (groups.card : ℝ)*Real.exp (-qu p H*p.M/8))^A.card) := by
  classical
  let q : ℝ := Real.exp (-qu p H*p.M/8)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hjoint' (S : Finset (Cell p)) :
      (ordinarySlab p) {s | ∀ v ∈ S, ¬certificate p H v s} ≤
        (ENNReal.ofReal b)^S.card := by
    simpa only [ENNReal.ofReal_pow hb] using hjoint S
  have hcond' (s : SlabSample p) (hs : validSample p s) (T : Finset (Cell p))
      (hc : ∀ v ∈ T, certificate p H v s) (g : Cell p → ℕ)
      (hgg : ∀ v ∈ T, g v ∈ groups) :
      (allocationLaw p s) {L | ∀ v ∈ T, shortageV2 p H s L (g v) v} ≤
        (ENNReal.ofReal q)^T.card := by
    rw [← ENNReal.ofReal_pow hq]
    exact hcond p hp H hH huse halloc s hs T hc g
      (fun v hv => hgroups (g v) (hgg v hv))
  have hbound := bind_correlated_bound_ae (ordinarySlab p) (allocationLaw p)
    (allocationLift_measurable p).aemeasurable (certificate p H) (validSample p)
    (selected p) (fun a v z => shortageV2 p H z.1 z.2 a v) groups hg
    (ENNReal.ofReal b) (ENNReal.ofReal q) hjoint' hcond' (hprob p hp).2.2 A
    {z | ∀ v ∈ A, ∃ a ∈ groups, v ∈ vulnerableV2 p (mstar p H) a z}
    (vulnerable_event_measurable p hp (mstar p H) groups A) (by
      intro z hz hsel
      refine ⟨hsel.1, ?_⟩
      intro v hv
      obtain ⟨a, ha, hbad⟩ := hz v hv
      rcases hd hu hh p hp H hH huse hsize z hsel a (hgroups a ha) v hbad with hc | hs
      · exact Or.inl hc
      · exact Or.inr ⟨a, ha, hs⟩)
  have hmul : 0 ≤ (groups.card : ℝ)*q := mul_nonneg (Nat.cast_nonneg _) hq
  have he : (ENNReal.ofReal b + (groups.card : ℝ≥0∞)*ENNReal.ofReal q)^A.card =
      ENNReal.ofReal ((b + (groups.card : ℝ)*q)^A.card) := by
    rw [ENNReal.ofReal_pow (add_nonneg hb hmul), ENNReal.ofReal_add hb hmul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact hbound.trans_eq he

theorem CorrelatedCertificateExpansionStatementV2_holds :
    SFLean.Full.Fix2.LTOR.CorrelatedCertificateExpansionStatementV2 := by
  classical
  intro hcond hd hu hh hprob p hp H hH b hb huse halloc hsize hjoint
  constructor
  · intro a ha A
    have h := grouped_vulnerable_bound hcond hd hu hh hprob p hp H hH b hb.1.le
      huse halloc hsize hjoint {a} (Finset.singleton_nonempty a)
      (by intro c hc; simpa only [Finset.mem_singleton.mp hc] using ha) A
    simpa [Finset.subset_iff] using h
  · intro a ha c hc hac A
    have h := grouped_vulnerable_bound hcond hd hu hh hprob p hp H hH b hb.1.le
      huse halloc hsize hjoint {a, c} (Finset.insert_nonempty _ _)
      (by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        · exact ha
        · exact hc) A
    simpa [Finset.subset_iff, hac] using h


end SFLean.Full.Contrib.CC01.Stiffness
