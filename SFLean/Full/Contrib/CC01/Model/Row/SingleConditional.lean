module

public import SFLean.Full.Contrib.CC01.Model.Concrete.Vulnerable

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem allocation_single_chernoff (p : Parameters) (s : SlabSample p)
    (T : Finset (ActiveCell p)) (a : ℕ) (ha : a ∈ Finset.Icc 1 p.groups)
    (marks : ActiveCell p → Finset (Row p)) (f : ℝ) (hf : f ∈ Icc (0 : ℝ) 1)
    (hsize : ∀ v ∈ T, p.groups*p.perCell ≤ (eligibleRows p s v.val).card)
    (hmarks : ∀ v ∈ T, f*(eligibleRows p s v.val).card ≤
      (((eligibleRows p s v.val) ∩ marks v).card : ℝ)) :
    allocationLaw p s {L | ∀ v ∈ T,
      (((groupRows p L a v) ∩ marks v).card : ℝ) < f*p.perCell/2} ≤
      ENNReal.ofReal ((Real.exp (-f*p.perCell/8))^T.card) := by
  have h := SFLean.Full.W.LNX048.allocationLaw_joint_le p s
    (fun v => {L | ((((L.entries.drop ((a-1)*p.perCell)).take p.perCell).toFinset ∩
      marks v).card : ℝ) < f*p.perCell/2}) T (ENNReal.ofReal (Real.exp (-f*p.perCell/8)))
    (fun v hv => SFLean.Full.W.LNX048.listLaw_group_chernoff p s v
      (hsize v hv) a ha (marks v) f hf (hmarks v hv))
  simpa only [groupRows, Set.mem_ofPred_eq, ENNReal.ofReal_pow (Real.exp_pos _).le] using h

theorem conditional_single_bound (p : Parameters) (hp : standing p) (H : ℝ) (hH : 0 < H)
    (hdet : deterministicSupply p.spatial H p.t.val (D p))
    (halloc : (p.groups : ℝ)*p.perCell ≤ p.spatial.ell*D p/2)
    (s : SlabSample p) (hs : SFLean.Full.W.LNX034.ordinaryGood p s)
    (T : Finset (ActiveCell p))
    (hc : ∀ v ∈ T, certificate p.spatial H (D p) p.alpha p.t.val v.val s.2.2)
    (a : ℕ) (ha : a ∈ Finset.Icc 1 p.groups) :
    allocationLaw p s {L | ∀ v ∈ T,
      (((groupRows p L a v) ∩ usefulLabels p.spatial (D p) p.alpha p.t.val v.val s.2.2).card : ℝ)
        < (9*p.spatial.ell/(20*H))*p.perCell/2} ≤
      ENNReal.ofReal ((Real.exp (-(9*p.spatial.ell/(20*H))*p.perCell/8))^T.card) := by
  by_cases ht : T.Nonempty
  · obtain ⟨v, hv⟩ := ht
    have hq := (SFLean.Full.W.CC01.Vuln.certified_counts p hp H hH hdet halloc
      s hs.2 v.val (hc v hv)).2.1
    exact allocation_single_chernoff p s T a ha
      (fun v => usefulLabels p.spatial (D p) p.alpha p.t.val v.val s.2.2) _ hq
      (fun v hv => (SFLean.Full.W.CC01.Vuln.certified_counts p hp H hH hdet halloc
        s hs.2 v.val (hc v hv)).1)
      (fun v hv => (SFLean.Full.W.CC01.Vuln.certified_counts p hp H hH hdet halloc
        s hs.2 v.val (hc v hv)).2.2)
  · have hT : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
    letI := SFLean.Full.W.LNX048.allocationLaw_probability p s
    simp [hT]

end SFLean.Full.Contrib.CC01.Model.Row
