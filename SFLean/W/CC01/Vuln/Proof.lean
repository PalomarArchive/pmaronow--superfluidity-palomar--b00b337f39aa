module

public import SFLean.W.CC01.Vuln.Bounds
public import SFLean.W.LTX063.Expansion

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.W.CC01
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem VulnerableTailStatement_holds : SFLean.Full.NCRI.Local.VulnerableTailStatement := by
  intro p hp H base hH hb hdet hjoint
  dsimp only
  intro halloc hsize a ha b hb' A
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
        < q*p.perCell/2 ∨
      (((groupRows p z.2 b v) ∩ usefulLabels p.spatial (D p) p.alpha p.t.val v.val z.1.2.2).card : ℝ)
        < q*p.perCell/2
    have hJ (S : Finset (ActiveCell p)) :
        ordinarySlab p {s | ∀ v ∈ S, ¬cert v s} ≤ (ENNReal.ofReal base)^S.card := by
      have hs : S.image Subtype.val ⊆ active p := by
        intro v hv
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
        exact w.property
      have h := hjoint (S.image Subtype.val) hs
      simpa only [cert, Finset.forall_mem_image,
        Finset.card_image_of_injective _ Subtype.val_injective,
        ENNReal.ofReal_pow hb.1.le] using h
    have hC (s : SlabSample p) (hs : SFLean.Full.W.LNX034.ordinaryGood p s)
        (S : Finset (ActiveCell p)) (hc : ∀ v ∈ S, cert v s)
        (g : ActiveCell p → Unit) (_hg : ∀ v ∈ S, g v ∈ ({()} : Finset Unit)) :
        allocationLaw p s {L | ∀ v ∈ S, bad (g v) v (s,L)} ≤
          (ENNReal.ofReal (2*e))^S.card := by
      rw [← ENNReal.ofReal_pow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) he)]
      exact Vuln.conditional_two_group_bound p hp H hH hdet halloc s hs S hc a b ha hb'
    have hbound := SFLean.Full.W.LTX063.bind_correlated_bound_ae
      (ordinarySlab p) (allocationLaw p)
      (SFLean.Full.W.LNX034.markedKernel_measurable p).aemeasurable
      cert (SFLean.Full.W.LNX034.ordinaryGood p) (selected p) bad {()} (Finset.singleton_nonempty ())
      (ENNReal.ofReal base) (ENNReal.ofReal (2*e)) hJ hC
      (SFLean.Full.W.LNX034.markedSlab_selected p hp.1.1) T
      {z | A ⊆ vulnerable p ⌊q*p.perCell/4⌋₊ a z ∪ vulnerable p ⌊q*p.perCell/4⌋₊ b z}
      (Vuln.vulnerable_event_measurable p _ a b A) (by
        intro z hz hsel
        refine ⟨⟨hsel.1, hsel.2.1⟩, ?_⟩
        intro v hv
        by_cases hc : cert v z.1
        · right
          refine ⟨(), Finset.mem_singleton_self (), ?_⟩
          have hvm : v.val ∈ A := (Finset.mem_filter.mp hv).2
          rcases Finset.mem_union.mp (hz hvm) with hva | hvb
          · left
            exact SFLean.Full.W.LNX048.vulnerable_implies_mark_shortage p q hsize a z v _
              (fun i hi hu => Vuln.useful_accessible p hp z hsel v.val i
                (Vuln.group_subset_retained p z.2 a v hi) hu) hva
          · right
            exact SFLean.Full.W.LNX048.vulnerable_implies_mark_shortage p q hsize b z v _
              (fun i hi hu => Vuln.useful_accessible p hp z hsel v.val i
                (Vuln.group_subset_retained p z.2 b v hi) hu) hvb
        · exact Or.inl hc)
    have hbase : (ENNReal.ofReal base + (({()} : Finset Unit).card : ℝ≥0∞)*
        ENNReal.ofReal (2*e))^T.card = ENNReal.ofReal ((base+2*e)^A.card) := by
      rw [hcard]
      simp only [Finset.card_singleton, Nat.cast_one, one_mul]
      rw [← ENNReal.ofReal_add hb.1.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) he),
        ← ENNReal.ofReal_pow (add_nonneg hb.1.le (mul_nonneg (by norm_num) he))]
    exact hbound.trans_eq hbase
  · exact SFLean.Full.W.LNX048.vulnerable_bound_outside_active p _ a b A hA _

end SFLean.Full.W.CC01
