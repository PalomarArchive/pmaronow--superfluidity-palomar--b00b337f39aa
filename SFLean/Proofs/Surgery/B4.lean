module

public import SFLean.Proofs.Surgery.B4_Integral

@[expose] public section

/-!
# Lemma 7.3(2): local insertion

Source: Aronow–Lopatto, `06-surgery.tex`, lines 132–165, commit `edaf382`.
Writer A: finite union of failed checks, followed by induction on the integrated rows.
The part (1) dependency supplies the absorbed-mass bound; no extra hypothesis is used.
-/

noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery

variable {I J Cell Grp P : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

/-- The exact frozen node for Lemma 7.3(2). -/
theorem node_b4 (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) : NodeB4Statement G D F p := by
  intro hB3 hsys hη h3 h1 h31 τ O W X W₀ ω N hs hcross hN hsmall
  have hF : FiberLaws F := hsys.2.2.1
  have hz := ((hB3 hsys hη h3 τ O W X W₀ ω hs).2 hcross).1
  have hηhalf : (1/2 : ℝ≥0) ≤ 1 - p.ηglob := by
    have h := tsub_le_tsub_left hη (1 : ℝ≥0)
    have heq : (1 : ℝ≥0) - 1/2 = 1/2 := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub (by norm_num)]
      norm_num
    rw [heq] at h
    exact h
  have hhalf : ∀ i ∈ W \ W₀, F.K i (τ i) Set.univ ≤ 2 * F.zhat τ O ω i := by
    intro i hi
    have hh : (1/2 : ℝ≥0∞) * F.K i (τ i) Set.univ ≤ F.zhat τ O ω i := by
      calc
        (1/2 : ℝ≥0∞) * F.K i (τ i) Set.univ ≤
            ((1 - p.ηglob : ℝ≥0) : ℝ≥0∞) * F.K i (τ i) Set.univ := by
          gcongr
          simpa only [one_div, ENNReal.coe_inv_two] using (ENNReal.coe_le_coe.mpr hηhalf)
        _ ≤ F.zhat τ O ω i := (hz i hi).1
    calc
      F.K i (τ i) Set.univ = 2 * ((1/2 : ℝ≥0∞) * F.K i (τ i) Set.univ) := by
        rw [one_div, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by simp : (2 : ℝ≥0∞) ≠ ⊤), one_mul]
      _ ≤ 2 * F.zhat τ O ω i := by gcongr
  let a : ℝ≥0∞ := ((1 - 2 * (N : ℝ≥0) * p.η1 : ℝ≥0) : ℝ≥0∞)
  have hmain : ∀ S : Finset I, S ⊆ W → W₀ ⊆ S →
      a ^ (S \ W₀).card * (∏ i ∈ S \ W₀, F.zhat τ O ω i) * F.ZBlock τ O W₀ X ω ≤
        F.ZBlock τ O S X ω := by
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro hSW hW₀S
      by_cases heq : S = W₀
      · subst S
        simp
      · have hnot : ¬ S ⊆ W₀ := fun h => heq (Finset.Subset.antisymm h hW₀S)
        obtain ⟨i, hiS, hi₀⟩ := Finset.not_subset.mp hnot
        have hi : i ∈ S \ W₀ := mem_sdiff.mpr ⟨hiS, hi₀⟩
        have hiW : i ∈ W \ W₀ := mem_sdiff.mpr ⟨hSW hiS, hi₀⟩
        have hSW' : S.erase i ⊆ W := (erase_subset i S).trans hSW
        have hW₀S' : W₀ ⊆ S.erase i := by
          intro k hk
          exact mem_erase.mpr ⟨fun h => hi₀ (h ▸ hk), hW₀S hk⟩
        have hiX : i ∉ X := fun hx => Finset.disjoint_left.mp hs.2.2.1 (hSW hiS) hx
        have hcount : #{k ∈ S.erase i ∪ X |
            k ≠ i ∧ G.dist (D.anch i) (D.anch k) ≤ p.Rint} ≤ N := by
          apply le_trans (Finset.card_le_card ?_) (hN i hiW)
          intro k hk
          obtain ⟨hk, hkp⟩ := mem_filter.mp hk
          refine mem_filter.mpr ⟨?_, hkp⟩
          rcases mem_union.mp hk with hk | hk
          · exact mem_union_left _ (hSW' hk)
          · exact mem_union_right _ hk
        have hstep := b4_block_step G D F p hF h1 h31 τ O (S.erase i) X ω i N
          (notMem_erase i S) hiX hs.2.2.2.2.2 (hcross i hiW) hcount (hhalf i hiW)
        have hind := ih (S.erase i) (erase_ssubset hiS) hSW' hW₀S'
        calc
          a ^ (S \ W₀).card * (∏ j ∈ S \ W₀, F.zhat τ O ω j) * F.ZBlock τ O W₀ X ω =
              (a * F.zhat τ O ω i) *
                (a ^ (S.erase i \ W₀).card * (∏ j ∈ S.erase i \ W₀, F.zhat τ O ω j) *
                  F.ZBlock τ O W₀ X ω) := by
            rw [erase_sdiff_comm, ← card_erase_add_one hi, pow_succ,
              ← mul_prod_erase (S \ W₀) (F.zhat τ O ω) hi]
            ring
          _ ≤ (a * F.zhat τ O ω i) * F.ZBlock τ O (S.erase i) X ω := by gcongr
          _ ≤ F.ZBlock τ O S X ω := by
            simpa only [insert_erase hiS] using hstep
  exact hmain W (Subset.refl _) hs.2.2.2.1

end SFLean.Surgery
