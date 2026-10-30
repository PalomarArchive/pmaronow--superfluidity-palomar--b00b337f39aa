module

public import SFLean.W.RESID220.HeatSeries
public import SFLean.Full.Contrib.RESID220.KernelPairing

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID220
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID220

theorem labelled_kernel_of_pairings (g : Geometry) (hg : geometryValid g)
    (hp : ∀ r j W, 0 < r → 0 < j → boundedField W →
      ∀ (a : ℕ → ℝ) (v : ℕ → Jet g j), LabelledEigenfamily g r j W a v →
        ∃ K, PositiveHeatPairing g j a v K) :
    ∃ h : HeatKernelData g,
      SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 g h ∧
      KernelPositivityStatement g h := by
  classical
  have hsector (r : ℝ) (j : ℕ) (W : Point → ℝ) :
      ∃ (a : ℕ → ℝ) (v : ℕ → Jet g j) (K : ℝ → Config j → Config j → ℝ),
        0 < r → 0 < j → boundedField W →
        (∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1) →
          LabelledEigenfamily g r j W a v ∧ PositiveHeatPairing g j a v K := by
    by_cases hh : 0 < r ∧ 0 < j ∧ boundedField W ∧
        ∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1
    · obtain ⟨a, v, hv⟩ := labelled_weak_basis g hg r j hh.2.1 hh.2.2.2 W hh.2.2.1
      obtain ⟨K, hK⟩ := hp r j W hh.1 hh.2.1 hh.2.2.1 a v hv
      exact ⟨a, v, K, fun _ _ _ _ => ⟨hv, hK⟩⟩
    · exact ⟨fun _ => 0, fun _ => 0, fun _ _ _ => 0,
        fun hr hj hW hn => (hh ⟨hr, hj, hW, hn⟩).elim⟩
  choose a v K hK using hsector
  let h : HeatKernelData g := ⟨fun r j W t X Y =>
    if j = 0 then 1 else
      if ∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1 then K r j W t X Y else 0⟩
  have hpos : KernelPositivityStatement g h := by
    intro r j W t hr hW ht
    by_cases hj : j = 0
    · exact ⟨by simp only [h, ite_eq_left hj]; exact measurable_const,
        fun _ _ => by simp only [h, ite_eq_left hj]; norm_num⟩
    · by_cases hn : ∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1
      · have hpair := (hK r j W hr (Nat.pos_of_ne_zero hj) hW hn).2 t ht
        exact ⟨by simpa only [h, ite_eq_right hj, ite_eq_left hn] using hpair.1,
          fun X Y => by simpa only [h, ite_eq_right hj, ite_eq_left hn] using hpair.2.1 X Y⟩
      · exact ⟨by simp only [h, ite_eq_right hj, ite_eq_right hn]; exact measurable_const,
          fun _ _ => by simp only [h, ite_eq_right hj, ite_eq_right hn]; norm_num⟩
  refine ⟨h, ⟨?_, ?_⟩, hpos⟩
  · intro r W t _ _ _ X Y
    simp only [h, ↓reduceIte]
  · intro r j W hr hj hW
    refine ⟨fun t ht => (hpos r j W t hr hW ht).1, ?_, ?_⟩
    · intro hn t _
      exact Eventually.of_forall fun X => Eventually.of_forall fun Y => by
        simp only [h, ite_eq_right (Nat.ne_of_gt hj), ite_eq_right hn]
    · intro hn
      obtain ⟨ha, hdiv, hon, hc, he⟩ := (hK r j W hr hj hW hn).1
      refine ⟨a r j W, v r j W, ha, hdiv, hon, hc,
        labelled_minmax hW hon hc ha he, he, ?_⟩
      intro t ht u w
      have hpair := ((hK r j W hr hj hW hn).2 t ht).2.2 u w
      refine ⟨?_, heat_pairing_summable ha hon t ht.le u w, ?_⟩
      · simpa only [h, ite_eq_right (Nat.ne_of_gt hj), ite_eq_left hn] using hpair.1
      · simpa only [h, ite_eq_right (Nat.ne_of_gt hj), ite_eq_left hn] using hpair.2

theorem LabelledKernelStatement_of_residuals
    (ht : SFLean.Full.Contrib.RESID220.TorusPositiveHeatKernelStatement)
    (hc : SFLean.Full.Contrib.RESID220.ContainerPositiveHeatKernelStatement) :
    SFLean.Full.Contrib.DEDUP12.LabelledKernelStatement := by
  intro _ hfk g hg
  apply labelled_kernel_of_pairings g hg
  cases g with
  | torus L => exact ht hfk L hg
  | container U => exact hc hfk U hg

end SFLean.Full.W.RESID220
