module

public import SFLean.Full.Surgery.GlobalNodes

@[expose] public section

/-! Routing avoidance and H5(b) force the sign needed for real acceptance bounds. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.SGW015
open SFLean.SkeletonB

variable (S : SurgeryModel)

/-- A route cannot avoid every active cell while staying within the active set. -/
theorem full_active_rejected
    (hrows : ∀ e, (S.rows e).Λact = S.active)
    (hroute : ∀ e, SFLean.Surgery.H5a (S.rows e) S.router)
    (e : S.Exp) (Γ : S.Skel) : S.router.route S.active Γ = none := by
  cases heq : S.router.route S.active Γ with
  | none => rfl
  | some γ =>
    have hc := γ.three_le
    obtain ⟨v, hv⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < γ.cells.length)
    have ha := hroute e S.active (by rw [hrows e]) Γ γ heq v hv
    exact (ha.2 (hrows e ▸ ha.1)).elim

/-- A two-point environment law tests H5(b) on a positive rejection event. -/
theorem acceptance_constant_nonneg (r : RouteConstants)
    (henv : S.envMeas = ⊤) [IsProbabilityMeasure S.skelLaw]
    (hp0 : 0 < r.p0) (hb : H5b S r)
    (hrows : ∀ e, (S.rows e).Λact = S.active)
    (hroute : ∀ e, SFLean.Surgery.H5a (S.rows e) S.router)
    (e : S.Exp) : 0 ≤ r.Cacc := by
  have : DiscreteMeasurableSpace (Finset S.Cell) := ⟨fun s => by rw [henv]; trivial⟩
  let q : ℝ := min r.p0 1
  have hq : 0 < q := lt_min hp0 zero_lt_one
  have hq1 : q ≤ 1 := min_le_right _ _
  let w : ℝ≥0∞ := ENNReal.ofReal (q ^ S.active.card)
  have hw : 0 < w := ENNReal.ofReal_pos.mpr (pow_pos hq _)
  have hw1 : w ≤ 1 := by
    simpa [w] using ENNReal.ofReal_le_ofReal (pow_le_one₀ hq.le hq1)
  let β : Measure (Finset S.Cell) :=
    w • Measure.dirac S.active + (1-w) • Measure.dirac ∅
  have hβ : IsProbabilityMeasure β := by
    apply isProbabilityMeasure_iff.mpr
    simp only [β, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem,
      Set.mem_univ, smul_eq_mul, mul_one]
    exact add_tsub_cancel_of_le hw1
  have hpres : Prescribed S β q := by
    constructor
    · rw [ae_iff]
      simp [β, Measure.add_apply, Measure.smul_apply]
    · intro F
      by_cases hF : F = ∅
      · subst F
        have := hβ
        simp
      by_cases hFa : F ⊆ S.active
      · have hpow : q ^ S.active.card ≤ q ^ F.card :=
          pow_le_pow_of_le_one hq.le hq1 (Finset.card_le_card hFa)
        simpa [β, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply',
          hFa, hF, w] using ENNReal.ofReal_le_ofReal hpow
      · simp [β, Measure.add_apply, Measure.smul_apply, hFa, hF]
  have hbound := hb β hβ q ⟨hq.le, hq1⟩ (min_le_left _ _) hpres
  have hpos : 0 < (β.prod S.skelLaw) {z | S.router.route z.1 z.2 = none} := by
    apply lt_of_lt_of_le hw
    calc
      w = (w • Measure.dirac S.active) {S.active} := by simp
      _ ≤ β {S.active} := by
        exact Measure.le_add_right le_rfl _
      _ = (β.prod S.skelLaw) ({S.active} ×ˢ Set.univ) := by
        rw [Measure.prod_prod]
        simp
      _ ≤ _ := measure_mono (by
        rintro ⟨B, Γ⟩ ⟨hB, _⟩
        have hBa : B = S.active := hB
        subst B
        exact full_active_rejected S hrows hroute e Γ)
  have hmul : 0 < r.Cacc * q := ENNReal.ofReal_pos.mp (hpos.trans_le hbound)
  exact le_of_lt ((mul_pos_iff_of_pos_right hq).mp hmul)

end SFLean.Full.W.SGW015
