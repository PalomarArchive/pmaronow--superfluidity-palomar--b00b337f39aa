module

public import SFLean.W.AMM34.Permutation
public import SFLean.W.SLW044.ChainIntegral

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Equiv.Perm
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM34
open SFLean.Full.Defs.Paths (Duration)

theorem cycle_enumeration {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : Equiv.Perm ι) (hc : c.IsCycle) :
    ∃ e : Fin c.support.card ≃ c.support,
      ∀ i, e (SFLean.Full.Slabs.nextIndex i) =
        ⟨c (e i), apply_mem_support.mpr (e i).property⟩ := by
  obtain ⟨a, ha⟩ := hc.nonempty_support
  have hon : c.IsCycleOn c.support := by
    rw [coe_support_eq_set_support]
    exact hc.isCycleOn
  let f : Fin c.support.card → c.support := fun i =>
    ⟨(c ^ i.val) a, pow_apply_mem_support.mpr ha⟩
  have hi : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have hm := (hon.pow_apply_eq_pow_apply ha).mp (congrArg Subtype.val hij)
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hm
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨m, hm, hmx⟩ := hon.exists_pow_eq ha x.property
    exact ⟨⟨m, hm⟩, Subtype.ext hmx⟩
  let e := Equiv.ofBijective f ⟨hi, hs⟩
  refine ⟨e, fun i => ?_⟩
  apply Subtype.ext
  change (c ^ ((i.val + 1) % c.support.card)) a = c ((c ^ i.val) a)
  rw [show c ((c ^ i.val) a) = (c ^ (i.val + 1)) a by
    simp only [pow_succ', mul_apply]]
  apply (hon.pow_apply_eq_pow_apply ha).mpr
  exact Nat.mod_modEq _ _

theorem support_cycle_integral {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ]
    (K : Duration → E × E → ℝ≥0∞) (hK : ∀ u, Measurable (K u))
    (hcomp : ∀ (u v : Duration) (x y : E),
      (∫⁻ z, K u (x, z) * K v (z, y) ∂μ) =
        K (SFLean.Full.Defs.Paths.addDuration u v) (x, y))
    (c : Equiv.Perm ι) (hc : c.IsCycle) (u : Duration) :
    (∫⁻ w, supportProduct c (fun x y => K u (x, y)) w
      ∂Measure.pi (fun _ => μ)) =
      ∫⁻ x, K ⟨c.support.card * u.val,
        mul_pos (by exact_mod_cast hc.two_le_card_support.trans_lt' (by omega)) u.property⟩
          (x, x) ∂μ := by
  obtain ⟨e, he⟩ := cycle_enumeration c hc
  have hpos : 0 < c.support.card := lt_of_lt_of_le (by omega) hc.two_le_card_support
  let v : Duration := ⟨c.support.card * u.val,
    mul_pos (by exact_mod_cast hpos) u.property⟩
  have h := measurePreserving_piCongrLeft (fun _ : c.support => μ) e
  rw [← h.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  calc
    _ = ∫⁻ w : Fin c.support.card → E,
        ∏ i, K u (w i, w (SFLean.Full.Slabs.nextIndex i))
          ∂Measure.pi (fun _ => μ) := by
      apply lintegral_congr
      intro w
      unfold supportProduct
      rw [← e.prod_comp]
      apply Finset.prod_congr rfl
      intro i _
      simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
      rw [← he i]
      simp only [Equiv.piCongrLeft_apply_apply]
    _ = ∫⁻ x, K v (x, x) ∂μ :=
      SFLean.Full.W.SLW044.cyclic_integral_total μ univ
        (Filter.Eventually.of_forall (fun _ => mem_univ _)) K hK
        (fun u v x y _ _ => hcomp u v x y) c.support.card hpos (fun _ => u) v
        (by simp [v])

end SFLean.Full.W.AMM34
