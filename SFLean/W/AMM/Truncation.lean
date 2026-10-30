module

public import SFLean.Full.Contrib.AMM.TraceLeaves

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.AMM
open SFLean.Full.Contrib.AMM
open SFLean.Full.Thermal.Slab

theorem weight_monotone (s : Spatial) (q : Parameters) (E : Event)
    (A : Finset Site) (lam : ℝ) :
    Monotone (fun n : ℕ => fun x : Path q.N => (SFLean.Full.Fix2.SAND.PathJob.mk s
      ⟨1, 1, fun _ => 1, fun _ => 1, 2⟩ q E A lam n).weight x) := by
  intro m n hmn x
  apply Finset.prod_le_prod
  intro i _
  dsimp only [SFLean.Full.Fix2.SAND.PathJob.lam, SFLean.Full.Fix2.SAND.PathJob.q,
    SFLean.Full.Fix2.SAND.PathJob.sites, SFLean.Full.Fix2.SAND.PathJob.s,
    SFLean.Full.Fix2.SAND.PathJob.event, SFLean.Full.Fix2.SAND.PathJob.nstar]
  apply add_le_add le_rfl
  gcongr
  split_ifs <;> simp_all
  omega

theorem weight_full (s : Spatial) (q : Parameters) (E : Event)
    (A : Finset Site) (lam : ℝ) (hlam : 0 < lam) (x : Path q.N) (n : ℕ)
    (hn : ∀ i, exitCount (particle x i) ≤ n) :
    (SFLean.Full.Fix2.SAND.PathJob.mk s
      ⟨1, 1, fun _ => 1, fun _ => 1, 2⟩ q E A lam n).weight x =
      ENNReal.ofReal (Real.exp (lam*markedStatistic s q E A x)) := by
  have hf (i : Fin q.N) :
      1+ENNReal.ofReal (Real.exp (lam*visitsTo q.geometry A (particle x i))-1)*
        (if pathEvent s q E (particle x i) ∧ exitCount (particle x i) ≤ n then 1 else 0) =
      ENNReal.ofReal (Real.exp (lam*(if pathEvent s q E (particle x i)
        then (visitsTo q.geometry A (particle x i) : ℝ) else 0))) := by
    by_cases h : pathEvent s q E (particle x i)
    · simp only [h, hn i, and_self, ite_true, mul_one]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
        (sub_nonneg.mpr (Real.one_le_exp (by positivity)))]
      congr 1
      ring
    · simp [h]
  change (∏ i, _) = _
  simp_rw [hf]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
    ← Real.exp_sum, ← Finset.mul_sum]
  rfl

theorem MomentTruncationStatement_holds : SFLean.Full.Contrib.AMM.MomentTruncationStatement := by
  intro s q E A lam hlam
  let P (n : ℕ) : SFLean.Full.Fix2.SAND.PathJob :=
    ⟨s, ⟨1, 1, fun _ => 1, fun _ => 1, 2⟩, q, E, A, lam, n⟩
  have hm : Monotone (fun n : ℕ => fun x : Path q.N => (P n).weight x) :=
    weight_monotone s q E A lam
  have he (x : Path q.N) : (⨆ n, (P n).weight x) =
      ENNReal.ofReal (Real.exp (lam*markedStatistic s q E A x)) := by
    let N := ∑ i : Fin q.N, exitCount (particle x i)
    have hN (i : Fin q.N) : exitCount (particle x i) ≤ N := by
      exact Finset.single_le_sum (f := fun i : Fin q.N => exitCount (particle x i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hfull : (P N).weight x = ENNReal.ofReal (Real.exp (lam*markedStatistic s q E A x)) :=
      weight_full s q E A lam hlam x N hN
    apply le_antisymm
    · apply iSup_le
      intro n
      have hn : ∀ i, exitCount (particle x i) ≤ max n N := fun i =>
        (hN i).trans (le_max_right _ _)
      exact (hm (le_max_left n N) x).trans_eq (weight_full s q E A lam hlam x _ hn)
    · rw [← hfull]
      exact le_iSup (fun n => (P n).weight x) N
  unfold markedMoment
  simp_rw [← he]
  exact lintegral_iSup (fun n => SFLean.Full.W.F2SAN006.measurable_weight (P n)) hm

end SFLean.Full.W.AMM
