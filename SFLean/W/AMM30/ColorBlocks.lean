module

public import SFLean.W.AMM30.PathFactors

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM30
open SFLean.Full.Contrib SFLean.Full.Contrib.AMM SFLean.Full.Contrib.AMM30
open SFLean.Full.Thermal.Slab
open SFLean.Full.Thermal.Sandwich (colorAllowed sectorGap)
open SFLean.Full.Defs.Paths (R3 Time Start)

theorem colorAllowed_blocks (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (ho : occupationTotal a o ≤ a.q.N) (X : Start a.q.N) :
    X ∈ colorAllowed a.pathJob.geometry (occupationAssignment a o) ↔
      splitStart a o ho X none ∈ allowed (SUPT.native a.q).geometry
        (a.q.N-occupationTotal a o) (radius (SUPT.native a.q)) ∧
      ∀ (n : Fin (a.nstar+1)) (j : Fin (o n).val), splitStart a o ho X (some n) j ∈
        neighborhood (SUPT.native a.q).geometry (sites a.q a.A) n := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j
      exact h.1 _ (blockIndex_color a o ho none j)
    · intro i j hij
      apply h.2.1 _ _ _ (blockIndex_color a o ho none i) (blockIndex_color a o ho none j)
      intro he
      apply hij
      exact eq_of_heq (Sigma.mk.inj_iff.mp ((blockEquiv a o ho).injective he)).2
    · intro n j
      exact h.2.2 _ n (blockIndex_color a o ho (some n) j)
  · rintro ⟨h₀, hm⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨j, hj⟩ := (blockFiberEquiv a o ho none).surjective ⟨i,hi⟩
      have hv : blockEquiv a o ho ⟨none,j⟩ = i := congrArg Subtype.val hj
      simpa only [splitStart, hv, Application.pathJob, Fix2.SAND.PathJob.geometry] using h₀.1 j
    · intro i j hij hi hj
      obtain ⟨k, hk⟩ := (blockFiberEquiv a o ho none).surjective ⟨i,hi⟩
      obtain ⟨l, hl⟩ := (blockFiberEquiv a o ho none).surjective ⟨j,hj⟩
      have hki : blockEquiv a o ho ⟨none,k⟩ = i := congrArg Subtype.val hk
      have hlj : blockEquiv a o ho ⟨none,l⟩ = j := congrArg Subtype.val hl
      have hkl : k ≠ l := by
        intro he
        apply hij
        rw [← hki, ← hlj, he]
      simpa only [splitStart, hki, hlj, Application.pathJob, Fix2.SAND.PathJob.geometry] using h₀.2 k l hkl
    · intro i n hi
      obtain ⟨j, hj⟩ := (blockFiberEquiv a o ho (some n)).surjective ⟨i,hi⟩
      have hv : blockEquiv a o ho ⟨some n,j⟩ = i := congrArg Subtype.val hj
      simpa only [splitStart, hv, Application.pathJob, Fix2.SAND.PathJob.geometry] using hm n j

theorem colorSurvival_blocks (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (ho : occupationTotal a o ≤ a.q.N) (w : Fin a.q.N → Path 1) :
    (∀ t : Time, (fun i => canonical (SUPT.native a.q).geometry (w i t 0)) ∈
      colorAllowed a.pathJob.geometry (occupationAssignment a o)) ↔
      ∀ c : Option (Fin (a.nstar+1)),
        (fun j => w (blockEquiv a o ho ⟨c,j⟩)) ∈ blockSurvival a o c := by
  have hc (t : Time) :
      ((fun i => canonical (SUPT.native a.q).geometry (w i t 0)) ∈
        colorAllowed a.pathJob.geometry (occupationAssignment a o)) ↔
      ((fun i => w i t 0) ∈ colorAllowed a.pathJob.geometry (occupationAssignment a o)) :=
    SFLean.Full.W.F2SAN005.colorAllowed_canonical a.pathJob (occupationAssignment a o) _
  simp only [hc, colorAllowed_blocks a o ho,
    Option.forall, blockSurvival, mem_ofPred_eq, survival, allowed,
    SFLean.Full.W.F2SAN005.assemblePaths, ContinuousMap.coe_mk, splitStart]
  constructor
  · intro h
    exact ⟨fun t => (h t).1, fun n j t => (h t).2 n j⟩
  · rintro ⟨h₀, hm⟩ t
    exact ⟨h₀ t, fun n j => hm n j t⟩

def speciesGap (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (c : Option (Fin (a.nstar+1))) : ℝ≥0∞ :=
  match c with
  | none => 1
  | some n => ENNReal.ofReal (Real.exp (-beta (SUPT.native a.q)*gap a.k (SUPT.native a.q) n*(o n).val))

theorem sectorGap_blocks (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (ho : occupationTotal a o ≤ a.q.N) :
    sectorGap a.pathJob.geometry (occupationAssignment a o) =
      ∑ n : Fin (a.nstar+1), ((o n).val : ℝ)*gap a.k (SUPT.native a.q) n := by
  dsimp +instances only [sectorGap, Application.pathJob, Fix2.SAND.PathJob.geometry, SUPT.native]
  rw [← (blockEquiv a o ho).sum_comp]
  simp only [Fintype.sum_sigma, blockIndex_color, Fintype.sum_option,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    blockSize, mul_zero, zero_add]

theorem speciesGap_product (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (ho : occupationTotal a o ≤ a.q.N) :
    ENNReal.ofReal (Real.exp (-beta (SUPT.native a.q)*
      sectorGap a.pathJob.geometry (occupationAssignment a o))) =
      ∏ c : Option (Fin (a.nstar+1)), speciesGap a o c := by
  rw [sectorGap_blocks a o ho, Finset.mul_sum, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), Fintype.prod_option]
  simp only [speciesGap, one_mul]
  apply Finset.prod_congr rfl
  intro n _
  congr 2
  ring

end SFLean.Full.W.AMM30
