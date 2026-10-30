module

public import SFLean.W.CFD31.RealMultiplier
public import SFLean.W.DEDUP05.TorusRegularity

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD31
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def oneColorProduct {n : ℕ} (f : Point → ℝ) (X : Config n) : ℝ := ∏ i, f (X i)

theorem oneColorProduct_bound {n : ℕ} {f : Point → ℝ}
    (hb : ∀ x, |f x| ≤ 1) (X : Config n) : |oneColorProduct f X| ≤ 1 := by
  rw [oneColorProduct, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hb (X i))

theorem oneColorProduct_valid (g : Geometry) {f : Point → ℝ} {L : NNReal}
    (hf : LipschitzWith L f) (hb : ∀ x, |f x| ≤ 1)
    (hp : periodicReal g 1 (fun X => f (X 0))) (n : ℕ) :
    multiplierValid g n (oneColorProduct f) := by
  have hprod (s : Finset (Fin n)) :
      ∃ K : NNReal, LipschitzWith K (fun X : Config n => ∏ i ∈ s, f (X i)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simpa using LipschitzWith.const (1 : ℝ)⟩
    | @insert i s hi ih =>
      obtain ⟨K, hK⟩ := ih
      have hfb (X : Config n) : |∏ k ∈ s, f (X k)| ≤ 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun k _ => hb (X k))
      have he : LipschitzWith L (fun X : Config n => f (X i)) := by
        apply LipschitzWith.of_dist_le_mul
        intro X Y
        exact (hf.dist_le_mul _ _).trans
          (mul_le_mul_of_nonneg_left (dist_le_pi_dist X Y i) L.coe_nonneg)
      refine ⟨L*1+1*K, ?_⟩
      simpa only [Finset.prod_insert hi, Function.comp_def, mul_one] using
        DEDUP05.bounded_mul_lipschitz
          he hK 1 1 (fun X => hb (X i)) hfb
  refine ⟨?_, ?_, hprod Finset.univ, 1, oneColorProduct_bound hb⟩
  · cases g with
    | container U => trivial
    | torus R =>
      intro z X
      apply congrArg Complex.ofReal
      apply Finset.prod_congr rfl
      intro i _
      exact Complex.ofReal_injective (hp (fun _ => z i) (fun _ => X i))
  · intro π X
    exact Equiv.prod_comp π (fun i => f (X i))

theorem oneColorProduct_derivative {n : ℕ} {f : Point → ℝ} {X : Config n}
    (hd : ∀ i, DifferentiableAt ℝ f (X i)) (p : Direction n) :
    fderiv ℝ (oneColorProduct f) X (Pi.single p.1 (Pi.single p.2 1)) =
      (∏ i ∈ Finset.univ.erase p.1, f (X i)) *
        fderiv ℝ f (X p.1) (Pi.single p.2 1) := by
  have hdi (i : Fin n) : HasFDerivAt (fun Y : Config n => f (Y i))
      ((fderiv ℝ f (X i)).comp (ContinuousLinearMap.proj i)) X :=
    (hd i).hasFDerivAt.comp X (hasFDerivAt_apply i X)
  have h := HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ => hdi i)
  change HasFDerivAt (oneColorProduct f) _ X at h
  rw [h.fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

theorem prod_erase_append_left {i k : ℕ} (f : Fin (i+k) → ℝ) (a : Fin i) :
    (∏ t ∈ Finset.univ.erase (Fin.castAdd k a), f t) =
      (∏ t ∈ Finset.univ.erase a, f (Fin.castAdd k t)) * ∏ t, f (Fin.natAdd i t) := by
  have hif {I : Type} [Fintype I] [DecidableEq I] (a : I) (f : I → ℝ) :
      (∏ t ∈ Finset.univ.erase a, f t) = ∏ t, if t = a then 1 else f t := by
    simp only [Finset.prod_ite, Finset.prod_const_one, one_mul]
    congr 1
    ext t
    simp
  rw [hif, Fin.prod_univ_add, hif]
  congr 1
  · apply Finset.prod_congr rfl
    intro t _
    simp
  · apply Finset.prod_congr rfl
    intro t _
    have hne : Fin.natAdd i t ≠ Fin.castAdd k a := by
      intro hh
      have hval := congrArg Fin.val hh
      have ha := a.isLt
      simp only [Fin.val_natAdd, Fin.coe_castAdd] at hval
      omega
    simp [hne]

end SFLean.Full.W.CFD31
