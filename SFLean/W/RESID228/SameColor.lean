module

public import SFLean.W.RESID228.Multipliers
public import SFLean.W.AFD27.PureIMS

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID228
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem bounded_lipschitz_mul {E : Type*} [PseudoMetricSpace E]
    {f h : E → ℝ} {K L : NNReal} (hf : LipschitzWith K f) (hh : LipschitzWith L h)
    (bf : ∀ x, |f x| ≤ 1) (bh : ∀ x, |h x| ≤ 1) :
    LipschitzWith (K+L) (fun x => f x * h x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    dist (f x * h x) (f y * h y) = |f x * (h x-h y) + (f x-f y) * h y| := by
      rw [Real.dist_eq]; congr 1; ring
    _ ≤ |f x| * |h x-h y| + |f x-f y| * |h y| := by
      simpa only [abs_mul] using abs_add_le (f x * (h x-h y)) ((f x-f y) * h y)
    _ ≤ |h x-h y| + |f x-f y| := by
      nlinarith [abs_nonneg (h x-h y), abs_nonneg (f x-f y), bf x, bh y]
    _ ≤ (K+L : NNReal) * dist x y := by
      simpa only [NNReal.coe_add, add_mul, Real.dist_eq, add_comm] using
        add_le_add (hh.dist_le_mul x y) (hf.dist_le_mul x y)

theorem bounded_lipschitz_prod {E I : Type*} [PseudoMetricSpace E]
    (s : Finset I) (f : I → E → ℝ)
    (hf : ∀ i ∈ s, ∃ L : NNReal, LipschitzWith L (f i))
    (hb : ∀ i ∈ s, ∀ x, |f i x| ≤ 1) :
    ∃ L : NNReal, LipschitzWith L (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨K, hK⟩ := hf i (Finset.mem_insert_self _ _)
    obtain ⟨L, hL⟩ := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
      (fun k hk => hb k (Finset.mem_insert_of_mem hk))
    refine ⟨K+L, ?_⟩
    simp only [Finset.prod_insert hi]
    apply bounded_lipschitz_mul hK hL (hb i (Finset.mem_insert_self _ _))
    intro x
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun k hk => hb k (by simp [hk]) x)

def sameFactor {a : ℕ} (f : Point → ℝ) (X : Config a) : ℝ := ∏ i, f (X i)

theorem sameFactor_valid {U : Set Point} {f : Point → ℝ} {L : NNReal}
    (hf : LipschitzWith L f) (hb : ∀ x, |f x| ≤ 1) (a : ℕ) :
    multiplierValid (.container U) a (sameFactor f) := by
  refine ⟨trivial, ?_, ?_, 1, ?_⟩
  · intro π X
    exact Equiv.prod_comp π (fun i => f (X i))
  · apply bounded_lipschitz_prod (E := Config a) Finset.univ (fun i X => f (X i))
    · intro i _
      refine ⟨L, ?_⟩
      apply LipschitzWith.of_dist_le_mul
      intro X Y
      exact (hf.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (dist_le_pi_dist X Y i) L.coe_nonneg)
    · exact fun _ _ X => hb _
  · intro X
    rw [sameFactor, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hb _)

theorem sameFactor_derivative {a : ℕ} (f : Point → ℝ) (X : Config a)
    (hX : ∀ i, DifferentiableAt ℝ f (X i)) (p : Direction a) :
    fderiv ℝ (sameFactor f) X (Pi.single p.1 (Pi.single p.2 1)) =
      (∏ i ∈ Finset.univ.erase p.1, f (X i)) *
        fderiv ℝ f (X p.1) (Pi.single p.2 1) := by
  have hd (i : Fin a) : HasFDerivAt (fun Y : Config a => f (Y i))
      ((fderiv ℝ f (X i)).comp (ContinuousLinearMap.proj i)) X :=
    (hX i).hasFDerivAt.comp X (hasFDerivAt_apply i X)
  change fderiv ℝ (fun Y : Config a => ∏ i, f (Y i)) X _ = _
  rw [(HasFDerivAt.finsetProd (fun i _ => hd i)).fderiv]
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

end SFLean.Full.W.RESID228
