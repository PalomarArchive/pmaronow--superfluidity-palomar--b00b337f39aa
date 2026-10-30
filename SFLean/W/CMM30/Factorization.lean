module

public import SFLean.Full.Contrib.CMM30.Species
public import SFLean.W.CMM30.MixedField

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CMM30
open SFLean.Full.Contrib
open SFLean.Full.W.AMM30 (measurable_fieldKernel measurable_auxiliaryFieldKernel)
open SFLean.Full.Contrib.CMM SFLean.Full.Contrib.CMM30
open SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (R3 Start)

theorem speciesCanonical_none (a : Application) (W : R3 → ℝ)
    (o : Fin (a.nstar+1) → Fin (a.q.N+1)) :
    speciesCanonical a W o none =
      fieldPartition a.q (a.q.N-occupationTotal a o) W := rfl

theorem speciesCanonical_some (a : Application) (W : R3 → ℝ)
    (o : Fin (a.nstar+1) → Fin (a.q.N+1)) (n : Fin (a.nstar+1)) :
    speciesCanonical a W o (some n) =
      idealCanonical a.q.geometry (a.sites) n (o n)
        (beta a.q) (gap a.constants a.q n) W := by
  unfold speciesCanonical speciesKernel
  simp only [blockSize, ← Finset.mul_sum]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold idealCanonical
  ac_rfl

theorem measurable_speciesKernel_diagonal (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField a.q.geometry W)
    (o : Fin (a.nstar+1) → Fin (a.q.N+1)) (c : Option (Fin (a.nstar+1)))
    (π : Equiv.Perm (Fin (blockSize a o c))) :
    Measurable (fun X => speciesKernel a W o c X (fun i => X (π i))) := by
  cases c with
  | none =>
    exact (measurable_fieldKernel _
      (SFLean.Full.W.F2SAN005.physicalRegion_open a ha) W hW _ _ _).comp
        (f := fun X : Start (a.q.N-occupationTotal a o) => (X, fun i => X (π i))) (by fun_prop)
  | some n =>
    apply Measurable.const_mul
    apply Finset.measurable_prod
    intro i _
    exact (measurable_auxiliaryFieldKernel _ _ _ W hW _).comp
      (f := fun X : Start (o n).val => (X i, X (π i))) (by fun_prop)

theorem splitStart_permutation (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (ho : occupationTotal a o ≤ a.q.N)
    (τ : ∀ c, Equiv.Perm (Fin (blockSize a o c))) (X : Start a.q.N)
    (c : Option (Fin (a.nstar+1))) :
    splitStart a o ho (fun i => X (blockPermutation a o ho τ i)) c =
      fun i => splitStart a o ho X c (τ c i) := by
  funext i
  exact congrArg X (blockPermutation_apply a o ho τ c i)

theorem OccupationFactorizationStatement_of_species (h : MixedFieldSpeciesStatement) :
    SFLean.Full.Contrib.CMM.OccupationFactorizationStatement := by
  intro a ha W hW o ho
  let F (c : Option (Fin (a.nstar+1))) (X : Start (blockSize a o c)) : ℝ≥0∞ :=
    ∑ π : Equiv.Perm (Fin (blockSize a o c)), speciesKernel a W o c X (fun i => X (π i))
  have hF (c) : Measurable (F c) :=
    Finset.measurable_sum _ (fun π _ => measurable_speciesKernel_diagonal a ha W hW o c π)
  have hi : (∫⁻ X, ∑ π : Equiv.Perm (Fin a.q.N),
      if (∀ i, occupationAssignment a o (π i) = occupationAssignment a o i) then
        mixedFieldKernel a W (beta a.q) (occupationAssignment a o)
          X (fun i => X (π i)) else 0
        ∂positionLaw a.q.geometry a.q.N) =
      ∏ c, ∫⁻ X, F c X ∂positionLaw a.q.geometry (blockSize a o c) := by
    rw [← lintegral_species_product a o ho _ F hF]
    apply lintegral_congr
    intro X
    rw [sum_preserving a o ho]
    calc
      _ = ∑ τ : ∀ c, Equiv.Perm (Fin (blockSize a o c)), ∏ c,
          speciesKernel a W o c (splitStart a o ho X c)
            (fun i => splitStart a o ho X c (τ c i)) := by
        apply Finset.sum_congr rfl
        intro τ _
        rw [h a ha W hW o ho]
        simp only [splitStart_permutation]
      _ = _ := product_sum_permutations a o (fun c π =>
        speciesKernel a W o c (splitStart a o ho X c) (fun i => splitStart a o ho X c (π i)))
  have hn : (((a.q.N-occupationTotal a o).factorial : ℝ≥0∞) *
      ∏ n, ((o n).val.factorial : ℝ≥0∞))⁻¹ =
      ∏ c : Option (Fin (a.nstar+1)), ((blockSize a o c).factorial : ℝ≥0∞)⁻¹ := by
    rw [Fintype.prod_option]
    simp only [blockSize]
    rw [ENNReal.mul_inv (a := ((a.q.N-occupationTotal a o).factorial : ℝ≥0∞))
      (Or.inl (by exact_mod_cast Nat.factorial_ne_zero (a.q.N-occupationTotal a o)))
      (Or.inl (ENNReal.natCast_ne_top _))]
    congr 1
    exact ENNReal.prod_inv_distrib (fun i _ _ _ _ =>
      Or.inl (by exact_mod_cast Nat.factorial_ne_zero (o i).val))
  rw [occupationLoop, hn, hi, ← Finset.prod_mul_distrib]
  change (∏ c : Option (Fin (a.nstar+1)), speciesCanonical a W o c) = _
  rw [Fintype.prod_option, speciesCanonical_none]
  congr 1
  exact Finset.prod_congr rfl (fun n _ => speciesCanonical_some a W o n)

theorem OccupationFactorizationStatement_holds :
    SFLean.Full.Contrib.CMM.OccupationFactorizationStatement :=
  OccupationFactorizationStatement_of_species MixedFieldSpeciesStatement_holds

end SFLean.Full.W.CMM30
