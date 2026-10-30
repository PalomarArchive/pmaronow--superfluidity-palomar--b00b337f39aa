module

public import SFLean.Full.Operators.Fix.Reuse.OPW011.SmoothTests

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Operators.Fix.Reuse.OPW011
open SFLean.Full.Operators

def configurationOrbit {N : ℕ} {L : Length} (X : Configuration N L) :
    Set (Configuration N L) := range (fun σ => torusPermute σ X)

theorem configurationOrbit_finite {N : ℕ} {L : Length} (X : Configuration N L) :
    (configurationOrbit X).Finite := finite_range _

theorem configurationOrbit_disjoint {N n : ℕ} {L : Length}
    (x : Fin n → Configuration N L)
    (hsep : ∀ i j σ, torusPermute σ (x i) = x j → i = j)
    (i j : Fin n) (hij : i ≠ j) :
    Disjoint (configurationOrbit (x i)) (configurationOrbit (x j)) := by
  apply Set.disjoint_left.mpr
  rintro X ⟨σ, hσ⟩ ⟨τ, hτ⟩
  apply hij
  apply hsep i j (σ * τ.symm)
  have he := congrArg (torusPermute τ.symm) (hσ.trans hτ.symm)
  exact funext fun p => funext fun c => by
    simpa only [torusPermute, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
      using congrFun (congrFun he p) c

theorem exists_interpolating_tests {N n : ℕ} {L : Length} {a : ℝ}
    (x : Fin n → Configuration N L) (hx : ∀ i, x i ∈ torusAllowed N L a)
    (hsep : ∀ i j σ, torusPermute σ (x i) = x j → i = j) :
    ∃ f : Fin n → smoothFunctions N L a, ∀ i j,
      (f i).val (x j) = if i = j then (Fintype.card (Equiv.Perm (Fin N)) : ℂ) else 0 := by
  classical
  let F (i : Fin n) : Set (Configuration N L) :=
    ⋃ j : {j : Fin n // j ≠ i}, configurationOrbit (x j)
  have hF (i : Fin n) : (F i).Finite :=
    finite_iUnion fun j => configurationOrbit_finite (x j)
  have hcut (i : Fin n) : ∃ g : OAI.HardSphere.SmoothMultiplier N L,
      EqOn g.toFun 1 (configurationOrbit (x i)) ∧
      tsupport g.toFun ⊆ torusAllowed N L a \ F i := by
    apply OAI.HardSphere.exists_smooth_cutoff N L (configurationOrbit_finite (x i)).isClosed
      ((torusGeometry N L a).1.sdiff (hF i).isClosed)
    rintro X ⟨σ, rfl⟩
    refine ⟨((torusGeometry N L a).2 σ (x i)).mp (hx i), ?_⟩
    intro hmem
    obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
    exact (Set.disjoint_left.mp (configurationOrbit_disjoint x hsep i j j.property.symm))
      ⟨σ, rfl⟩ hj
  choose g hgK hgU using hcut
  let f (i : Fin n) : smoothFunctions N L a :=
    ⟨symmetrized (g i).toFun, symmetrized_mem (g i) ((hgU i).trans sdiff_subset)⟩
  refine ⟨f, ?_⟩
  intro i j
  change symmetrized (g i).toFun (x j) = _
  simp only [symmetrized, Finset.sum_apply]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    have he (σ : Equiv.Perm (Fin N)) : (g i).toFun (torusPermute σ (x i)) = 1 :=
      hgK i ⟨σ, rfl⟩
    simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · simp only [hij, ite_false]
    apply Finset.sum_eq_zero
    intro σ _
    by_contra hn
    have hs := hgU i (subset_tsupport _ hn)
    exact hs.2 (mem_iUnion.mpr ⟨⟨j, Ne.symm hij⟩, ⟨σ, rfl⟩⟩)

end SFLean.Full.Operators.Fix.Reuse.OPW011
