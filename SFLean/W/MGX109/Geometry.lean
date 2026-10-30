module

public import SFLean.Full.Magnetic.KernelNodes
public import SFLean.Full.Operators.Fix.Reuse.OPW011.InfiniteDimension

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX109
open SFLean.Full.Operators
open SFLean.Full.Magnetic
open SFLean.Full.Operators.Fix.Reuse.OPW011
  (smoothFunctions symmetrized configurationOrbit configurationOrbit_finite
    configurationOrbit_disjoint permute_inverse)

theorem domain_infinite (p : Problem) (hN : 0 < p.N)
    (hopen : IsOpen p.domain) (hne : p.domain.Nonempty) : p.domain.Infinite := by
  let := Operators.Fix.Reuse.OPW011.configuration_nontrivial p.N hN p.M
  obtain ⟨X, hX⟩ := hne
  exact infinite_of_mem_nhds X (hopen.mem_nhds hX)

theorem exists_separate_points (p : Problem) (hN : 0 < p.N)
    (hopen : IsOpen p.domain) (hne : p.domain.Nonempty) (n : ℕ) :
    ∃ x : Fin n → State p, (∀ i, x i ∈ p.domain) ∧
      ∀ i j σ, torusPermute σ (x i) = x j → i = j := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨x, hx, hsep⟩ := ih
    let F : Set (State p) := ⋃ i : Fin n, configurationOrbit (x i)
    have hF : F.Finite := finite_iUnion fun i => configurationOrbit_finite (x i)
    obtain ⟨y, hy, hyF⟩ := (domain_infinite p hN hopen hne).exists_notMem_finite hF
    refine ⟨Fin.cons y x, ?_, ?_⟩
    · intro i
      exact Fin.cases hy hx i
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro σ he
        rfl
      · intro σ he
        have he' : torusPermute σ y = x j := he
        have he'' : y = torusPermute σ.symm (x j) := by
          rw [← he', permute_inverse]
        exact (hyF (mem_iUnion.mpr ⟨j, he'' ▸ mem_range_self _⟩)).elim
      · intro σ he
        have he' : torusPermute σ (x i) = y := he
        exact (hyF (mem_iUnion.mpr ⟨i, ⟨σ, he'⟩⟩)).elim
      · intro σ he
        exact congrArg Fin.succ (hsep i j σ he)

theorem negative_exclusion_contains_all (N : ℕ) (L : Operators.Length) :
    (univ : Set (Configuration N L)) ⊆ torusAllowed N L (-1) := by
  intro X _ i j _
  exact (by norm_num : (-1 : ℝ) < 0).trans_le (Real.sqrt_nonneg _)

theorem symmetrized_supported (p : Problem) (hpi : PermutationInvariant p)
    (f : State p → ℂ) (hs : tsupport f ⊆ p.domain) :
    tsupport (symmetrized f) ⊆ p.domain := by
  apply Operators.Fix.Reuse.OPW011.sum_supported
  intro σ _ X hX
  apply (hpi.1 σ X).mpr
  exact hs (tsupport_comp_subset_preimage (f := torusPermute σ) f
    (continuous_pi fun i => continuous_apply (σ i)) hX)

theorem exists_interpolating_supported_tests (p : Problem)
    (hopen : IsOpen p.domain) (hpi : PermutationInvariant p) {n : ℕ}
    (x : Fin n → State p) (hx : ∀ i, x i ∈ p.domain)
    (hsep : ∀ i j σ, torusPermute σ (x i) = x j → i = j) :
    ∃ f : Fin n → smoothFunctions p.N p.M (-1),
      (∀ i, tsupport (f i).val ⊆ p.domain) ∧
      ∀ i j, (f i).val (x j) =
        if i = j then (Fintype.card (Equiv.Perm (Fin p.N)) : ℂ) else 0 := by
  classical
  let F (i : Fin n) : Set (State p) :=
    ⋃ j : {j : Fin n // j ≠ i}, configurationOrbit (x j)
  have hF (i : Fin n) : (F i).Finite :=
    finite_iUnion fun j => configurationOrbit_finite (x j)
  have hcut (i : Fin n) : ∃ g : OAI.HardSphere.SmoothMultiplier p.N p.M,
      EqOn g.toFun 1 (configurationOrbit (x i)) ∧
      tsupport g.toFun ⊆ p.domain \ F i := by
    apply OAI.HardSphere.exists_smooth_cutoff p.N p.M
      (configurationOrbit_finite (x i)).isClosed (hopen.sdiff (hF i).isClosed)
    rintro X ⟨σ, rfl⟩
    refine ⟨(hpi.1 σ (x i)).mp (hx i), ?_⟩
    intro hmem
    obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
    exact (Set.disjoint_left.mp
      (configurationOrbit_disjoint x hsep i j j.property.symm)) ⟨σ, rfl⟩ hj
  choose g hgK hgU using hcut
  let f (i : Fin n) : smoothFunctions p.N p.M (-1) :=
    ⟨symmetrized (g i).toFun,
      Operators.Fix.Reuse.OPW011.symmetrized_mem (g i)
        (subset_univ _ |>.trans (negative_exclusion_contains_all p.N p.M))⟩
  refine ⟨f, fun i => symmetrized_supported p hpi (g i).toFun
    ((hgU i).trans sdiff_subset), ?_⟩
  intro i j
  change symmetrized (g i).toFun (x j) = _
  simp only [symmetrized, Finset.sum_apply]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    have he (σ : Equiv.Perm (Fin p.N)) : (g i).toFun (torusPermute σ (x i)) = 1 :=
      hgK i ⟨σ, rfl⟩
    simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · simp only [hij, ite_false]
    apply Finset.sum_eq_zero
    intro σ _
    by_contra hn
    have hs := hgU i (subset_tsupport _ hn)
    exact hs.2 (mem_iUnion.mpr ⟨⟨j, Ne.symm hij⟩, ⟨σ, rfl⟩⟩)

end SFLean.Full.W.MGX109
