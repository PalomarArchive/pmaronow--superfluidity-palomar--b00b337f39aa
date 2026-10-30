module

public import SFLean.Full.Cycles.GeometryNodes
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SFLean.Full.W.CYW008
open SFLean.Full.Cycles SFLean.Full.Defs.Paths

theorem sum_cycleLabels {A : Type*} [AddCommMonoid A]
    (ho : OrbitEnumerationStatement) (hr : RootPartitionStatement)
    (N : ℕ) (π : Equiv.Perm (Fin N)) (f : Fin N → A) :
    (∑ i ∈ roots π, ∑ k : Fin (cycleLength π i), f (cycleLabels π i k)) =
      ∑ j : Fin N, f j := by
  classical
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun q _ => cycleLabels π q.1 q.2) (by simp) ?_ ?_ (by simp)
  · intro a ha b hb hab
    have hai : a.1 ∈ roots π := (Finset.mem_sigma.mp ha).1
    have hbi : b.1 ∈ roots π := (Finset.mem_sigma.mp hb).1
    have hao : cycleLabels π a.1 a.2 ∈ orbit π a.1 :=
      ((ho N π a.1).2.1 _).2 ⟨a.2, rfl⟩
    have hbo : cycleLabels π a.1 a.2 ∈ orbit π b.1 := by
      rw [hab]
      exact ((ho N π b.1).2.1 _).2 ⟨b.2, rfl⟩
    have he : a.1 = b.1 := (hr N π _).unique ⟨hai, hao⟩ ⟨hbi, hbo⟩
    cases a with
    | mk i k =>
      cases b with
      | mk j l =>
        dsimp at he hab
        subst j
        exact congrArg (Sigma.mk i) ((ho N π i).1 hab)
  · intro j _
    obtain ⟨i, ⟨hi, hji⟩, _⟩ := hr N π j
    obtain ⟨k, hk⟩ := ((ho N π i).2.1 j).1 hji
    exact ⟨⟨i, k⟩, Finset.mem_sigma.mpr ⟨hi, Finset.mem_univ k⟩, hk⟩

theorem CycleDisplacementStatement_holds : SFLean.Full.Cycles.CycleDisplacementStatement := by
  intro ho hr he hc hd hl hu N L s hs
  classical
  have hj (i : Fin N) :
      loopWinding L (cycleLoop L (permutation s.1) i s.2) =
        L.val⁻¹ • ∑ k : Fin (cycleLength (permutation s.1) i),
          displacement L (particlePath N L s.2 (cycleLabels (permutation s.1) i k)) := by
    unfold loopWinding cycleLoop
    rw [hd hc hl hu _ L _ (he ho N L s hs i)]
    rfl
  unfold cycles
  rw [Multiset.map_map]
  change L.val⁻¹ • ∑ j : Fin N, displacement L (particlePath N L s.2 j) =
    ∑ i ∈ roots (permutation s.1), loopWinding L (cycleLoop L (permutation s.1) i s.2)
  simp_rw [hj]
  rw [← Finset.smul_sum]
  exact congrArg (fun v : R3 => L.val⁻¹ • v)
    (sum_cycleLabels ho hr N (permutation s.1)
      (fun j => displacement L (particlePath N L s.2 j))).symm

end SFLean.Full.W.CYW008
