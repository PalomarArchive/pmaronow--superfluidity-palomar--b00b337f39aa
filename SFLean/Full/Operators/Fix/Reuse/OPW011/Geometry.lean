module

public import SFLean.Full.Operators.Easy
public import OAI.Analysis.HardSphere.Cutoffs.SmoothCutoff
public import OAI.Analysis.HardSphere.Geometry.FirstVariation
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Perfect

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Operators.Fix.Reuse.OPW011
open SFLean.Full.Operators

theorem circleLaw_eq (L : Length) :
    circleLaw L = (MeasureSpace.volume : Measure (AddCircle L.val)) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  simpa only [circleLaw, realLebesgue, (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume,
    restrict_Ico_eq_restrict_Ioc, zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq

theorem torusLaw_eq (N : ℕ) (L : Length) :
    torusLaw N L = (MeasureSpace.volume : Measure (Configuration N L)) := by
  simp only [torusLaw, circleLaw_eq]
  rfl

theorem configuration_nontrivial (N : ℕ) (hN : 0 < N) (L : Length) :
    Nontrivial (Configuration N L) := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hc : ((L.val / 2 : ℝ) : AddCircle L.val) ≠ 0 := by
    intro hz
    have he := (AddCircle.coe_eq_zero_iff_of_mem_Ico
      (show L.val / 2 ∈ Ico 0 L.val from ⟨by linarith [L.property], by linarith [L.property]⟩)).mp hz
    linarith [L.property]
  let : Nontrivial (AddCircle L.val) := ⟨⟨_, _, hc⟩⟩
  infer_instance

theorem allowed_infinite (N : ℕ) (hN : 0 < N) (L : Length) (a : ℝ)
    (hne : (torusAllowed N L a).Nonempty) : (torusAllowed N L a).Infinite := by
  let := configuration_nontrivial N hN L
  obtain ⟨x, hx⟩ := hne
  exact infinite_of_mem_nhds x ((torusGeometry N L a).1.mem_nhds hx)

theorem permute_inverse {N : ℕ} {L : Length} (σ : Equiv.Perm (Fin N))
    (X : Configuration N L) : torusPermute σ.symm (torusPermute σ X) = X := by
  funext i c
  simp [torusPermute]

theorem exists_separate_configurations (N : ℕ) (hN : 0 < N) (L : Length) (a : ℝ)
    (hne : (torusAllowed N L a).Nonempty) (n : ℕ) :
    ∃ x : Fin n → Configuration N L,
      (∀ i, x i ∈ torusAllowed N L a) ∧
      ∀ i j σ, torusPermute σ (x i) = x j → i = j := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨x, hx, hsep⟩ := ih
    let F : Set (Configuration N L) := ⋃ i : Fin n, range (fun σ => torusPermute σ (x i))
    have hF : F.Finite := finite_iUnion fun _ => finite_range _
    obtain ⟨y, hy, hyF⟩ := (allowed_infinite N hN L a hne).exists_notMem_finite hF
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

end SFLean.Full.Operators.Fix.Reuse.OPW011
