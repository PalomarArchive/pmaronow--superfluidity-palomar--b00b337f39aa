module

public import SFLean.W.RESID323.Tensor
public import SFLean.W.RESID323.Coordinates
public import SFLean.W.RESID323.OneParticle
public import SFLean.W.THX001.SpectralLower

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID323
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID219
open SFLean.Full.Contrib.RESID323

theorem finite_energy_of_labelled_eigenjets {g : Geometry} {j : ℕ} {I : Type*}
    (a : I → ℝ) (v : I → Jet g j)
    (hv : Orthonormal ℂ (fun i => (v i).1))
    (hmem : ∀ i, v i ∈ formDomain g (-1) j univ false)
    (he : ∀ i, ∀ u ∈ formDomain g (-1) j univ false,
      formPair (fun _ => 0) u (v i) = (a i : ℂ) * inner ℂ u.1 (v i).1)
    (u : Jet g j) (hu : u ∈ formDomain g (-1) j univ false) (S : Finset I) :
    ∑ i ∈ S, a i * ‖inner ℂ (v i).1 u.1‖ ^ 2 ≤ kinetic u := by
  classical
  let Q : Submodule ℂ (THW007.HilbertJet g j) :=
    (THW005.domainSubmodule g (-1) j univ false).comap
      (THW007.jetEquiv g j).toLinearMap
  let b := fun x y : THW007.HilbertJet g j =>
    formPair (fun _ => 0) (THW007.jetEquiv g j x) (THW007.jetEquiv g j y)
  let q := fun x : THW007.HilbertJet g j => kinetic (THW007.jetEquiv g j x)
  have hb : SFLean.Full.Operators.FormPairLaws (Q : Set _) b q := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x _
      exact (THW005.formPair_self (fun _ => 0) _).trans
        (congrArg Complex.ofReal (by simp [fieldEnergy, potential, particleSum, q]))
    · intro x _ y _
      exact THX001.formPair_star (fun _ => 0) _ _
    · intro x _ y _ z _
      dsimp [b]
      rw [map_add]
      exact THW005.formPair_add_right RESID219.zero_field_bounded _ _ _
    · intro c x _ y _
      dsimp [b]
      rw [map_smul]
      exact THW005.formPair_smul_right (fun _ => 0) c _ _
  let e : S → Q := fun i => ⟨(THW007.jetEquiv g j).symm (v i), by
    change THW007.jetEquiv g j ((THW007.jetEquiv g j).symm (v i)) ∈
      THW005.domainSubmodule g (-1) j univ false
    simpa only [ContinuousLinearEquiv.apply_symm_apply,
      THW005.mem_domainSubmodule] using hmem i⟩
  let w : Q := ⟨(THW007.jetEquiv g j).symm u, by
    change THW007.jetEquiv g j ((THW007.jetEquiv g j).symm u) ∈
      THW005.domainSubmodule g (-1) j univ false
    simpa only [ContinuousLinearEquiv.apply_symm_apply,
      THW005.mem_domainSubmodule] using hu⟩
  have hs (i : S) : SFLean.Full.Operators.scalar (e i : THW007.HilbertJet g j) =
      (v i).1 := by
    change (THW007.jetEquiv g j ((THW007.jetEquiv g j).symm (v i))).1 = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hw : SFLean.Full.Operators.scalar (w : THW007.HilbertJet g j) = u.1 := by
    change (THW007.jetEquiv g j ((THW007.jetEquiv g j).symm u)).1 = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have ho : Orthonormal ℂ (fun i : S =>
      SFLean.Full.Operators.scalar (e i : THW007.HilbertJet g j)) := by
    have ho' := hv.comp (fun i : S => (i : I)) Subtype.val_injective
    rw [orthonormal_iff_ite] at ho' ⊢
    intro i k
    simpa only [hs, Function.comp_apply] using ho' i k
  have hwe (i : S) (x : Q) : b x (e i) = (a i : ℂ) *
      inner ℂ (SFLean.Full.Operators.scalar (x : THW007.HilbertJet g j))
        (SFLean.Full.Operators.scalar (e i : THW007.HilbertJet g j)) := by
    dsimp [b, e]
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact he i _ x.property
  have hr := OPW064.projection_remainder Q hb e (fun i : S => a i) ho hwe w
  have hn := kinetic_nonneg (THW007.jetEquiv g j
    ((w - ∑ i, inner ℂ (SFLean.Full.Operators.scalar (e i : THW007.HilbertJet g j))
      (SFLean.Full.Operators.scalar (w : THW007.HilbertJet g j)) • e i : Q) :
        THW007.HilbertJet g j))
  change 0 ≤ q (w - ∑ i, inner ℂ
    (SFLean.Full.Operators.scalar (e i : THW007.HilbertJet g j))
    (SFLean.Full.Operators.scalar (w : THW007.HilbertJet g j)) • e i) at hn
  rw [hr] at hn
  have hqw : q w = kinetic u := by
    dsimp [q, w]
    rw [ContinuousLinearEquiv.apply_symm_apply]
  simp only [hs, hw, hqw] at hn
  have hsum : (∑ i : S, a i * ‖inner ℂ (v i).1 u.1‖ ^ 2) =
      ∑ i ∈ S, a i * ‖inner ℂ (v i).1 u.1‖ ^ 2 :=
    Finset.sum_coe_sort S (fun i => a i * ‖inner ℂ (v i).1 u.1‖ ^ 2)
  rw [hsum] at hn
  linarith

end SFLean.Full.W.RESID323
