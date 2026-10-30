module

public import SFLean.Full.Thermal.Energy.Foundations
public import SFLean.W.THW020.Abstract
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section
open Set

namespace SFLean.Full.W.THW020
open SFLean.Full.Thermal.Energy

abbrev HilbertJet (g : Geometry) (j : ℕ) :=
  PiLp 2 (fun _ : Option (Direction j) => Scalar g j)

def optionJetEquiv (g : Geometry) (j : ℕ) :
    (Option (Direction j) → Scalar g j) ≃L[ℂ] Jet g j where
  toLinearEquiv := LinearEquiv.piOptionEquivProd ℂ
  continuous_toFun := (continuous_apply none).prodMk
    (continuous_pi fun p => continuous_apply (some p))
  continuous_invFun := continuous_pi fun p => by
    cases p with
    | none => exact continuous_fst
    | some p => exact (continuous_apply p).comp continuous_snd

def hilbertJetEquiv (g : Geometry) (j : ℕ) : HilbertJet g j ≃L[ℂ] Jet g j :=
  (PiLp.continuousLinearEquiv _ ℂ _).trans (optionJetEquiv g j)

theorem hilbertJet_inner {g : Geometry} {j : ℕ} (u v : HilbertJet g j) :
    inner ℂ u v = inner ℂ (hilbertJetEquiv g j u).1 (hilbertJetEquiv g j v).1 +
      ∑ p : Direction j,
        inner ℂ ((hilbertJetEquiv g j u).2 p) ((hilbertJetEquiv g j v).2 p) := by
  rw [PiLp.inner_apply, Fintype.sum_option]
  rfl

theorem hilbertJet_norm_sq {g : Geometry} {j : ℕ} (u : HilbertJet g j) :
    ‖u‖ ^ 2 = ‖(hilbertJetEquiv g j u).1‖ ^ 2 + kinetic (hilbertJetEquiv g j u) := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
  rfl

def hilbertDomain {g : Geometry} {j : ℕ} (E : Submodule ℂ (Jet g j)) :
    Submodule ℂ (HilbertJet g j) := E.comap (hilbertJetEquiv g j).toLinearMap

def scalarEmbedding {g : Geometry} {j : ℕ} (E : Submodule ℂ (Jet g j)) :
    hilbertDomain E →L[ℂ] Scalar g j :=
  (PiLp.proj _ _ none).comp (hilbertDomain E).subtypeL

theorem scalarEmbedding_eq {g : Geometry} {j : ℕ} (E : Submodule ℂ (Jet g j))
    (u : hilbertDomain E) :
    scalarEmbedding E u = (hilbertJetEquiv g j (u : HilbertJet g j)).1 := rfl

theorem representation_of_submodule {g : Geometry} {j : ℕ}
    (E : Submodule ℂ (Jet g j)) (hE : IsClosed (E : Set (Jet g j)))
    (hcompact : IsCompact (closure (Prod.fst ''
      {u : Jet g j | u ∈ E ∧ ‖u.1‖ ^ 2 + kinetic u ≤ 1})))
    (Q : Scalar g j →L[ℂ] Scalar g j) (hQ : Q.IsPositive) :
    ∃ R : Scalar g j →L[ℂ] Scalar g j, R.IsPositive ∧ IsCompactOperator R ∧
      ∀ f : Scalar g j, ∃ u ∈ E, u.1 = R f ∧ ∀ v ∈ E,
        inner ℂ v.1 u.1 + (∑ p : Direction j, inner ℂ (v.2 p) (u.2 p)) +
          inner ℂ v.1 (Q u.1) = inner ℂ v.1 f := by
  letI : IsClosed (hilbertDomain E : Set (HilbertJet g j)) :=
    hE.preimage (hilbertJetEquiv g j).continuous
  letI : CompleteSpace (hilbertDomain E) := IsClosed.completeSpace_coe
  have hJ : IsCompactOperator (scalarEmbedding E) := by
    apply (isCompactOperator_iff_image_closedBall_subset_compact
      (scalarEmbedding E).toLinearMap (r := 1) zero_lt_one).mpr
    refine ⟨_, hcompact, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    apply subset_closure
    refine ⟨hilbertJetEquiv g j (u : HilbertJet g j), ⟨u.property, ?_⟩, rfl⟩
    have hn : ‖(u : HilbertJet g j)‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right, Submodule.coe_norm] using hu
    rw [← hilbertJet_norm_sq]
    nlinarith [norm_nonneg (u : HilbertJet g j)]
  obtain ⟨R, hRpos, hRcompact, hR⟩ :=
    compact_positive_form_inverse (scalarEmbedding E) hJ Q hQ
  refine ⟨R, hRpos, hRcompact, ?_⟩
  intro f
  obtain ⟨u, hu, hweak⟩ := hR f
  refine ⟨hilbertJetEquiv g j (u : HilbertJet g j), u.property, hu, ?_⟩
  intro v hv
  let v' : hilbertDomain E := ⟨(hilbertJetEquiv g j).symm v, by
    change hilbertJetEquiv g j ((hilbertJetEquiv g j).symm v) ∈ E
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hv⟩
  have hh := hweak v'
  change inner ℂ (v' : HilbertJet g j) (u : HilbertJet g j) + _ = _ at hh
  rw [hilbertJet_inner] at hh
  simpa only [scalarEmbedding_eq, v', ContinuousLinearEquiv.apply_symm_apply] using hh

end SFLean.Full.W.THW020
