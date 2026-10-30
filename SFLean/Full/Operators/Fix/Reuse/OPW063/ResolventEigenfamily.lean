module

public import SFLean.Full.Operators.Representation
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Set
open scoped Topology

namespace SFLean.Full.Operators.Fix.Reuse.OPW063

open SFLean.Full.Operators

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype ι]

omit [Fintype ι] in
theorem scalar_smul (z : ℂ) (u : FormJet H ι) :
    scalar (z • u) = z • scalar u := rfl

theorem closedSpan_coe_eq_of_dense {α : Type*} (K : Submodule ℂ H)
    (hK : IsClosed (K : Set H)) (e : α → K)
    (he : Dense ((Submodule.span ℂ (Set.range e)) : Set K)) :
    (Submodule.span ℂ (Set.range (fun k => (e k : H)))).topologicalClosure = K := by
  have hspan : (Submodule.span ℂ (Set.range e)).map K.subtype =
      Submodule.span ℂ (Set.range (fun k => (e k : H))) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal _ _ hK
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact (e k).property
  · have hmap := Submodule.topologicalClosure_map K.subtypeL
      (Submodule.span ℂ (Set.range e))
    change (Submodule.span ℂ (Set.range e)).topologicalClosure.map K.subtype ≤
      ((Submodule.span ℂ (Set.range e)).map K.subtype).topologicalClosure at hmap
    rw [Submodule.dense_iff_topologicalClosure_eq_top.mp he,
      Submodule.map_subtype_top, hspan] at hmap
    exact hmap

/-- Normalize the weak-resolvent lifts to preserve the scalar orthonormal basis. -/
theorem ResolventToFormEigenfamilyStatement_holds :
    ResolventToFormEigenfamilyStatement (H := H) (ι := ι) := by
  classical
  intro D q b c R r e hq hb hR he
  obtain ⟨Q, hQ⟩ := hq.2.1
  obtain ⟨ho, hd, hp, ha, _, hRe⟩ := he
  obtain ⟨C, hC, hsolve⟩ := hR
  choose w hw hs hn hweak using fun k : ℕ => hsolve (e k)
  have hr (k : ℕ) : (r k : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (hp k))
  have hscalar (k : ℕ) : scalar (w k) = (r k : ℂ) • (e k : H) := by
    rw [hs k, hRe k]
    rfl
  let u : ℕ → FormJet H ι := fun k => (r k : ℂ)⁻¹ • w k
  have huD (k : ℕ) : u k ∈ D := by
    dsimp only [u]
    rw [← hQ]
    apply Q.smul_mem
    change w k ∈ (Q : Set (FormJet H ι))
    rw [hQ]
    exact hw k
  have hus (k : ℕ) : scalar (u k) = (e k : H) := by
    dsimp only [u]
    rw [scalar_smul, hscalar, smul_smul, inv_mul_cancel₀ (hr k), one_smul]
  refine ⟨u, huD, ?_, ?_, ?_, ?_⟩
  · simpa only [Function.comp_def, Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype, hus] using
      ho.comp_linearIsometry (physicalSpace D).subtypeₗᵢ
  · simpa only [hus] using closedSpan_coe_eq_of_dense (physicalSpace D)
      (Submodule.isClosed_topologicalClosure _) e hd
  · intro i j hij
    exact sub_le_sub_right ((inv_le_inv₀ (hp i) (hp j)).mpr (ha hij)) c
  · intro k v hv
    change b v ((r k : ℂ)⁻¹ • w k) =
      (((r k)⁻¹ - c : ℝ) : ℂ) * inner ℂ (scalar v) (scalar (u k))
    rw [hb.2.2.2 _ v hv (w k) (hw k), hus,
      Complex.ofReal_sub, Complex.ofReal_inv]
    have hk := hweak k v hv
    rw [hscalar, inner_smul_right] at hk
    rw [eq_sub_of_add_eq hk]
    calc
      (r k : ℂ)⁻¹ * (inner ℂ (scalar v) (e k : H) -
          (c : ℂ) * ((r k : ℂ) * inner ℂ (scalar v) (e k : H))) =
          (r k : ℂ)⁻¹ * inner ℂ (scalar v) (e k : H) -
          (c : ℂ) * ((r k : ℂ)⁻¹ * (r k : ℂ)) *
            inner ℂ (scalar v) (e k : H) := by ring
      _ = ((r k : ℂ)⁻¹ - (c : ℂ)) * inner ℂ (scalar v) (e k : H) := by
        rw [inv_mul_cancel₀ (hr k)]
        ring

end SFLean.Full.Operators.Fix.Reuse.OPW063
