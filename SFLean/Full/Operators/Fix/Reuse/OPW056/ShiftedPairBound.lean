module

public import SFLean.Full.Operators.Representation
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Positive shifts and the mixed bound for closed Hermitian forms. -/

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.Operators.Fix.Reuse.OPW056

open SFLean.Full.Operators

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype ι]

omit [InnerProductSpace ℂ H] [Fintype ι] in
theorem scalar_add (u v : FormJet H ι) : scalar (u + v) = scalar u + scalar v := rfl

omit [Fintype ι] in
theorem scalar_smul (a : ℂ) (u : FormJet H ι) : scalar (a • u) = a • scalar u := rfl

def shiftedPair (b : FormJet H ι → FormJet H ι → ℂ) (c : ℝ)
    (v u : FormJet H ι) : ℂ :=
  b v u + (c : ℂ) * inner ℂ (scalar v) (scalar u)

omit [Fintype ι] in
theorem shiftedPair_laws {D : Set (FormJet H ι)} {q : FormJet H ι → ℝ}
    {b : FormJet H ι → FormJet H ι → ℂ} (hb : FormPairLaws D b q) (c : ℝ) :
    FormPairLaws D (shiftedPair b c) (fun u => q u + c * ‖scalar u‖ ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [shiftedPair, hb.1 u hu, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  · intro u hu v hv
    change b u v + (c : ℂ) * inner ℂ (scalar u) (scalar v) =
      (starRingEnd ℂ) (b v u + (c : ℂ) * inner ℂ (scalar v) (scalar u))
    rw [map_add, map_mul, Complex.conj_ofReal, inner_conj_symm,
      starRingEnd_apply, ← hb.2.1 u hu v hv]
  · intro u hu v hv w hw
    simp only [shiftedPair, hb.2.2.1 u hu v hv w hw, scalar_add, inner_add_right]
    ring
  · intro a u hu v hv
    simp only [shiftedPair, hb.2.2.2 a u hu v hv, scalar_smul, inner_smul_right]
    ring

omit [Fintype ι] in
theorem pair_norm_sq_le (Q : Submodule ℂ (FormJet H ι))
    {q : FormJet H ι → ℝ} {b : FormJet H ι → FormJet H ι → ℂ}
    (hb : FormPairLaws (Q : Set (FormJet H ι)) b q)
    (hq : ∀ u ∈ Q, 0 ≤ q u) (v u : Q) :
    ‖b v u‖ ^ 2 ≤ q v * q u := by
  let core : PreInnerProductSpace.Core ℂ Q :=
    { inner := fun x y => b x y
      conj_inner_symm := fun x y => (hb.2.1 x x.property y y.property).symm
      re_inner_nonneg := fun x => by
        change 0 ≤ (b x x).re
        rw [hb.1 x x.property, Complex.ofReal_re]
        exact hq x x.property
      add_left := fun x y z => by
        change b (↑x + ↑y) z = b x z + b y z
        rw [hb.2.1 _ (Q.add_mem x.property y.property) z z.property,
          hb.2.2.1 z z.property x x.property y y.property, star_add,
          ← hb.2.1 x x.property z z.property, ← hb.2.1 y y.property z z.property]
      smul_left := fun x y a => by
        change b (a • ↑x) y = star a * b x y
        rw [hb.2.1 _ (Q.smul_mem a x.property) y y.property,
          hb.2.2.2 a y y.property x x.property, star_mul',
          ← hb.2.1 x x.property y y.property] }
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ Q _ _ _ core v u
  change ‖b v u‖ * ‖b u v‖ ≤ (b v v).re * (b u u).re at h
  rw [hb.2.1 u u.property v v.property, norm_star,
    hb.1 v v.property, hb.1 u u.property, Complex.ofReal_re, Complex.ofReal_re] at h
  simpa only [pow_two] using h

omit [InnerProductSpace ℂ H] in
theorem scalar_norm_sq_le (u : FormJet H ι) : ‖scalar u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have hk : 0 ≤ kinetic u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [jetNorm (H := H) (ι := ι) u]

theorem ShiftedPairBoundStatement_holds :
    SFLean.Full.Operators.ShiftedPairBoundStatement (H := H) (ι := ι) := by
  intro D q b hq hb
  rcases hq with ⟨_, ⟨Q, rfl⟩, _, s, A, B, hA, hB, hform⟩
  let c : ℝ := s + |s| + 1
  let C : ℝ := B + |s| + 1
  have hc : 0 < c := by dsimp [c]; linarith [neg_abs_le s]
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ : 0 < 1 / A := one_div_pos.mpr hA
  have hshift (u : FormJet H ι) :
      q u + s * ‖scalar u‖ ^ 2 ≤ q u + c * ‖scalar u‖ ^ 2 := by
    have h := mul_nonneg (show 0 ≤ |s| + 1 by positivity) (sq_nonneg ‖scalar u‖)
    dsimp [c]
    nlinarith
  have hnonneg (u : FormJet H ι) (hu : u ∈ Q) :
      0 ≤ q u + c * ‖scalar u‖ ^ 2 := (hform u hu).1.trans (hshift u)
  have hlower (u : FormJet H ι) (hu : u ∈ Q) :
      (1 / A) * ‖u‖ ^ 2 ≤ q u + c * ‖scalar u‖ ^ 2 := by
    calc
      (1 / A) * ‖u‖ ^ 2 = ‖u‖ ^ 2 / A := by ring
      _ ≤ q u + s * ‖scalar u‖ ^ 2 := (div_le_iff₀ hA).2 (by
        simpa only [mul_comm] using (hform u hu).2.1)
      _ ≤ q u + c * ‖scalar u‖ ^ 2 := hshift u
  have hupper (u : FormJet H ι) (hu : u ∈ Q) :
      q u + c * ‖scalar u‖ ^ 2 ≤ C * ‖u‖ ^ 2 := by
    calc
      q u + c * ‖scalar u‖ ^ 2 =
          (q u + s * ‖scalar u‖ ^ 2) + (|s| + 1) * ‖scalar u‖ ^ 2 := by
        dsimp [c]
        ring
      _ ≤ B * ‖u‖ ^ 2 + (|s| + 1) * ‖u‖ ^ 2 :=
        add_le_add (hform u hu).2.2
          (mul_le_mul_of_nonneg_left (scalar_norm_sq_le u) (by positivity))
      _ = C * ‖u‖ ^ 2 := by dsimp [C]; ring
  refine ⟨c, C, 1 / A, hc, hC, hδ, hlower, ?_⟩
  intro u hu v hv
  have hcs := pair_norm_sq_le Q (shiftedPair_laws hb c) hnonneg ⟨v, hv⟩ ⟨u, hu⟩
  have hsq : ‖shiftedPair b c v u‖ ^ 2 ≤ (C * ‖v‖ * ‖u‖) ^ 2 := by
    calc
      ‖shiftedPair b c v u‖ ^ 2 ≤
          (q v + c * ‖scalar v‖ ^ 2) * (q u + c * ‖scalar u‖ ^ 2) := hcs
      _ ≤ (C * ‖v‖ ^ 2) * (C * ‖u‖ ^ 2) :=
        mul_le_mul (hupper v hv) (hupper u hu) (hnonneg u hu)
          (mul_nonneg hC.le (sq_nonneg ‖v‖))
      _ = (C * ‖v‖ * ‖u‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

end SFLean.Full.Operators.Fix.Reuse.OPW056
