module

public import SFLean.Full.Contrib.AMM.TraceLeaves
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

noncomputable section
open Classical
open scoped BigOperators ENNReal

namespace SFLean.Full.W.AMM29

def colorCount {I C : Type*} [Fintype I] (f : I → C) (c : C) : ℕ :=
  Fintype.card {i // f i = c}

def labelEquiv {I C : Type*} (f g : I → C) :
    {p : Equiv.Perm I // ∀ i, g (p i) = f i} ≃
      (∀ c, {i // f i = c} ≃ {i // g i = c}) where
  toFun p c :=
    { toFun := fun i => ⟨p.val i, (p.property i).trans i.property⟩
      invFun := fun j => ⟨p.val.symm j, by rw [← p.property, p.val.apply_symm_apply]; exact j.property⟩
      left_inv := fun i => Subtype.ext (p.val.symm_apply_apply i)
      right_inv := fun j => Subtype.ext (p.val.apply_symm_apply j) }
  invFun e := ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rfl
  right_inv e := by
    funext c
    apply Equiv.ext
    intro i
    apply Subtype.ext
    change ((e (f i.val)) ⟨i.val, rfl⟩).val = (e c i).val
    rcases i with ⟨i, hi⟩
    dsimp at hi ⊢
    subst c
    rfl

theorem exists_relabel {I C : Type*} [Fintype I] (f g : I → C)
    (h : ∀ c, colorCount f c = colorCount g c) :
    ∃ p : Equiv.Perm I, ∀ i, g (p i) = f i := by
  let e c := Fintype.equivOfCardEq (h c)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

theorem colorCount_comp {I C : Type*} [Fintype I] (f : I → C)
    (p : Equiv.Perm I) (c : C) : colorCount (fun i => f (p i)) c = colorCount f c := by
  exact Fintype.card_congr
    { toFun := fun i => ⟨p i, i.property⟩
      invFun := fun i => ⟨p.symm i, by simpa using i.property⟩
      left_inv := fun i => Subtype.ext (p.symm_apply_apply i)
      right_inv := fun i => Subtype.ext (p.apply_symm_apply i) }

theorem labelEquiv_card {I C : Type*} [Fintype I] [Fintype C] (f g : I → C)
    (h : ∀ c, colorCount f c = colorCount g c) :
    Fintype.card {p : Equiv.Perm I // ∀ i, g (p i) = f i} =
      ∏ c, (colorCount f c).factorial := by
  rw [Fintype.card_congr (labelEquiv f g), Fintype.card_pi]
  exact Finset.prod_congr rfl fun c _ => Fintype.card_equiv (Fintype.equivOfCardEq (h c))

theorem count_class {I C : Type*} [Fintype I] [Fintype C] (g : I → C) :
    Fintype.card {f : I → C // ∀ c, colorCount f c = colorCount g c} *
        (∏ c, (colorCount g c).factorial) = (Fintype.card I).factorial := by
  let O := {f : I → C // ∀ c, colorCount f c = colorCount g c}
  let F (p : Equiv.Perm I) : O := ⟨fun i => g (p i), colorCount_comp g p⟩
  have hf (f : O) : Fintype.card {p // F p = f} =
      ∏ c, (colorCount g c).factorial := by
    let e : {p // F p = f} ≃ {p : Equiv.Perm I // ∀ i, g (p i) = f.val i} :=
      Equiv.subtypeEquivRight (fun p => by
        rw [Subtype.ext_iff]
        exact funext_iff)
    rw [Fintype.card_congr e, labelEquiv_card f.val g f.property]
    simp only [f.property]
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv F)
  rw [Fintype.card_sigma] at h
  simp only [hf, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_perm] at h
  exact h

theorem colorCount_sum {I C : Type*} [Fintype I] [Fintype C] (f : I → C) :
    ∑ c, colorCount f c = Fintype.card I := by
  simpa only [Fintype.card_sigma, colorCount] using Fintype.card_congr (Equiv.sigmaFiberEquiv f)

theorem colorCount_le {I C : Type*} [Fintype I] (f : I → C) (c : C) :
    colorCount f c ≤ Fintype.card I := Fintype.card_subtype_le _

def occupationVector {N C : ℕ} (f : Fin N → Option (Fin C)) : Fin C → Fin (N+1) :=
  fun c => ⟨colorCount f (some c), Nat.lt_succ_of_le (by simpa using colorCount_le f (some c))⟩

theorem colorCount_none {N C : ℕ} (f : Fin N → Option (Fin C)) :
    colorCount f none + ∑ c, colorCount f (some c) = N := by
  simpa only [Fintype.sum_option, Fintype.card_fin] using colorCount_sum f

theorem occupationVector_total {N C : ℕ} (f : Fin N → Option (Fin C)) :
    ∑ c, (occupationVector f c).val ≤ N := by
  have := colorCount_none f
  change (∑ c, colorCount f (some c)) ≤ N
  omega

theorem counts_eq_iff {N C : ℕ} (f g : Fin N → Option (Fin C)) :
    (∀ c, colorCount f c = colorCount g c) ↔ occupationVector f = occupationVector g := by
  constructor
  · intro h
    funext c
    exact Fin.ext (h (some c))
  · intro h c
    cases c with
    | none =>
      have hf := colorCount_none f
      have hg := colorCount_none g
      have hs : (∑ c, colorCount f (some c)) = ∑ c, colorCount g (some c) :=
        Finset.sum_congr rfl fun c _ => congrArg Fin.val (congrFun h c)
      omega
    | some c => exact congrArg Fin.val (congrFun h c)

theorem occupation_class_card {N C : ℕ} (g : Fin N → Option (Fin C)) :
    Fintype.card {f : Fin N → Option (Fin C) // occupationVector f = occupationVector g} *
        ((N-∑ c, (occupationVector g c).val).factorial *
          ∏ c, (occupationVector g c).val.factorial) = N.factorial := by
  have hc : colorCount g none = N - ∑ c, colorCount g (some c) := by
    have := colorCount_none g
    omega
  have he : Fintype.card {f : Fin N → Option (Fin C) // ∀ c, colorCount f c = colorCount g c} =
      Fintype.card {f : Fin N → Option (Fin C) // occupationVector f = occupationVector g} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun f => counts_eq_iff f g))
  have h := count_class g
  simp only [Fintype.card_eq_nat_card] at he h ⊢
  rw [he, Nat.card_fin, Fintype.prod_option, hc] at h
  exact h

end SFLean.Full.W.AMM29
