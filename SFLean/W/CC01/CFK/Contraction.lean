module

public import SFLean.W.CC01.CFK.Bounds
public import SFLean.W.CC01.CFK.Semigroup

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open SFLean.Full.Defs SFLean.Full.Operators
open scoped Topology

namespace SFLean.Full.W.CC01.CFK

section General

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem semigroup_nat_time (K : ℝ → F →L[ℂ] F) (hzero : K 0 = 1)
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → K (s + t) = (K s).comp (K t))
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : K ((n : ℝ) * t) = (K t) ^ n := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, hzero, pow_zero]
  | succ n ih =>
    calc
      _ = K ((n : ℝ) * t + t) := by congr 1; push_cast; ring
      _ = (K ((n : ℝ) * t)).comp (K t) := hadd _ _ (mul_nonneg (Nat.cast_nonneg _) ht) ht
      _ = (K t) ^ n * K t := by rw [ih]; rfl
      _ = _ := (pow_succ _ _).symm

/-- Symmetry and bounded positive-time tails force a semigroup to contract. -/
theorem semigroup_norm_le_one_of_tailBound (K : ℝ → F →L[ℂ] F) (hzero : K 0 = 1)
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → K (s + t) = (K s).comp (K t))
    (hself : ∀ t, IsSelfAdjoint (K t))
    (hbound : ∀ t, 0 < t → ∃ C : ℝ, ∀ s, t ≤ s → ‖K s‖ ≤ C)
    (t : ℝ) (ht : 0 < t) : ‖K t‖ ≤ 1 := by
  by_contra h
  have hgt : 1 < ‖K t‖ := lt_of_not_ge h
  obtain ⟨C, hC⟩ := hbound t ht
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hgt
  have hn2 : n ≤ 2 ^ n := Nat.le_of_lt n.lt_two_pow_self
  have hp : ‖K t‖ ^ n ≤ ‖K t‖ ^ (2 ^ n) := pow_le_pow_right₀ hgt.le hn2
  have htime : t ≤ (((2 ^ n : ℕ) : ℝ) * t) := by
    have hone : (1 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    nlinarith
  have hb := hC _ htime
  rw [semigroup_nat_time K hzero hadd t ht.le (2 ^ n), (hself t).norm_pow_two_pow n] at hb
  exact (not_lt_of_ge hb) (hn.trans_le hp)

end General

theorem transition_norm_le_one (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : ℝ) (ht : 0 < t) :
    ‖transition N U a hU hb t‖ ≤ 1 := by
  apply semigroup_norm_le_one_of_tailBound (transition N U a hU hb)
    (transition_zero N U a hU hb) (transition_add N U a hU hb)
    (transition_selfAdjoint N U a hU hb) _ t ht
  intro s hs
  refine ⟨(Paths.endpointWeight N ⟨s, hs⟩ 0 0).toReal *
    (1 + (ambientLaw N).real (containerAllowed N U a)) ^ 2, ?_⟩
  intro u hsu
  exact (transition_norm_bound N U a hU hb u (hs.trans_le hsu)).trans
    (mul_le_mul_of_nonneg_right (gaussian_bound_antitone N s u hs hsu) (sq_nonneg _))

theorem transition_contraction (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : ℝ) (ht : 0 ≤ t) (f : containerSpace N U a) :
    ‖transition N U a hU hb t f‖ ≤ ‖f‖ := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · rw [transition_zero]
    rfl
  exact ((transition N U a hU hb t).le_opNorm f).trans
    (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right
      (transition_norm_le_one N U a hU hb t ht) (norm_nonneg f)))

end SFLean.Full.W.CC01.CFK
