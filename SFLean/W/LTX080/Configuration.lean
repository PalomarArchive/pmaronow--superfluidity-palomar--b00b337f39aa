module

public import SFLean.Full.Torus.Targets

@[expose] public section

noncomputable section
open Set
open scoped BigOperators

namespace SFLean.Full.W.LTX080

open SFLean.Full.Defs.Paths

def circleDilation (L K : Length) : AddCircle L.val ≃+ AddCircle K.val :=
  AddCircle.equivAddCircle L.val K.val L.property.ne' K.property.ne'

theorem circleDilation_norm (L K : Length) (x : AddCircle L.val) :
    ‖circleDilation L K x‖ = (K.val / L.val) * ‖x‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  change ‖AddCircle.equivAddCircle L.val K.val L.property.ne' K.property.ne'
    (x : AddCircle L.val)‖ = _
  rw [AddCircle.equivAddCircle_apply_mk]
  have hp : (K.val / L.val) * L.val = K.val := div_mul_cancel₀ _ L.property.ne'
  have h := AddCircle.norm_coe_mul L.val x (K.val / L.val)
  rw [hp, abs_of_pos (div_pos K.property L.property)] at h
  simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h

theorem circleDilation_dist (L K : Length) (x y : AddCircle L.val) :
    dist (circleDilation L K x) (circleDilation L K y) =
      (K.val / L.val) * dist x y := by
  rw [dist_eq_norm, ← map_sub, circleDilation_norm, dist_eq_norm]

theorem torusDilation_distance (L K : Length) (x y : Torus L) :
    torusDistance K (fun c => circleDilation L K (x c))
      (fun c => circleDilation L K (y c)) =
        (K.val / L.val) * torusDistance L x y := by
  unfold torusDistance
  simp_rw [circleDilation_dist, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (div_pos K.property L.property).le]

theorem configurationNonempty_transport (N : ℕ) (L K : Length) (a : ℝ)
    (h : SFLean.Full.Torus.configurationNonempty N L.val a) :
    SFLean.Full.Torus.configurationNonempty N K.val (a * (K.val / L.val)) := by
  obtain ⟨hL, X, hX⟩ := h
  refine ⟨K.property, (fun i c => circleDilation L K (X i c)), ?_⟩
  intro i j hij
  rw [torusDilation_distance]
  simpa only [mul_comm] using
    mul_lt_mul_of_pos_right (hX i j hij) (div_pos K.property L.property)

theorem ConfigurationDilationStatement_holds :
    SFLean.Full.Torus.ConfigurationDilationStatement := by
  intro N L a s _hN hL _ha hs
  constructor
  · intro h
    have ht := configurationNonempty_transport N ⟨L, hL⟩
      ⟨L / s, div_pos hL hs⟩ a h
    have he : a * ((L / s) / L) = a / s := by field_simp
    simpa only [he] using ht
  · intro h
    have ht := configurationNonempty_transport N ⟨L / s, div_pos hL hs⟩
      ⟨L, hL⟩ (a / s) h
    have he : a / s * (L / (L / s)) = a := by field_simp
    simpa only [he] using ht

end SFLean.Full.W.LTX080
