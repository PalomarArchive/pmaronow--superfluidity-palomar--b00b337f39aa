module

public import SFLean.Full.Contrib.RESID323.Tensor
public import SFLean.W.RESID14.Tensor

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID323
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID219
open SFLean.Full.Contrib.RESID323

theorem tensorConfig_inner (g : Geometry) (n k : ℕ)
    (u w : Scalar g n) (v z : Scalar g k) :
    inner ℂ (THW079.tensorConfig g n k v u) (THW079.tensorConfig g n k z w) =
      inner ℂ u w * inner ℂ v z := by
  let := THW079.configLaw_sigmaFinite g n
  let := THW079.configLaw_sigmaFinite g k
  change inner ℂ
    ((Lp.compMeasurePreservingₗᵢ ℂ _ (THW079.splitConfig_preserving g n k))
      (RESID14.tensorVector u v))
    ((Lp.compMeasurePreservingₗᵢ ℂ _ (THW079.splitConfig_preserving g n k))
      (RESID14.tensorVector w z)) = _
  rw [LinearIsometry.inner_map_map, RESID14.tensorVector_inner]

theorem productJet_scalar {g : Geometry} (v : ℕ → Jet g 1)
    (n : ℕ) (m : ProductIndex (n + 1)) :
    (productJet v n m).1 = productScalar (fun k => (v k).1) n m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change THW079.tensorConfig g (n + 1) 1 _ (productJet v n (Fin.init m)).1 = _
    rw [ih]
    rfl

theorem productScalar_orthonormal {g : Geometry} (e : ℕ → Scalar g 1)
    (he : Orthonormal ℂ e) (n : ℕ) : Orthonormal ℂ (productScalar e n) := by
  classical
  induction n with
  | zero =>
    apply he.comp (fun m : ProductIndex 1 => m 0)
    intro m k h
    funext i
    simpa only [Subsingleton.elim i (0 : Fin 1)] using h
  | succ n ih =>
    rw [orthonormal_iff_ite]
    intro m k
    change inner ℂ (THW079.tensorConfig g (n + 1) 1 _ _)
      (THW079.tensorConfig g (n + 1) 1 _ _) = _
    rw [tensorConfig_inner, orthonormal_iff_ite.mp ih, orthonormal_iff_ite.mp he]
    have hmk : m = k ↔ Fin.init m = Fin.init k ∧
        m (Fin.last (n + 1)) = k (Fin.last (n + 1)) := by
      constructor
      · intro h; subst k; exact ⟨rfl, rfl⟩
      · rintro ⟨hp, hl⟩
        rw [← Fin.snoc_init_self m, ← Fin.snoc_init_self k, hp, hl]
    by_cases hp : Fin.init m = Fin.init k <;>
      by_cases hl : m (Fin.last (n + 1)) = k (Fin.last (n + 1)) <;>
        simp [hp, hl, hmk]

end SFLean.Full.W.RESID323
