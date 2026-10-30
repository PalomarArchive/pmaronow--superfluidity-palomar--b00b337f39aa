module

public import SFLean.W.RESID402S.KernelAction
public import SFLean.Full.Contrib.RESID4.Native

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID402S
open Thermal.Energy Contrib Contrib.CFD23 Contrib.RESID303

theorem projected_action_eq_labelled (q : SUPC.Job) (hp : parametersValid (CFD.energy q))
    (n : ℕ) (b : Bool) (W : Point → ℝ) (hW : boundedField W)
    (f : energyCarrier (projectedForm (CFD.energy q).geometry (radius (CFD.energy q)) n b))
    (X : Config (n+1)) :
    (∫ Y, projectedHalfKernel (CFD.energy q) (containerFieldKernel q) n W b X Y *
        (f : Scalar (CFD.energy q).geometry (n+1)) Y
      ∂configLaw (CFD.energy q).geometry (n+1)) =
      ∫ Y, labelledKernel q (radius (CFD.energy q)) (n+1) W ((CFD.energy q).T⁻¹/2) X Y *
        (f : Scalar (CFD.energy q).geometry (n+1)) Y
        ∂configLaw (CFD.energy q).geometry (n+1) := by
  have ht : 0 < (CFD.energy q).T⁻¹/2 := div_pos (inv_pos.mpr hp.2.2.2.1) (by norm_num)
  have hi := projected_invariant _ _ n b f.property
  cases b
  · let φ : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n+1)) :=
      Equiv.Perm.viaEmbeddingHom (Fin.succEmb n)
    have h := average_action q hp (radius (CFD.energy q)) (n+1) W hW
      ((CFD.energy q).T⁻¹/2) ht φ (f : Scalar (CFD.energy q).geometry (n+1)) hi X
    have heq : RESID304.average φ ((containerFieldKernel q).labelled
        (radius (CFD.energy q)) (n+1) W ((CFD.energy q).T⁻¹/2)) X =
        projectedHalfKernel (CFD.energy q) (containerFieldKernel q) n W false X := by
      funext Y
      dsimp only [RESID304.average, projectedHalfKernel]
      rw [Fintype.card_perm, Fintype.card_fin]
      rfl
    rw [heq] at h
    exact h
  · let φ : Equiv.Perm (Fin (n+1)) →* Equiv.Perm (Fin (n+1)) := MonoidHom.id _
    have h := average_action q hp (radius (CFD.energy q)) (n+1) W hW
      ((CFD.energy q).T⁻¹/2) ht φ (f : Scalar (CFD.energy q).geometry (n+1)) hi X
    have heq : RESID304.average φ ((containerFieldKernel q).labelled
        (radius (CFD.energy q)) (n+1) W ((CFD.energy q).T⁻¹/2)) X =
        projectedHalfKernel (CFD.energy q) (containerFieldKernel q) n W true X := by
      funext Y
      dsimp only [RESID304.average, projectedHalfKernel]
      rw [Fintype.card_perm, Fintype.card_fin]
      rfl
    rw [heq] at h
    exact h

theorem ProjectedContainerTransportStatement_holds :
    SFLean.Full.Contrib.RESID4.ProjectedContainerTransportStatement := by
  intro hfk _hcore q hp n _hn _hne b W hW
  obtain ⟨M, P, hM, hP, hact⟩ := labelled_family hfk q hp (n+1) W hW
  let D := labelledForm (CFD.energy q).geometry (radius (CFD.energy q)) (n+1)
  let E := projectedForm (CFD.energy q).geometry (radius (CFD.energy q)) n b
  have hED : E ≤ D := projected_le_labelled _ _ n b
  have hcar : energyCarrier E ≤ energyCarrier D := carrier_mono hED
  let i := carrierInclusion hcar
  have hinv (t : ℝ) (ht : 0 ≤ t) (f : energyCarrier E) :
      (P t (i f) : Scalar (CFD.energy q).geometry (n+1)) ∈ energyCarrier E := by
    by_cases ht0 : t = 0
    · rw [ht0, hP.1]
      exact f.property
    have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    apply invariant_mem_projected _ _ n b (P t (i f)).property
    have hf := projected_invariant _ _ n b f.property
    have ha := hact t ht' (i f)
    cases b
    · intro π
      exact action_invariant q hp _ (n+1) W hW t ht' (ARM.fixZero n π)
        (f : Scalar (CFD.energy q).geometry (n+1))
        (P t (i f) : Scalar (CFD.energy q).geometry (n+1)) (hf π) ha
    · intro π
      exact action_invariant q hp _ (n+1) W hW t ht' π
        (f : Scalar (CFD.energy q).geometry (n+1))
        (P t (i f) : Scalar (CFD.energy q).geometry (n+1)) (hf π) ha
  obtain ⟨Q, hQ, hQa⟩ := family_restrict D E hED hcar W P M hP hinv
    (projected_scalar_lift _ _ n b)
  refine ⟨M, Q, hM, hQ, ?_⟩
  intro _hrow f
  have ht : 0 < (CFD.energy q).T⁻¹/2 := div_pos (inv_pos.mpr hp.2.2.2.1) (by norm_num)
  have he : (Q ((CFD.energy q).T⁻¹/2) f : Scalar (CFD.energy q).geometry (n+1)) =
      (P ((CFD.energy q).T⁻¹/2) (i f) : Scalar (CFD.energy q).geometry (n+1)) :=
    congrArg Subtype.val (hQa _ ht.le f)
  rw [he]
  filter_upwards [hact _ ht (i f)] with X hX
  exact hX.trans (projected_action_eq_labelled q hp n b W hW f X).symm

end SFLean.Full.W.RESID402S
