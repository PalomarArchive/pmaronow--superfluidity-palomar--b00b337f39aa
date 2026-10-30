module

public import SFLean.W.NIX021.HalfKernel
public import SFLean.W.F2OP007.SymmetricPairing
public import SFLean.W.FOX011.KernelBounds

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.OldLabel
open SFLean.Full.Operators SFLean.Full.Normal SFLean.Full.Defs

theorem oldKernelAverage_ne_top (n : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) (X Y : Configuration (n + 1) L) :
    NIX021.oldKernelAverage n L a β X Y ≠ ⊤ := by
  apply ENNReal.mul_ne_top
  · simp [Nat.factorial_ne_zero]
  · exact ENNReal.sum_ne_top.mpr fun σ _ => FOX011.killedKernel_ne_top _ _ _ _ _ _

theorem oldKernelAverage_toReal (n : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) (X Y : Configuration (n + 1) L) :
    (NIX021.oldKernelAverage n L a β X Y).toReal =
      (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
        (Paths.killedKernel (n + 1) L a β X (oldPermute σ Y)).toReal := by
  rw [NIX021.oldKernelAverage, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun σ _ => FOX011.killedKernel_ne_top _ _ _ _ _ _)]

theorem oldPermuted_killedKernel_pairs (n : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) (f g : OAI.HardSphere.ScalarL2 (n + 1) L)
    (hf : ∀ σ : Equiv.Perm (Fin n),
      (fun Y => f (oldPermute σ Y)) =ᵐ[torusLaw (n + 1) L] f)
    (σ : Equiv.Perm (Fin n)) :
    Integrable (fun z => star (g z.1) *
      ((Paths.killedKernel (n + 1) L a β z.1 (oldPermute σ z.2)).toReal : ℂ) * f z.2)
      ((torusLaw (n + 1) L).prod (torusLaw (n + 1) L)) ∧
    (∫ z, star (g z.1) *
      ((Paths.killedKernel (n + 1) L a β z.1 (oldPermute σ z.2)).toReal : ℂ) * f z.2
      ∂((torusLaw (n + 1) L).prod (torusLaw (n + 1) L))) =
      inner ℂ g (OAI.HardSphere.formHeat (n + 1) L a β.val f) := by
  letI := OPW009.torusLaw_finite (n + 1) L
  letI : SigmaFinite (torusLaw (n + 1) L) := IsFiniteMeasure.toSigmaFinite _
  letI : SFinite (torusLaw (n + 1) L) := inferInstance
  let F (z : Configuration (n + 1) L × Configuration (n + 1) L) :=
    star (g z.1) * ((Paths.killedKernel (n + 1) L a β z.1 z.2).toReal : ℂ) * f z.2
  let P (z : Configuration (n + 1) L × Configuration (n + 1) L) :=
    (z.1, oldPermute σ z.2)
  have hP : MeasurePreserving P ((torusLaw (n + 1) L).prod (torusLaw (n + 1) L))
      ((torusLaw (n + 1) L).prod (torusLaw (n + 1) L)) :=
    (MeasurePreserving.id _).prod (NIX021.oldPermute_measurePreserving σ)
  obtain ⟨hi, he⟩ := F2OP007.killedKernel_pairs_formHeat (n + 1) L a β f g
  have hprod := (Measure.quasiMeasurePreserving_snd
    (μ := torusLaw (n + 1) L) (ν := torusLaw (n + 1) L)).ae_eq_comp (hf σ)
  have hc : F ∘ P =ᵐ[(torusLaw (n + 1) L).prod (torusLaw (n + 1) L)]
      (fun z => star (g z.1) *
        ((Paths.killedKernel (n + 1) L a β z.1 (oldPermute σ z.2)).toReal : ℂ) * f z.2) :=
    hprod.mono fun z hz => by
      change f (oldPermute σ z.2) = f z.2 at hz
      dsimp only [Function.comp_def, F, P]
      rw [hz]
  refine ⟨(hP.integrable_comp_of_integrable hi).congr hc, ?_⟩
  calc
    _ = ∫ z, F (P z) ∂((torusLaw (n + 1) L).prod (torusLaw (n + 1) L)) :=
      integral_congr_ae hc.symm
    _ = ∫ z, F z ∂((torusLaw (n + 1) L).prod (torusLaw (n + 1) L)) := by
      have hm : AEStronglyMeasurable F
          (((torusLaw (n + 1) L).prod (torusLaw (n + 1) L)).map P) := by
        rw [hP.map_eq]
        exact hi.aestronglyMeasurable
      exact (integral_map hP.measurable.aemeasurable hm).symm.trans
        (by rw [hP.map_eq])
    _ = _ := he.symm

theorem oldKernelAverage_pairs_formHeat (n : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) (f g : OAI.HardSphere.ScalarL2 (n + 1) L)
    (hf : ∀ σ : Equiv.Perm (Fin n),
      (fun Y => f (oldPermute σ Y)) =ᵐ[torusLaw (n + 1) L] f) :
    Integrable (fun z => star (g z.1) *
      ((NIX021.oldKernelAverage n L a β z.1 z.2).toReal : ℂ) * f z.2)
      ((torusLaw (n + 1) L).prod (torusLaw (n + 1) L)) ∧
    inner ℂ g (OAI.HardSphere.formHeat (n + 1) L a β.val f) =
      ∫ z, star (g z.1) *
        ((NIX021.oldKernelAverage n L a β z.1 z.2).toReal : ℂ) * f z.2
        ∂((torusLaw (n + 1) L).prod (torusLaw (n + 1) L)) := by
  classical
  have heq (z : Configuration (n + 1) L × Configuration (n + 1) L) :
      star (g z.1) * ((NIX021.oldKernelAverage n L a β z.1 z.2).toReal : ℂ) * f z.2 =
        (n.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), star (g z.1) *
          ((Paths.killedKernel (n + 1) L a β z.1 (oldPermute σ z.2)).toReal : ℂ) * f z.2 := by
    rw [oldKernelAverage_toReal]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    ring
  simp_rw [heq]
  refine ⟨?_, ?_⟩
  · exact (integrable_finsetSum _ (fun σ _ =>
      (oldPermuted_killedKernel_pairs n L a β f g hf σ).1)).const_mul _
  · rw [integral_const_mul, integral_finsetSum _ (fun σ _ =>
      (oldPermuted_killedKernel_pairs n L a β f g hf σ).1)]
    simp only [(oldPermuted_killedKernel_pairs n L a β f g hf _).2,
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

theorem distinguished_scalarTransport_invariant (n : ℕ) (L : Length) (a : ℝ)
    (f : physicalSpace (distinguishedDomain n L a)) (σ : Equiv.Perm (Fin n)) :
    (fun X => F2OP007.scalarTransport (n + 1) L (f : TorusL2 (n + 1) L)
      (oldPermute σ X)) =ᵐ[torusLaw (n + 1) L]
      F2OP007.scalarTransport (n + 1) L (f : TorusL2 (n + 1) L) := by
  have h := F2OP007.scalarTransport_ae (n + 1) L (f : TorusL2 (n + 1) L)
  have hi := (NIX021.oldProjection_fixed_ae (f : TorusL2 (n + 1) L)).mp
    (NIX021.physicalSpace_oldProjection f.property) σ
  exact ((NIX021.oldPermute_measurePreserving σ).quasiMeasurePreserving.ae_eq_comp h).trans
    (hi.trans h.symm)

end SFLean.Full.W.CC01.OldLabel
