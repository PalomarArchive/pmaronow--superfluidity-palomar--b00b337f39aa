module

public import SFLean.W.F2OP007.KilledPairing
public import SFLean.W.OPW002.ScalarTransport
public import SFLean.W.PATH013.Domains

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2OP007

open SFLean.Full.Operators
open SFLean.Full.Defs

def scalarTransport (N : ℕ) (L : Length) :
    TorusL2 N L ≃ₗᵢ[ℂ] OAI.HardSphere.ScalarL2 N L :=
  OPW002.measureEqualityL2Equiv (OPW009.torusLaw_eq N L)

theorem scalarTransport_ae (N : ℕ) (L : Length) (f : TorusL2 N L) :
    (scalarTransport N L f : Configuration N L → ℂ) =ᵐ[torusLaw N L] f :=
  OPW002.measureEqualityL2Equiv_coeFn (OPW009.torusLaw_eq N L) f

theorem scalarTransport_bosonic (N : ℕ) (L : Length) (a : ℝ)
    (f : torusSpace N L a) : OAI.HardSphere.bosonic (scalarTransport N L (f : TorusL2 N L)) := by
  have hp := OPW009.torusSpace_subset_physical
    (PATH013.DomainMeasurableStatement_holds.1 N L a).1 f.property
  intro σ
  have h := scalarTransport_ae N L (f : TorusL2 N L)
  have hc := ((OPW009.torusPermute_measurePreserving σ).quasiMeasurePreserving.ae_eq_comp h).trans
    ((hp.2 σ).trans h.symm)
  change (fun X => scalarTransport N L (f : TorusL2 N L) (fun i => X (σ i))) =ᵐ[
    torusLaw N L] (scalarTransport N L (f : TorusL2 N L)) at hc
  exact Filter.Eventually.filter_mono (show MeasureTheory.ae
      (MeasureSpace.volume : Measure (Configuration N L)) ≤ MeasureTheory.ae (torusLaw N L) by
        rw [OPW009.torusLaw_eq]) hc

theorem permuted_killedKernel_pairs (N : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) (f g : OAI.HardSphere.ScalarL2 N L)
    (hf : OAI.HardSphere.bosonic f) (σ : Equiv.Perm (Fin N)) :
    Integrable (fun z => star (g z.1) *
      ((Paths.killedKernel N L a β z.1 (torusPermute σ z.2)).toReal : ℂ) * f z.2)
        ((torusLaw N L).prod (torusLaw N L)) ∧
    (∫ z, star (g z.1) *
      ((Paths.killedKernel N L a β z.1 (torusPermute σ z.2)).toReal : ℂ) * f z.2
        ∂((torusLaw N L).prod (torusLaw N L))) =
      inner ℂ g (OAI.HardSphere.formHeat N L a β.val f) := by
  let := OPW009.torusLaw_finite N L
  let F (z : Configuration N L × Configuration N L) :=
    star (g z.1) * ((Paths.killedKernel N L a β z.1 z.2).toReal : ℂ) * f z.2
  let P (z : Configuration N L × Configuration N L) := (z.1, torusPermute σ z.2)
  have hP : MeasurePreserving P ((torusLaw N L).prod (torusLaw N L))
      ((torusLaw N L).prod (torusLaw N L)) :=
    (MeasurePreserving.id _).prod (OPW009.torusPermute_measurePreserving σ)
  obtain ⟨hi, he⟩ := killedKernel_pairs_formHeat N L a β f g
  have hfa : (fun Y => f (torusPermute σ Y)) =ᵐ[torusLaw N L] f := by
    rw [OPW009.torusLaw_eq]
    exact hf σ
  have hprod := (Measure.quasiMeasurePreserving_snd
    (μ := torusLaw N L) (ν := torusLaw N L)).ae_eq_comp hfa
  have hcongr : F ∘ P =ᵐ[(torusLaw N L).prod (torusLaw N L)]
      (fun z => star (g z.1) *
        ((Paths.killedKernel N L a β z.1 (torusPermute σ z.2)).toReal : ℂ) * f z.2) :=
    hprod.mono fun z hz => by
      change f (torusPermute σ z.2) = f z.2 at hz
      dsimp only [Function.comp_def, F, P]
      rw [hz]
  refine ⟨(hP.integrable_comp_of_integrable hi).congr hcongr, ?_⟩
  calc
    _ = ∫ z, F (P z) ∂((torusLaw N L).prod (torusLaw N L)) :=
      integral_congr_ae hcongr.symm
    _ = ∫ z, F z ∂((torusLaw N L).prod (torusLaw N L)) := by
      have hm : AEStronglyMeasurable F
          (((torusLaw N L).prod (torusLaw N L)).map P) := by
        rw [hP.map_eq]
        exact hi.aestronglyMeasurable
      exact (integral_map hP.measurable.aemeasurable hm).symm.trans
        (by rw [hP.map_eq])
    _ = _ := he.symm

theorem symmetrizedKernel_pairs_formHeat (N : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) (f g : OAI.HardSphere.ScalarL2 N L)
    (hf : OAI.HardSphere.bosonic f) :
    inner ℂ g (OAI.HardSphere.formHeat N L a β.val f) =
      ∫ z, star (g z.1) * ((Paths.symmetrizedKernel N L a β z.1 z.2).toReal : ℂ) * f z.2
        ∂((torusLaw N L).prod (torusLaw N L)) := by
  classical
  have heq (z : Configuration N L × Configuration N L) :
      star (g z.1) * ((Paths.symmetrizedKernel N L a β z.1 z.2).toReal : ℂ) * f z.2 =
        (N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), star (g z.1) *
          ((Paths.killedKernel N L a β z.1 (torusPermute σ z.2)).toReal : ℂ) * f z.2 := by
    rw [FOX011.symmetrizedKernel_toReal]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, torusPermute]
    apply Finset.sum_congr rfl
    intro σ _
    change star (g z.1) * ((N.factorial : ℂ)⁻¹ *
        ((Paths.killedKernel N L a β z.1 (fun i => z.2 (σ i))).toReal : ℂ)) * f z.2 =
      (N.factorial : ℂ)⁻¹ * (star (g z.1) *
        ((Paths.killedKernel N L a β z.1 (fun i => z.2 (σ i))).toReal : ℂ) * f z.2)
    ring
  simp_rw [heq]
  rw [integral_const_mul, integral_finset_sum _
    (fun σ _ => (permuted_killedKernel_pairs N L a β f g hf σ).1)]
  simp only [(permuted_killedKernel_pairs N L a β f g hf _).2,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)), one_mul]

end SFLean.Full.W.F2OP007
