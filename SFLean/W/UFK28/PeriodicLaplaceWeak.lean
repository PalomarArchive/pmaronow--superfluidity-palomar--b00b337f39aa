module

public import SFLean.Full.Contrib.UFK.ZeroIdentification
public import SFLean.Full.Contrib.UFK28.Nodes
public import SFLean.W.HFKA06.PeriodicCore
public import SFLean.W.HFKA06.PeriodicHeat

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK28

open SFLean.Full.Contrib.BHYP
open SFLean.Full.Contrib.HFKA
open SFLean.Full.Contrib.HFKA05
open SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.UFK28
open SFLean.Full.Operators
open SFLean.Full.W.HFKA06
open SFLean.Full.W.HFKA

theorem PeriodicLaplaceWeakStatement_of_generator
    (hgen : PeriodicSmoothWeakGeneratorStatement) :
    PeriodicLaplaceWeakStatement := by
  intro ι _ _ L κ hκ G hG P hpair hP f u hu v
  let := weightedCore_complete ι L κ hκ G
  let J := formEmbedding ι L κ G
  let T : Set (weightedCore ι L κ G) :=
    {v | ∃ w ∈ periodicSmoothJets ι L G,
      (v : FormJet (PeriodicL2 ι L) ι) =
        jetScale (fun i => Real.sqrt (κ i)) w}
  let r : ι → ℝ := fun i => Real.sqrt (κ i)
  have hr : ∀ i, r i ≠ 0 := fun i => ne_of_gt (Real.sqrt_pos.mpr (hκ i))
  let e := jetScaleEquiv (H := PeriodicL2 ι L) r hr
  have hclosure : closure (jetScale r '' periodicSmoothJets ι L G) =
      (weightedCore ι L κ G : Set (FormJet (PeriodicL2 ι L) ι)) := by
    change closure (e.toHomeomorph '' periodicSmoothJets ι L G) = _
    rw [← e.toHomeomorph.image_closure]
    rfl
  have hT : Subtype.val '' T = jetScale r '' periodicSmoothJets ι L G := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases hz with ⟨w, hw, hzw⟩
      exact ⟨w, hw, hzw.symm⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨jetScale r w, ?_⟩, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, subset_closure hw, rfl⟩
  have hT_dense : Dense T := by
    apply Subtype.dense_iff.mpr
    intro z hz
    change z ∈ closure (Subtype.val '' T)
    rw [hT, hclosure]
    exact hz
  have hclosed : IsClosed {z : weightedCore ι L κ G |
      inner ℂ z u = inner ℂ (J z) f} :=
    isClosed_eq (continuous_id.inner continuous_const)
      (J.continuous.inner continuous_const)
  have hcore : T ⊆ {z : weightedCore ι L κ G |
      inner ℂ z u = inner ℂ (J z) f} := by
    intro z hz
    rcases hz with ⟨w, hw, hzw⟩
    let Lf := OAI.HardSphere.semigroupLaplace P f
    have hgenlim := hgen ι L κ hκ G hG P hpair hP z ⟨w, hw, hzw⟩ u
    have hnorm : ∀ t, 0 ≤ t → ∀ g : Operators.physicalSpace
        (periodicFormDomain ι L G), ‖P t g‖ ≤ ‖g‖ := by
      intro t ht g
      simpa only [zero_mul, Real.exp_zero, one_mul] using hP.2.2.2.2 t ht g
    have hdiff := OAI.HardSphere.semigroupLaplace_difference_tendsto_complex
      P hP.2.1 hP.2.2.1 hnorm f
    rw [hP.1, one_apply_eq_self] at hdiff
    have htime : Tendsto bufferTime atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨bufferTime_tendsto,
        Eventually.of_forall fun n => bufferTime_pos n⟩
    have hright := (tendsto_const_nhds (x := J z)).inner (𝕜 := ℂ)
      (hdiff.comp htime)
    have hleft : Tendsto (fun n : ℕ => inner ℂ
        (((bufferTime n)⁻¹ : ℂ) •
          (J z - P (bufferTime n) (J z))) Lf) atTop
        (𝓝 (inner ℂ z u - inner ℂ (J z) (J u))) := by
      simpa only [J, Lf, hu] using hgenlim
    have he (n : ℕ) :
        inner ℂ (((bufferTime n)⁻¹ : ℂ) •
          (J z - P (bufferTime n) (J z))) Lf =
        inner ℂ (J z) ((((bufferTime n)⁻¹ : ℂ) •
          (Lf - P (bufferTime n) Lf)) :
            Operators.physicalSpace (periodicFormDomain ι L G)) := by
      rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right]
      have hs : inner ℂ (P (bufferTime n) (J z)) Lf =
          inner ℂ (J z) (P (bufferTime n) Lf) :=
        (hP.2.2.2.1 (bufferTime n) (bufferTime_pos n).le).isSymmetric (J z) Lf
      rw [hs]
      simp only [map_inv₀, Complex.conj_ofReal]
    simp_rw [he] at hleft
    have hlimit : inner ℂ z u - inner ℂ (J z) (J u) =
        inner ℂ (J z) (f - Lf) := tendsto_nhds_unique hleft hright
    rw [hu] at hlimit
    change inner ℂ z u = inner ℂ (J z) f
    rw [inner_sub_right] at hlimit
    linear_combination hlimit
  have hz : inner ℂ v u = inner ℂ (J v) f :=
    hclosed.closure_subset_iff.mpr hcore (hT_dense v)
  simpa only [J] using hz

end SFLean.Full.W.UFK28
