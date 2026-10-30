module

public import SFLean.W.CC01.CFK.LaplaceBounds
public import SFLean.Full.Contrib.CC01.CFK.CoreLeaves

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology

namespace SFLean.Full.W.CC01.CFK

open SFLean.Full.Contrib.CC01.CFK

theorem laplace_pairing_of_scalar_generator (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (v f : containerSpace N U a) (c : ℂ)
    (hgen : Tendsto (fun n : ℕ => inner ℂ
      ((((1 / ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) •
        (v - transition N U a hU hb (1 / ((n : ℝ) + 1)) v))
      (OAI.HardSphere.semigroupLaplace (transition N U a hU hb) f)) atTop (𝓝 c)) :
    let L := OAI.HardSphere.semigroupLaplace (transition N U a hU hb) f
    c = inner ℂ v (f - L) := by
  let L := OAI.HardSphere.semigroupLaplace (transition N U a hU hb) f
  have hleft := hgen
  change Tendsto (fun n : ℕ => inner ℂ
    ((((1 / ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) •
      (v - transition N U a hU hb (1 / ((n : ℝ) + 1)) v)) L) atTop (𝓝 c) at hleft
  have hright := (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ)
    ((laplace_difference_tendsto N hN U a hU hb ha hne f).comp
      OAI.HardSphere.positiveTimeSeq_tendsto)
  have he (n : ℕ) :
      inner ℂ ((((1 / ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) •
        (v - transition N U a hU hb (1 / ((n : ℝ) + 1)) v)) L =
      inner ℂ v ((((1 / ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) •
        (L - transition N U a hU hb (1 / ((n : ℝ) + 1)) L)) := by
    rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right]
    have hs : inner ℂ (transition N U a hU hb (1 / ((n : ℝ) + 1)) v) L =
        inner ℂ v (transition N U a hU hb (1 / ((n : ℝ) + 1)) L) :=
      (transition_selfAdjoint N U a hU hb _).isSymmetric v L
    rw [hs]
    simp only [Complex.conj_ofReal]
  simp_rw [he] at hleft
  simp only [Complex.ofReal_inv] at hleft
  exact tendsto_nhds_unique hleft hright

theorem laplace_pairing_of_generator (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (v w f : containerSpace N U a)
    (hgen : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) •
      (v - transition N U a hU hb (1 / ((n : ℝ) + 1)) v)) atTop (𝓝 w)) :
    let L := OAI.HardSphere.semigroupLaplace (transition N U a hU hb) f
    inner ℂ w L = inner ℂ v (f - L) :=
  laplace_pairing_of_scalar_generator N hN U a hU hb ha hne v f _
    (hgen.inner (𝕜 := ℂ) tendsto_const_nhds)

theorem smoothWeakGenerator_of_smoothGenerator (hgen : ContainerSmoothGeneratorStatement) :
    ContainerSmoothWeakGeneratorStatement := by
  intro N hN U a hU hb ha hne v hv u
  obtain ⟨w, hw, hlim⟩ := hgen N hN U a hU hb ha hne v hv
  rw [hw u]
  exact hlim.inner (𝕜 := ℂ) tendsto_const_nhds

theorem smooth_form_dense (N : ℕ) (U : Set R3) (a : ℝ) :
    Dense {v : formSubmodule N U a | (v : ContainerJet N) ∈ containerSmoothJets N U a} := by
  let Q := formSubmodule N U a
  let T : Set Q := {v | (v : ContainerJet N) ∈ containerSmoothJets N U a}
  have he : Subtype.val '' T = containerSmoothJets N U a := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hx
      refine ⟨⟨x, ?_⟩, hx, rfl⟩
      change x ∈ (formSubmodule N U a : Set (ContainerJet N))
      rw [formSubmodule_eq]
      exact subset_closure hx
  apply Subtype.dense_iff.mpr
  intro v hv
  have hv' : v ∈ closure (containerSmoothJets N U a) := by
    change v ∈ containerFormDomain N U a
    rw [← formSubmodule_eq]
    exact hv
  exact (congrArg (fun A : Set (ContainerJet N) => v ∈ closure A) he).mpr hv'

theorem laplace_variational_of_lift (hgen : ContainerSmoothWeakGeneratorStatement)
    (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (f : containerSpace N U a)
    (u : formSubmodule N U a)
    (hu : formEmbedding N U a u = OAI.HardSphere.semigroupLaplace (transition N U a hU hb) f) :
    ∀ v : formSubmodule N U a,
      kineticPair (v : ContainerJet N) (u : ContainerJet N) +
        inner ℂ (scalar (v : ContainerJet N)) (scalar (u : ContainerJet N)) =
          inner ℂ (scalar (v : ContainerJet N)) (f : ContainerL2 N) := by
  let Q := formSubmodule N U a
  let J := formEmbedding N U a
  let T : Set Q := {v | (v : ContainerJet N) ∈ containerSmoothJets N U a}
  have hd : Dense T := smooth_form_dense N U a
  have hclosed : IsClosed {v : Q | inner ℂ v u = inner ℂ (J v) f} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hcore : T ⊆ {v : Q | inner ℂ v u = inner ℂ (J v) f} := by
    intro v hv
    have hlim := hgen N hN U a hU hb ha hne v hv u
    rw [hu] at hlim
    have hp := laplace_pairing_of_scalar_generator N hN U a hU hb ha hne (J v) f _ hlim
    dsimp only at hp
    rw [inner_sub_right, ← hu] at hp
    change inner ℂ v u = inner ℂ (J v) f
    rw [form_inner]
    change inner ℂ (J v) (J u) + kineticPair (v : ContainerJet N) (u : ContainerJet N) =
      inner ℂ (J v) f
    linear_combination hp
  intro v
  have hv : inner ℂ v u = inner ℂ (J v) f :=
    hclosed.closure_subset_iff.mpr hcore (hd v)
  rw [form_inner] at hv
  exact (add_comm _ _).trans hv

theorem laplaceWeak_of_lift_and_weakGenerator
    (hlift : ContainerLaplaceLiftStatement) (hgen : ContainerSmoothWeakGeneratorStatement) :
    ContainerLaplaceWeakStatement := by
  intro N hN U a hU hb ha hne f
  obtain ⟨u, hu⟩ := hlift N hN U a hU hb ha hne f
  exact ⟨u, hu, laplace_variational_of_lift hgen N hN U a hU hb ha hne f u hu⟩

theorem laplaceWeak_of_lift_and_smoothGenerator
    (hlift : ContainerLaplaceLiftStatement) (hgen : ContainerSmoothGeneratorStatement) :
    ContainerLaplaceWeakStatement :=
  laplaceWeak_of_lift_and_weakGenerator hlift (smoothWeakGenerator_of_smoothGenerator hgen)

end SFLean.Full.W.CC01.CFK
