module

public import SFLean.Full.Operators.Easy
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.OPW010
open SFLean.Full.Operators

def permutation {N : ℕ} (σ : Equiv.Perm (Fin N)) : Ambient N ≃ₗᵢ[ℝ] Ambient N :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodCongr σ.symm (Equiv.refl (Fin 3)))

theorem permutation_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (X : Ambient N) :
    permutation σ X = ambientPermute σ X := rfl

theorem permutation_preserves {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (ambientPermute σ) (ambientLaw N) (ambientLaw N) := by
  have he : ambientPermute σ = (permutation σ : Ambient N → Ambient N) :=
    funext fun X => (permutation_apply σ X).symm
  rw [he]
  simpa only [ambientLaw, OrthonormalBasis.addHaar_eq_volume] using
    (permutation σ).measurePreserving

def permutationPullback {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    ContainerL2 N →L[ℂ] ContainerL2 N :=
  (Lp.compMeasurePreservingₗᵢ ℂ (ambientPermute σ) (permutation_preserves σ)).toContinuousLinearMap

theorem coeFn_permutationPullback {N : ℕ} (σ : Equiv.Perm (Fin N)) (f : ContainerL2 N) :
    permutationPullback σ f =ᵐ[ambientLaw N] fun X => f (ambientPermute σ X) :=
  Lp.coeFn_compMeasurePreserving f (permutation_preserves σ)

theorem fixed_permutation_iff {N : ℕ} (σ : Equiv.Perm (Fin N)) (f : ContainerL2 N) :
    permutationPullback σ f = f ↔
      (fun X => f (ambientPermute σ X)) =ᵐ[ambientLaw N] f := by
  constructor
  · intro h
    have hc := coeFn_permutationPullback σ f
    rw [h] at hc
    exact hc.symm
  · intro h
    exact Lp.ext ((coeFn_permutationPullback σ f).trans h)

def physicalSubmodule (N : ℕ) (U : Set R3) (a : ℝ) : Submodule ℂ (ContainerL2 N) where
  carrier := containerPhysical N U a
  zero_mem' := by
    constructor
    · filter_upwards [Lp.coeFn_zero ℂ 2 (ambientLaw N)] with X hX using fun _ => hX
    · intro σ
      exact (fixed_permutation_iff σ 0).mp (map_zero _)
  add_mem' := by
    rintro f g ⟨hf, hfs⟩ ⟨hg, hgs⟩
    constructor
    · filter_upwards [hf, hg, Lp.coeFn_add f g] with X hX hY hZ
      intro h
      simp only [hZ, Pi.add_apply, hX h, hY h, add_zero]
    · intro σ
      apply (fixed_permutation_iff σ (f + g)).mp
      rw [map_add, (fixed_permutation_iff σ f).mpr (hfs σ),
        (fixed_permutation_iff σ g).mpr (hgs σ)]
  smul_mem' := by
    rintro c f ⟨hf, hfs⟩
    constructor
    · filter_upwards [hf, Lp.coeFn_smul c f] with X hX hY
      intro h
      simp only [hY, Pi.smul_apply, hX h, smul_zero]
    · intro σ
      apply (fixed_permutation_iff σ (c • f)).mp
      rw [map_smul, (fixed_permutation_iff σ f).mpr (hfs σ)]

theorem physical_closed (N : ℕ) (U : Set R3) (a : ℝ)
    (hD : MeasurableSet (containerAllowed N U a)) :
    IsClosed (containerPhysical N U a) := by
  let R : ContainerL2 N →L[ℝ] Lp ℂ 2 ((ambientLaw N).restrict (containerAllowed N U a)ᶜ) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (by simpa using Measure.restrict_le_self)
  have hR (f : ContainerL2 N) : R f = 0 ↔
      ∀ᵐ X ∂ambientLaw N, X ∉ containerAllowed N U a → f X = 0 := by
    have hc := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top
      (show (ambientLaw N).restrict (containerAllowed N U a)ᶜ ≤ 1 • ambientLaw N by
        simpa using Measure.restrict_le_self) f
    change R f = 0 ↔ ∀ᵐ X ∂ambientLaw N, X ∈ (containerAllowed N U a)ᶜ → f X = 0
    rw [← ae_restrict_iff' hD.compl]
    constructor
    · intro h
      have hz := Lp.coeFn_zero ℂ 2 ((ambientLaw N).restrict (containerAllowed N U a)ᶜ)
      rw [← h] at hz
      exact hc.symm.trans hz
    · intro h
      exact Lp.ext (hc.trans (Filter.EventuallyEq.trans h (Lp.coeFn_zero ℂ 2 _).symm))
  have heq : containerPhysical N U a =
      {f | R f = 0} ∩ ⋂ σ : Equiv.Perm (Fin N), {f | permutationPullback σ f = f} := by
    ext f
    simp only [containerPhysical, mem_ofPred_eq, mem_inter_iff, mem_iInter, hR,
      fixed_permutation_iff]
  rw [heq]
  exact (isClosed_eq R.continuous continuous_const).inter
    (isClosed_iInter fun σ => isClosed_eq (permutationPullback σ).continuous continuous_id)

theorem smooth_scalar_physical {N : ℕ} {U : Set R3} {a : ℝ} {u : ContainerJet N}
    (hu : u ∈ containerSmoothJets N U a) : scalar u ∈ containerPhysical N U a := by
  rcases hu with ⟨f, _, _, hs, hsym, hf, hg, rfl⟩
  change hf.toLp f ∈ containerPhysical N U a
  constructor
  · filter_upwards [hf.coeFn_toLp] with X hX
    intro h
    rw [hX]
    exact image_eq_zero_of_notMem_tsupport (fun hX => h (hs hX))
  · intro σ
    have hp := (permutation_preserves σ).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp
    filter_upwards [hp, hf.coeFn_toLp] with X hX hY
    exact hX.trans ((hsym σ X).trans hY.symm)

theorem carrier_subset_physical (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U) :
    (containerSpace N U a : Set (ContainerL2 N)) ⊆ containerPhysical N U a := by
  have hclosed := physical_closed N U a ((containerGeometry N U a hU).1.measurableSet)
  change containerSpace N U a ≤ physicalSubmodule N U a
  apply Submodule.topologicalClosure_minimal _ _ hclosed
  apply Submodule.span_le.mpr
  rintro f ⟨u, hu, rfl⟩
  have hscalar : Continuous (scalar : ContainerJet N → ContainerL2 N) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => ContainerL2 N) none).continuous
  exact (closure_minimal (fun u hu => smooth_scalar_physical hu)
    (hclosed.preimage hscalar)) hu

end SFLean.Full.W.OPW010
