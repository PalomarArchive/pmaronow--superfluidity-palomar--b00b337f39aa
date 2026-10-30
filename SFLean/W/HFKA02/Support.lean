module

public import SFLean.W.HFKA02.Core
public import SFLean.W.HFKA.Geometry
public import OAI.Analysis.HardSphere.Geometry.GraphLiftHeatBound

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA02

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA SFLean.Full.Operators

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def supportedSubmodule (G : Set (Euclidean ι)) : Submodule ℂ (EuclideanL2 ι) where
  carrier := {f | ∀ᵐ x ∂euclideanLaw ι, x ∉ G → f x = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (euclideanLaw ι)] with x hx using fun _ => hx
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf, hg, Lp.coeFn_add f g] with x hx hy hz
    intro h
    simp only [hz, Pi.add_apply, hx h, hy h, add_zero]
  smul_mem' := by
    intro c f hf
    filter_upwards [hf, Lp.coeFn_smul c f] with x hx hy
    intro h
    simp only [hy, Pi.smul_apply, hx h, smul_zero]

omit [DecidableEq ι] in
theorem supported_closed {G : Set (Euclidean ι)} (hG : MeasurableSet G) :
    IsClosed (supportedSubmodule G : Set (EuclideanL2 ι)) := by
  let R : EuclideanL2 ι →L[ℝ] Lp ℂ 2 ((euclideanLaw ι).restrict Gᶜ) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (by simpa using Measure.restrict_le_self)
  have hR (f : EuclideanL2 ι) : R f = 0 ↔
      ∀ᵐ x ∂euclideanLaw ι, x ∉ G → f x = 0 := by
    have hc := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top
      (show (euclideanLaw ι).restrict Gᶜ ≤ 1 • euclideanLaw ι by
        simpa using Measure.restrict_le_self) f
    change R f = 0 ↔ ∀ᵐ x ∂euclideanLaw ι, x ∈ Gᶜ → f x = 0
    rw [← ae_restrict_iff' hG.compl]
    constructor
    · intro h
      have hz := Lp.coeFn_zero ℂ 2 ((euclideanLaw ι).restrict Gᶜ)
      rw [← h] at hz
      exact hc.symm.trans hz
    · intro h
      exact Lp.ext (hc.trans (Filter.EventuallyEq.trans h (Lp.coeFn_zero ℂ 2 _).symm))
  have he : (supportedSubmodule G : Set (EuclideanL2 ι)) = {f | R f = 0} := by
    ext f
    exact (hR f).symm
  rw [he]
  exact isClosed_eq R.continuous continuous_const

theorem scalar_supported {G : Set (Euclidean ι)} (hG : IsOpen G)
    {u : Jet ι} (hu : u ∈ euclideanFormDomain ι G) :
    ∀ᵐ x ∂euclideanLaw ι, x ∉ G → scalar u x = 0 := by
  have hscalar : Continuous (scalar : Jet ι → EuclideanL2 ι) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => EuclideanL2 ι) none).continuous
  apply closure_minimal ?_ ((supported_closed hG.measurableSet).preimage hscalar) hu
  rintro _ ⟨f, _, _, hs, hf, _, rfl⟩
  filter_upwards [hf.coeFn_toLp] with x hx
  intro h
  rw [show scalar (makeJet (hf.toLp f) _) x = hf.toLp f x from rfl, hx]
  exact image_eq_zero_of_notMem_tsupport (fun hx => h (hs hx))

theorem space_supported {G : Set (Euclidean ι)} (hG : IsOpen G)
    (f : Space ι G) : ∀ᵐ x ∂euclideanLaw ι, x ∉ G → (f : EuclideanL2 ι) x = 0 := by
  have hle : Space ι G ≤ supportedSubmodule G := by
    apply Submodule.topologicalClosure_minimal _ _ (supported_closed hG.measurableSet)
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    exact scalar_supported hG hu
  exact hle f.property

def projectInput (G : Set (Euclidean ι)) : EuclideanL2 ι →L[ℂ] Space ι G :=
  (Space ι G).orthogonalProjectionOnto

theorem projectInput_norm_le (G : Set (Euclidean ι)) (f : EuclideanL2 ι) :
    ‖projectInput G f‖ ≤ ‖f‖ := (Space ι G).norm_orthogonalProjectionOnto_apply_le f

attribute [local instance] formComplete

theorem lift_of_scalar_tendsto {G : Set (Euclidean ι)} (g : EuclideanL2 ι)
    (u : ℕ → Jet ι) (hu : ∀ n, u n ∈ euclideanFormDomain ι G)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ n, ‖u n‖ ^ 2 ≤ B)
    (ht : Tendsto (fun n => scalar (u n)) atTop (𝓝 g)) :
    ∃ v ∈ euclideanFormDomain ι G, scalar v = g ∧ ‖v‖ ^ 2 ≤ B := by
  let v (n : ℕ) : formSubmodule G := ⟨u n, hu n⟩
  let J : formSubmodule G →L[ℂ] EuclideanL2 ι :=
    (Space ι G).subtypeL.comp (formEmbedding G)
  have hn (n : ℕ) : ‖v n‖ ≤ Real.sqrt B :=
    (Real.le_sqrt (norm_nonneg _) hB).mpr (hb n)
  obtain ⟨w, hw, he⟩ := OAI.HardSphere.exists_bounded_lift_of_tendsto J v hn ht
  refine ⟨w, w.property, he, ?_⟩
  calc
    ‖(w : Jet ι)‖ ^ 2 ≤ (Real.sqrt B) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hw
    _ = B := Real.sq_sqrt hB

end SFLean.Full.W.HFKA02
