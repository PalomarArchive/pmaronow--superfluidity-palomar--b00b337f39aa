module

public import SFLean.Full.Thermal.Energy.Foundations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Topology

namespace SFLean.Full.W.THW020
open SFLean.Full.Thermal.Energy

theorem derivative_add {j : ℕ} {f h : Config j → ℂ}
    (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) (p : Direction j) :
    derivative j (f + h) p = derivative j f p + derivative j h p := by
  funext X
  simp only [derivative, fderiv_add (hf X) (hh X), add_apply, Pi.add_apply]

theorem derivative_smul {j : ℕ} {f : Config j → ℂ}
    (hf : Differentiable ℝ f) (c : ℂ) (p : Direction j) :
    derivative j (c • f) p = c • derivative j f p := by
  funext X
  simp only [derivative, fderiv_const_smul (hf X) c,
    ContinuousLinearMap.smul_apply, Pi.smul_apply]

theorem smoothCore_zero (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point) (b : Bool) :
    (0 : Jet g j) ∈ smoothCore g r j O b := by
  have hz : ∀ p, derivative j (0 : Config j → ℂ) p = 0 := by
    intro p
    funext X
    change fderiv ℝ (0 : Config j → ℂ) X _ = 0
    rw [fderiv_zero]
    rfl
  have hdz : ∀ p, MemLp (derivative j (0 : Config j → ℂ) p) 2 (configLaw g j) := by
    intro p
    rw [hz p]
    exact MemLp.zero
  refine ⟨0, contDiff_const, ?_, ?_, ?_, ?_, MemLp.zero, hdz, ?_⟩
  · cases g <;> simp [periodic]
  · cases g with
    | torus L => trivial
    | container U => exact HasCompactSupport.zero
  · simp
  · intro _ π X
    rfl
  · apply Prod.ext
    · rfl
    · funext p
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (hdz p),
        Lp.coeFn_zero ℂ 2 (configLaw g j)] with X hX h0
      change (0 : Scalar g j) X = (hdz p).toLp _ X
      rw [h0, hX, hz p]

theorem smoothCore_add {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point} {b : Bool}
    {u v : Jet g j} (hu : u ∈ smoothCore g r j O b)
    (hv : v ∈ smoothCore g r j O b) : u + v ∈ smoothCore g r j O b := by
  rcases hu with ⟨f, hf, hp, hc, hs, hb, hfl, hfd, rfl⟩
  rcases hv with ⟨h, hh, hq, hd, ht, he, hhl, hhd, rfl⟩
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hdiff' : Differentiable ℝ h := hh.differentiable (by simp)
  have hsum : ∀ p, MemLp (derivative j (f + h) p) 2 (configLaw g j) := by
    intro p
    rw [derivative_add hdiff hdiff']
    exact (hfd p).add (hhd p)
  refine ⟨f + h, hf.add hh, ?_, ?_, ?_, ?_, hfl.add hhl, hsum, ?_⟩
  · cases g with
    | torus L =>
      intro z X
      simp only [Pi.add_apply, hp z X, hq z X]
    | container U => trivial
  · cases g with
    | torus L => trivial
    | container U => exact hc.add hd
  · exact (tsupport_add f h).trans (union_subset hs ht)
  · intro hb' π X
    simp only [Pi.add_apply, hb hb' π X, he hb' π X]
  · apply Prod.ext
    · rfl
    · funext p
      change (hfd p).toLp _ + (hhd p).toLp _ = (hsum p).toLp _
      rw [← MemLp.toLp_add]
      apply MemLp.toLp_congr
      exact Filter.Eventually.of_forall (congrFun (derivative_add hdiff hdiff' p).symm)

theorem smoothCore_smul {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point} {b : Bool}
    (c : ℂ) {u : Jet g j} (hu : u ∈ smoothCore g r j O b) :
    c • u ∈ smoothCore g r j O b := by
  rcases hu with ⟨f, hf, hp, hc, hs, hb, hfl, hfd, rfl⟩
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hsmul : ∀ p, MemLp (derivative j (c • f) p) 2 (configLaw g j) := by
    intro p
    rw [derivative_smul hdiff]
    exact (hfd p).const_smul c
  refine ⟨c • f, hf.const_smul c, ?_, ?_, ?_, ?_, hfl.const_smul c, hsmul, ?_⟩
  · cases g with
    | torus L =>
      intro z X
      simp only [Pi.smul_apply, hp z X]
    | container U => trivial
  · cases g with
    | torus L => trivial
    | container U => exact hc.smul_left
  · exact (tsupport_smul_subset_right (fun _ => c) f).trans hs
  · intro hb' π X
    simp only [Pi.smul_apply, hb hb' π X]
  · apply Prod.ext
    · rfl
    · funext p
      change c • (hfd p).toLp _ = (hsmul p).toLp _
      rw [← MemLp.toLp_const_smul]
      apply MemLp.toLp_congr
      exact Filter.Eventually.of_forall (congrFun (derivative_smul hdiff c p).symm)

def smoothCoreSubmodule (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point) (b : Bool) :
    Submodule ℂ (Jet g j) where
  carrier := smoothCore g r j O b
  zero_mem' := smoothCore_zero g r j O b
  add_mem' := smoothCore_add
  smul_mem' := smoothCore_smul

theorem formLinearity : FormLinearityStatement := by
  intro g r j O b
  exact ⟨(smoothCoreSubmodule g r j O b).topologicalClosure, rfl⟩

end SFLean.Full.W.THW020
