module

public import SFLean.Full.Thermal.Energy.Foundations

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW021

open SFLean.Full.Thermal.Energy

lemma derivative_zero (j : ℕ) (p : Direction j) :
    derivative j (0 : Config j → ℂ) p = 0 := by
  funext X
  change (fderiv ℝ (0 : Config j → ℂ) X) _ = 0
  rw [fderiv_zero]
  rfl

lemma derivative_add {j : ℕ} (f h : Config j → ℂ)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hh : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) h) (p : Direction j) :
    derivative j (f + h) p = derivative j f p + derivative j h p := by
  funext X
  simp only [derivative, Pi.add_apply]
  rw [fderiv_add (hf.differentiable (by simp)).differentiableAt
    (hh.differentiable (by simp)).differentiableAt]
  rfl

lemma derivative_smul {j : ℕ} (c : ℂ) (f : Config j → ℂ)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) (p : Direction j) :
    derivative j (c • f) p = c • derivative j f p := by
  funext X
  simp only [derivative, Pi.smul_apply]
  rw [fderiv_const_smul (hf.differentiable (by simp)).differentiableAt c]
  rfl

lemma smoothCore_zero (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point) (b : Bool) :
    (0 : Jet g j) ∈ smoothCore g r j O b := by
  have hd : ∀ p, MemLp (derivative j (0 : Config j → ℂ) p) 2 (configLaw g j) := by
    intro p
    rw [derivative_zero]
    exact MemLp.zero
  refine ⟨0, contDiff_const, ?_, ?_, ?_, ?_, MemLp.zero, hd, ?_⟩
  · cases g <;> simp [periodic]
  · cases g <;> simp [HasCompactSupport.zero]
  · simp
  · intro _ π X
    rfl
  · apply Prod.ext
    · simp only [Prod.fst_zero, MemLp.toLp_zero]
    · funext p
      dsimp
      simp only [derivative_zero, MemLp.toLp_zero]

lemma smoothCore_add {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point} {b : Bool}
    {u v : Jet g j} (hu : u ∈ smoothCore g r j O b)
    (hv : v ∈ smoothCore g r j O b) : u + v ∈ smoothCore g r j O b := by
  obtain ⟨f, hf, hpf, hcf, hsf, hbf, hlf, hdf, rfl⟩ := hu
  obtain ⟨h, hh, hph, hch, hsh, hbh, hlh, hdh, rfl⟩ := hv
  have hd : ∀ p, MemLp (derivative j (f + h) p) 2 (configLaw g j) := by
    intro p
    rw [derivative_add f h hf hh]
    exact (hdf p).add (hdh p)
  refine ⟨f + h, hf.add hh, ?_, ?_, ?_, ?_, hlf.add hlh, hd, ?_⟩
  · cases g with
    | container U => trivial
    | torus L =>
      intro z X
      exact congrArg₂ (· + ·) (hpf z X) (hph z X)
  · cases g with
    | torus L => trivial
    | container U => exact hcf.add hch
  · exact (tsupport_add _ _).trans (union_subset hsf hsh)
  · intro hb π X
    exact congrArg₂ (· + ·) (hbf hb π X) (hbh hb π X)
  · apply Prod.ext
    · exact (MemLp.toLp_add hlf hlh).symm
    · funext p
      change (hdf p).toLp _ + (hdh p).toLp _ = (hd p).toLp _
      rw [← MemLp.toLp_add]
      apply MemLp.toLp_congr
      exact Eventually.of_forall (congrFun (derivative_add f h hf hh p).symm)

lemma smoothCore_smul {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point} {b : Bool}
    (c : ℂ) {u : Jet g j} (hu : u ∈ smoothCore g r j O b) :
    c • u ∈ smoothCore g r j O b := by
  obtain ⟨f, hf, hpf, hcf, hsf, hbf, hlf, hdf, rfl⟩ := hu
  have hd : ∀ p, MemLp (derivative j (c • f) p) 2 (configLaw g j) := by
    intro p
    rw [derivative_smul c f hf]
    exact (hdf p).const_smul c
  refine ⟨c • f, hf.const_smul c, ?_, ?_, ?_, ?_, hlf.const_smul c, hd, ?_⟩
  · cases g with
    | container U => trivial
    | torus L =>
      intro z X
      exact congrArg (c • ·) (hpf z X)
  · cases g with
    | torus L => trivial
    | container U => exact hcf.smul_left
  · exact (tsupport_smul_subset_right (fun _ => c) f).trans hsf
  · intro hb π X
    exact congrArg (c • ·) (hbf hb π X)
  · apply Prod.ext
    · exact (MemLp.toLp_const_smul c hlf).symm
    · funext p
      change c • (hdf p).toLp _ = (hd p).toLp _
      rw [← MemLp.toLp_const_smul]
      apply MemLp.toLp_congr
      exact Eventually.of_forall (congrFun (derivative_smul c f hf p).symm)

def smoothCoreSubmodule (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point) (b : Bool) :
    Submodule ℂ (Jet g j) where
  carrier := smoothCore g r j O b
  zero_mem' := smoothCore_zero g r j O b
  add_mem' := smoothCore_add
  smul_mem' := smoothCore_smul

theorem FormLinearityStatement_holds : FormLinearityStatement := by
  intro g r j O b
  exact ⟨(smoothCoreSubmodule g r j O b).topologicalClosure, rfl⟩

end SFLean.Full.W.THW021
