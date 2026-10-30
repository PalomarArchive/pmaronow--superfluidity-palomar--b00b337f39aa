module

public import SFLean.Full.Thermal.Energy.Foundations

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.THW019

open SFLean.Full.Thermal.Energy

theorem derivative_add {j : ℕ} {f h : Config j → ℂ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hh : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) h) (p : Direction j) :
    derivative j (f + h) p = derivative j f p + derivative j h p := by
  funext X
  simp only [derivative, Pi.add_apply]
  rw [fderiv_add (hf.differentiable (by simp)).differentiableAt
    (hh.differentiable (by simp)).differentiableAt]
  rfl

theorem derivative_smul {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) (a : ℂ) (p : Direction j) :
    derivative j (a • f) p = a • derivative j f p := by
  funext X
  simp only [derivative, Pi.smul_apply]
  rw [fderiv_const_smul (hf.differentiable (by simp)).differentiableAt a]
  rfl

theorem derivative_zero (j : ℕ) (p : Direction j) :
    derivative j (0 : Config j → ℂ) p = 0 := by
  funext X
  change fderiv ℝ (fun _ : Config j => (0 : ℂ)) X _ = 0
  simp

theorem smoothCore_zero (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point) (b : Bool) :
    (0 : Jet g j) ∈ smoothCore g r j O b := by
  refine ⟨0, contDiff_const, ?_, ?_, ?_, ?_, MemLp.zero, ?_, ?_⟩
  · cases g <;> simp [periodic]
  · cases g <;> simp [HasCompactSupport.zero]
  · simp
  · simp [symmetric]
  · intro p
    rw [derivative_zero]
    exact MemLp.zero
  · apply Prod.ext
    · simp
    · funext p
      simp [derivative_zero]

theorem smoothCore_add {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point} {b : Bool}
    {u v : Jet g j} (hu : u ∈ smoothCore g r j O b)
    (hv : v ∈ smoothCore g r j O b) : u + v ∈ smoothCore g r j O b := by
  obtain ⟨f, hf, hpf, hcf, hsf, hbf, hlf, hdf, rfl⟩ := hu
  obtain ⟨h, hh, hph, hch, hsh, hbh, hlh, hdh, rfl⟩ := hv
  have hd (p : Direction j) : MemLp (derivative j (f + h) p) 2 (configLaw g j) := by
    rw [derivative_add hf hh]
    exact (hdf p).add (hdh p)
  refine ⟨f + h, hf.add hh, ?_, ?_, ?_, ?_, hlf.add hlh, hd, ?_⟩
  · cases g with
    | container U => trivial
    | torus L =>
      intro z X
      simp only [Pi.add_apply, hpf z X, hph z X]
  · cases g with
    | container U => exact hcf.add hch
    | torus L => trivial
  · exact (tsupport_add f h).trans (union_subset hsf hsh)
  · intro hb π X
    simp only [Pi.add_apply, hbf hb π X, hbh hb π X]
  · apply Prod.ext
    · exact (MemLp.toLp_add hlf hlh).symm
    · funext p
      change (hdf p).toLp _ + (hdh p).toLp _ = (hd p).toLp _
      rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall
        (fun X => (congrFun (derivative_add hf hh p) X).symm))

theorem smoothCore_smul {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point} {b : Bool}
    (a : ℂ) {u : Jet g j} (hu : u ∈ smoothCore g r j O b) :
    a • u ∈ smoothCore g r j O b := by
  obtain ⟨f, hf, hpf, hcf, hsf, hbf, hlf, hdf, rfl⟩ := hu
  have hd (p : Direction j) : MemLp (derivative j (a • f) p) 2 (configLaw g j) := by
    rw [derivative_smul hf a]
    exact (hdf p).const_smul a
  refine ⟨a • f, hf.const_smul a, ?_, ?_, ?_, ?_, hlf.const_smul a, hd, ?_⟩
  · cases g with
    | container U => trivial
    | torus L =>
      intro z X
      simp only [Pi.smul_apply, hpf z X]
  · cases g with
    | container U => exact hcf.smul_left
    | torus L => trivial
  · exact (tsupport_smul_subset_right (fun _ => a) f).trans hsf
  · intro hb π X
    simp only [Pi.smul_apply, hbf hb π X]
  · apply Prod.ext
    · exact (MemLp.toLp_const_smul a hlf).symm
    · funext p
      change a • (hdf p).toLp _ = (hd p).toLp _
      rw [← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall
        (fun X => (congrFun (derivative_smul hf a p) X).symm))

def smoothCoreSubmodule (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point) (b : Bool) :
    Submodule ℂ (Jet g j) where
  carrier := smoothCore g r j O b
  zero_mem' := smoothCore_zero g r j O b
  add_mem' := smoothCore_add
  smul_mem' := smoothCore_smul

def formSubmodule (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point) (b : Bool) :
    Submodule ℂ (Jet g j) :=
  (smoothCoreSubmodule g r j O b).topologicalClosure

theorem mem_formSubmodule {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point} {b : Bool}
    {u : Jet g j} : u ∈ formSubmodule g r j O b ↔ u ∈ formDomain g r j O b := Iff.rfl

theorem formLinearity : FormLinearityStatement := by
  intro g r j O b
  exact ⟨formSubmodule g r j O b, rfl⟩

theorem formDomain_subset_labelled (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point)
    (b : Bool) : formDomain g r j O b ⊆ formDomain g r j O false := by
  cases b with
  | false => exact Subset.rfl
  | true => exact bosonicDomain_subset_labelled g r j O

end SFLean.Full.W.THW019
