module

public import SFLean.Full.Thermal.Energy.Geometry
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW005

open SFLean.Full.Thermal.Energy

lemma derivative_add {j : ℕ} {f h : Config j → ℂ}
    (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) (p : Direction j) :
    derivative j (f + h) p = derivative j f p + derivative j h p := by
  funext X
  simp only [derivative, Pi.add_apply]
  simp only [fderiv_add hf.differentiableAt hh.differentiableAt, add_apply]

lemma derivative_smul {j : ℕ} {f : Config j → ℂ}
    (hf : Differentiable ℝ f) (c : ℂ) (p : Direction j) :
    derivative j (c • f) p = c • derivative j f p := by
  funext X
  simp only [derivative, Pi.smul_apply]
  simp only [fderiv_const_smul hf.differentiableAt c, smul_apply]

lemma derivative_zero (j : ℕ) (p : Direction j) :
    derivative j (0 : Config j → ℂ) p = 0 := by
  funext X
  simp [derivative]

lemma smoothCore_zero (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point) (b : Bool) :
    (0 : Jet g j) ∈ smoothCore g r j O b := by
  refine ⟨0, contDiff_const, ?_, ?_, ?_, ?_, MemLp.zero, ?_, ?_⟩
  · cases g <;> simp [periodic]
  · cases g <;> simp [HasCompactSupport.zero]
  · simp
  · intro _ π X
    rfl
  · intro p
    rw [derivative_zero]
    exact MemLp.zero
  · apply Prod.ext
    · rfl
    · funext p
      simp [derivative_zero, MemLp.toLp_zero]

lemma smoothCore_add {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point} {b : Bool}
    {u v : Jet g j} (hu : u ∈ smoothCore g r j O b)
    (hv : v ∈ smoothCore g r j O b) : u + v ∈ smoothCore g r j O b := by
  obtain ⟨f, hf, hfp, hfc, hfs, hfb, hfl, hfd, rfl⟩ := hu
  obtain ⟨h, hh, hhp, hhc, hhs, hhb, hhl, hhd, rfl⟩ := hv
  have hadd (p : Direction j) :=
    derivative_add (hf.differentiable (by simp)) (hh.differentiable (by simp)) p
  refine ⟨f + h, hf.add hh, ?_, ?_, ?_, ?_, hfl.add hhl, ?_, ?_⟩
  · cases g with
    | container _ => trivial
    | torus L =>
      intro z X
      simp only [Pi.add_apply, hfp z X, hhp z X]
  · cases g with
    | container _ => exact hfc.add hhc
    | torus _ => trivial
  · exact (tsupport_add f h).trans (union_subset hfs hhs)
  · intro hb π X
    simp only [Pi.add_apply, hfb hb π X, hhb hb π X]
  · intro p
    rw [hadd p]
    exact (hfd p).add (hhd p)
  · apply Prod.ext
    · rfl
    · funext p
      symm
      change _ = (hfd p).toLp _ + (hhd p).toLp _
      rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr (by rw [hadd p]; exact (hfd p).add (hhd p))
        ((hfd p).add (hhd p))
        (Filter.Eventually.of_forall (congrFun (hadd p)))

lemma smoothCore_smul {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point} {b : Bool}
    (c : ℂ) {u : Jet g j} (hu : u ∈ smoothCore g r j O b) :
    c • u ∈ smoothCore g r j O b := by
  obtain ⟨f, hf, hfp, hfc, hfs, hfb, hfl, hfd, rfl⟩ := hu
  have hsmul (p : Direction j) := derivative_smul (hf.differentiable (by simp)) c p
  refine ⟨c • f, hf.const_smul c, ?_, ?_, ?_, ?_, hfl.const_smul c, ?_, ?_⟩
  · cases g with
    | container _ => trivial
    | torus L =>
      intro z X
      simp only [Pi.smul_apply, hfp z X]
  · cases g with
    | container _ => exact hfc.smul_left
    | torus _ => trivial
  · exact (tsupport_smul_subset_right (fun _ => c) f).trans hfs
  · intro hb π X
    simp only [Pi.smul_apply, hfb hb π X]
  · intro p
    rw [hsmul p]
    exact (hfd p).const_smul c
  · apply Prod.ext
    · rfl
    · funext p
      symm
      change _ = c • (hfd p).toLp _
      rw [← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr (by rw [hsmul p]; exact (hfd p).const_smul c)
        ((hfd p).const_smul c)
        (Filter.Eventually.of_forall (congrFun (hsmul p)))

def coreSubmodule (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point) (b : Bool) :
    Submodule ℂ (Jet g j) where
  carrier := smoothCore g r j O b
  zero_mem' := smoothCore_zero g r j O b
  add_mem' := smoothCore_add
  smul_mem' := smoothCore_smul

def domainSubmodule (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point) (b : Bool) :
    Submodule ℂ (Jet g j) := (coreSubmodule g r j O b).topologicalClosure

@[simp] lemma mem_domainSubmodule {g : Geometry} {r : ℝ} {j : ℕ}
    {O : Set Point} {b : Bool} {u : Jet g j} :
    u ∈ domainSubmodule g r j O b ↔ u ∈ formDomain g r j O b := Iff.rfl

end SFLean.Full.W.THW005
