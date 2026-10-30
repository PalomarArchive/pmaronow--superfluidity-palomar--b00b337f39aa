module

public import SFLean.W.THW018.CarrierBasic

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW018
open SFLean.Full.Thermal.Energy

theorem derivative_add (j : ℕ) {f h : Config j → ℂ}
    (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) (p : Direction j) :
    derivative j (f + h) p = derivative j f p + derivative j h p := by
  funext X
  change (fderiv ℝ (fun Y => f Y + h Y) X) _ = _
  rw [fderiv_fun_add (hf X) (hh X)]
  rfl

theorem derivative_smul (j : ℕ) (c : ℂ) {f : Config j → ℂ}
    (hf : Differentiable ℝ f) (p : Direction j) :
    derivative j (c • f) p = c • derivative j f p := by
  funext X
  change (fderiv ℝ (fun Y => c • f Y) X) _ = _
  rw [fderiv_fun_const_smul (hf X) c]
  rfl

theorem smoothCore_zero (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point) (b : Bool) :
    (0 : Jet g j) ∈ smoothCore g r j O b := by
  have hz (p : Direction j) : derivative j (0 : Config j → ℂ) p = 0 := by
    funext X
    simp [derivative]
  have hd (p : Direction j) : MemLp (derivative j (0 : Config j → ℂ) p) 2
      (configLaw g j) := by
    rw [hz]
    exact MemLp.zero
  refine ⟨0, contDiff_const, ?_, ?_, ?_, ?_, MemLp.zero, hd, ?_⟩
  · cases g <;> simp [periodic]
  · cases g <;> simp [HasCompactSupport.zero]
  · simp
  · simp [symmetric]
  · symm
    apply Prod.ext
    · rfl
    · funext p
      change (hd p).toLp _ = 0
      simp only [hz, MemLp.toLp_zero]

theorem smoothCore_add (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point) (b : Bool)
    {u v : Jet g j} (hu : u ∈ smoothCore g r j O b)
    (hv : v ∈ smoothCore g r j O b) : u + v ∈ smoothCore g r j O b := by
  rcases hu with ⟨f, hf, hp, hc, hs, hb, hLp, hd, rfl⟩
  rcases hv with ⟨h, hh, hhp, hhc, hhs, hhb, hhLp, hhd, rfl⟩
  have hD : ∀ p, derivative j (f + h) p = derivative j f p + derivative j h p :=
    derivative_add j (hf.differentiable (by simp)) (hh.differentiable (by simp))
  have hmD (p : Direction j) : MemLp (derivative j (f + h) p) 2 (configLaw g j) := by
    rw [hD]
    exact (hd p).add (hhd p)
  refine ⟨f + h, hf.add hh, ?_, ?_, ?_, ?_, hLp.add hhLp, hmD, ?_⟩
  · cases g with
    | torus L => exact fun z X => by simp only [Pi.add_apply, hp z X, hhp z X]
    | container U => trivial
  · cases g with
    | torus L => trivial
    | container U => exact hc.add hhc
  · exact (tsupport_add _ _).trans (union_subset hs hhs)
  · intro hboson π X
    simp only [Pi.add_apply, hb hboson π X, hhb hboson π X]
  · apply Prod.ext
    · exact (MemLp.toLp_add hLp hhLp).symm
    · funext p
      change (hd p).toLp _ + (hhd p).toLp _ = (hmD p).toLp _
      rw [← MemLp.toLp_add]
      apply Lp.ext
      filter_upwards [(hmD p).coeFn_toLp, ((hd p).add (hhd p)).coeFn_toLp]
        with X h1 h2
      rw [h1, h2]
      exact (congrFun (hD p) X).symm

theorem smoothCore_smul (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point) (b : Bool)
    (c : ℂ) {u : Jet g j} (hu : u ∈ smoothCore g r j O b) :
    c • u ∈ smoothCore g r j O b := by
  rcases hu with ⟨f, hf, hp, hc, hs, hb, hLp, hd, rfl⟩
  have hD : ∀ p, derivative j (c • f) p = c • derivative j f p :=
    derivative_smul j c (hf.differentiable (by simp))
  have hmD (p : Direction j) : MemLp (derivative j (c • f) p) 2 (configLaw g j) := by
    rw [hD]
    exact (hd p).const_smul c
  refine ⟨c • f, hf.const_smul c, ?_, ?_, ?_, ?_, hLp.const_smul c, hmD, ?_⟩
  · cases g with
    | torus L => exact fun z X => by simp only [Pi.smul_apply, hp z X]
    | container U => trivial
  · cases g with
    | torus L => trivial
    | container U => exact hc.smul_left
  · exact (tsupport_smul_subset_right (fun _ => c) f).trans hs
  · intro hboson π X
    simp only [Pi.smul_apply, hb hboson π X]
  · apply Prod.ext
    · exact (MemLp.toLp_const_smul c hLp).symm
    · funext p
      change c • (hd p).toLp _ = (hmD p).toLp _
      rw [← MemLp.toLp_const_smul]
      apply Lp.ext
      filter_upwards [(hmD p).coeFn_toLp, ((hd p).const_smul c).coeFn_toLp]
        with X h1 h2
      rw [h1, h2]
      exact (congrFun (hD p) X).symm

def coreSubmodule (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point) (b : Bool) :
    Submodule ℂ (Jet g j) where
  carrier := smoothCore g r j O b
  zero_mem' := smoothCore_zero g r j O b
  add_mem' := smoothCore_add g r j O b
  smul_mem' := smoothCore_smul g r j O b

def scalarCoreSubmodule (g : Geometry) (r : ℝ) (j : ℕ) (b : Bool) :
    Submodule ℂ (Scalar g j) :=
  (coreSubmodule g r j univ b).map (LinearMap.fst ℂ _ _)

theorem mem_scalarCoreSubmodule (g : Geometry) (r : ℝ) (j : ℕ) (b : Bool)
    (f : Scalar g j) : f ∈ scalarCoreSubmodule g r j b ↔
      f ∈ Prod.fst '' smoothCore g r j univ b := Iff.rfl

def carrierSubmodule (g : Geometry) (r : ℝ) (j : ℕ) (b : Bool) :
    Submodule ℂ (Scalar g j) := (scalarCoreSubmodule g r j b).topologicalClosure

theorem mem_carrierSubmodule (g : Geometry) (r : ℝ) (j : ℕ) (b : Bool)
    (f : Scalar g j) : f ∈ carrierSubmodule g r j b ↔ f ∈ scalarCarrier g r j b := by
  rw [scalarCarrier_eq_smooth_closure]
  rfl

end SFLean.Full.W.THW018
