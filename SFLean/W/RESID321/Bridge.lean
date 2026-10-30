module

public import SFLean.Full.Contrib.RESID321.Bridge
public import SFLean.W.ACAL17.Killing
public import SFLean.W.F2SAN009.Gaussian

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID321
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID321
open SFLean.Full.Contrib.ACAL17

theorem nativeRegion_subset (g : Geometry) (O : Set Point) : nativeRegion g O ⊆ O := by
  cases g with
  | container U => exact Subset.rfl
  | torus L =>
      intro x hx
      have h := interior_subset hx (0 : Fin 3 → ℤ)
      simpa using h

theorem nativeRegion_isOpen (g : Geometry) {O : Set Point} (hO : IsOpen O) :
    IsOpen (nativeRegion g O) := by
  cases g with
  | container U => exact hO
  | torus L => exact isOpen_interior

theorem nativeRegion_torus_shift_iff (L : OAI.HardSphere.Length) (O : Set Point)
    (z : Fin 3 → ℤ) (x : Point) :
    (fun c => x c + L.val * (z c : ℝ)) ∈ nativeRegion (.torus L) O ↔
      x ∈ nativeRegion (.torus L) O := by
  let A : Set Point := {y | ∀ k : Fin 3 → ℤ,
    (fun c => y c + L.val * (k c : ℝ)) ∈ O}
  let T := Homeomorph.addRight (fun c => L.val * (z c : ℝ))
  have hinv : T ⁻¹' A = A := by
    ext y
    constructor
    · intro hy k
      have hk := hy (k - z)
      convert hk using 1
      funext c
      simp [T, mul_sub]
    · intro hy k
      have hk := hy (z + k)
      convert hk using 1
      funext c
      simp [T, mul_add, add_assoc]
  change x ∈ T ⁻¹' interior A ↔ x ∈ interior A
  rw [T.preimage_interior, hinv]

theorem smooth_periodic_nonzero_mem_nativeRegion
    (L : OAI.HardSphere.Length) (O : Set Point) (X : Config 1)
    (f : Config 1 → ℂ) (hc : Continuous f) (hp : periodic (.torus L) 1 f)
    (hs : tsupport f ⊆ allowed (.torus L) 0 1 O) (hne : f X ≠ 0) :
    X 0 ∈ nativeRegion (.torus L) O := by
  let A : Set Point := {x | f (fun _ => x) ≠ 0}
  have hA : IsOpen A := isOpen_ne.preimage (hc.comp (by fun_prop))
  have hXA : X 0 ∈ A := by
    have hX : (fun _ : Fin 1 => X 0) = X := by
      funext i
      exact congrArg X (Subsingleton.elim _ _)
    simpa [A, hX] using hne
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (hA.mem_nhds hXA)
  intro x hx z
  have hshift : f (fun _ c => x c + L.val * (z c : ℝ)) ≠ 0 := by
    rw [hp (fun _ => z) (fun _ => x)]
    exact hx
  exact ((hs (subset_closure hshift)).1 0).2

theorem killedPointMass_mono {R S : Set Point} (hRS : R ⊆ S)
    (s : SFLean.Full.Defs.Paths.Duration) (x y : Point) :
    killedPointMass R s x y ≤ killedPointMass S s x y := by
  exact measure_mono (fun p hp t => hRS (hp t))

theorem killedKernelMass_mono (g : Geometry) {R S : Set Point} (hRS : R ⊆ S)
    (s : SFLean.Full.Defs.Paths.Duration) (x y : Point) :
    killedKernelMass g R s x y ≤ killedKernelMass g S s x y := by
  cases g with
  | torus L => exact ENNReal.tsum_le_tsum (fun _ => killedPointMass_mono hRS s _ _)
  | container U => exact killedPointMass_mono (inter_subset_inter_right U hRS) s x y

theorem killedKernelMass_diagonal (g : Geometry) (O : Set Point)
    (s : SFLean.Full.Defs.Paths.Duration) (x : Point) :
    killedKernelMass g O s x x = killedDiagonal g O s x := by
  cases g <;> rfl

theorem killedKernelMass_ne_top (g : Geometry) (O : Set Point)
    (s : SFLean.Full.Defs.Paths.Duration) (x y : Point) :
    killedKernelMass g O s x y ≠ ⊤ := by
  cases g with
  | container U =>
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (ACAL17.killedPointMass_le (U ∩ O) s x y)
  | torus L =>
      have hfin := F2SAN009.heatDensity_lift_tsum_ne_top L s
        (WithLp.toLp 2 x) (WithLp.toLp 2 y)
      apply ne_top_of_le_ne_top hfin
      apply ENNReal.tsum_le_tsum
      intro k
      convert ACAL17.killedPointMass_le O s x
        (fun c => y c + L.val * (k c : ℝ)) using 1
      rfl

theorem nativeHalfRow_eq (g : Geometry) (O : Set Point)
    (s : SFLean.Full.Defs.Paths.Duration) (X Y : Config 1) :
    nativeHalfRow g O s X Y =
      ((killedKernelMass g (nativeRegion g O) (halfTime s) (X 0) (Y 0)).toReal : ℂ) := by
  simp only [nativeHalfRow, nativeHalfMass, killedKernelMass_ne_top, ↓reduceIte]

theorem nativeHalfMass_ne_top (g : Geometry) (O : Set Point)
    (s : SFLean.Full.Defs.Paths.Duration) (X Y : Config 1) :
    nativeHalfMass g O s X Y ≠ ⊤ := killedKernelMass_ne_top _ _ _ _ _

theorem nativeHalfRow_norm_sq (g : Geometry) (O : Set Point)
    (s : SFLean.Full.Defs.Paths.Duration) (X Y : Config 1) :
    ENNReal.ofReal (‖nativeHalfRow g O s X Y‖ ^ 2) = nativeHalfMass g O s X Y ^ 2 := by
  rw [nativeHalfRow_eq]
  change ENNReal.ofReal (‖((nativeHalfMass g O s X Y).toReal : ℂ)‖ ^ 2) = _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (nativeHalfMass_ne_top g O s X Y)]

theorem masked_nativeDiagonal_le (g : Geometry) (O : Set Point)
    (s : SFLean.Full.Defs.Paths.Duration) (x : Point) :
    (physicalRegion g ∩ nativeRegion g O).indicator
        (killedDiagonal g (nativeRegion g O) s) x ≤
      (physicalRegion g ∩ O).indicator (killedDiagonal g O s) x := by
  classical
  by_cases hx : x ∈ physicalRegion g ∩ nativeRegion g O
  · have hO : x ∈ physicalRegion g ∩ O := ⟨hx.1, nativeRegion_subset g O hx.2⟩
    rw [indicator_of_mem hx, indicator_of_mem hO,
      ← killedKernelMass_diagonal, ← killedKernelMass_diagonal]
    exact killedKernelMass_mono g (nativeRegion_subset g O) s x x
  · rw [indicator_of_notMem hx]
    exact zero_le

end SFLean.Full.W.RESID321
