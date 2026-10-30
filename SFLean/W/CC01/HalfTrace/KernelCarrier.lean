module

public import SFLean.Full.Contrib.CC01.HalfTrace.IntegralAction
public import SFLean.W.F2OP007.Integrability
public import SFLean.W.FOX002.TorusDiagonal
public import SFLean.W.OPW009.Density

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.HalfTrace

attribute [local irreducible] Paths.killedKernel Paths.euclideanBridge Paths.torusBridge

theorem kernel_permute_right (N : ℕ) (L : Length) (a : ℝ) (t : ℝ)
    (σ : Equiv.Perm (Fin N)) (X Y : Configuration N L) :
    Fix2.OP.torusKernel N L a t X (torusPermute σ Y) =
      Fix2.OP.torusKernel N L a t X Y := by
  by_cases ht : 0 < t
  · have h := Equiv.sum_comp (Equiv.mulLeft σ)
      (fun τ : Equiv.Perm (Fin N) =>
        Paths.killedKernel N L a ⟨t, ht⟩ X (fun i => Y (τ i)))
    simpa [Fix2.OP.torusKernel, ht, Paths.symmetrizedKernel, torusPermute,
      Equiv.Perm.mul_apply] using congrArg
        (fun z : ℝ≥0∞ => (((N.factorial : ℝ≥0∞)⁻¹ * z).toReal : ℂ)) h
  · simp only [Fix2.OP.torusKernel, dite_eq_right ht]

theorem kernel_symmetry (N : ℕ) (L : Length) (a t : ℝ)
    (X Y : Configuration N L) :
    Fix2.OP.torusKernel N L a t X Y = Fix2.OP.torusKernel N L a t Y X := by
  by_cases ht : 0 < t
  · simp only [Fix2.OP.torusKernel, dite_eq_left ht, FOX002.symmetrizedKernel_symmetry N L a]
  · simp only [Fix2.OP.torusKernel, dite_eq_right ht]

theorem kernel_permute_left (N : ℕ) (L : Length) (a t : ℝ)
    (σ : Equiv.Perm (Fin N)) (X Y : Configuration N L) :
    Fix2.OP.torusKernel N L a t (torusPermute σ X) Y =
      Fix2.OP.torusKernel N L a t X Y := by
  rw [kernel_symmetry, kernel_permute_right, kernel_symmetry N L a t Y X]

theorem kernel_zero_left (N : ℕ) (L : Length) (a t : ℝ)
    (X Y : Configuration N L) (hX : X ∉ torusAllowed N L a) :
    Fix2.OP.torusKernel N L a t X Y = 0 := by
  by_cases ht : 0 < t
  · simp only [Fix2.OP.torusKernel, dite_eq_left ht,
      FOX002.symmetrizedKernel_zero_left N L a ⟨t, ht⟩ X Y hX,
      ENNReal.toReal_zero, Complex.ofReal_zero]
  · simp only [Fix2.OP.torusKernel, dite_eq_right ht]

theorem kernel_zero_right (N : ℕ) (L : Length) (a t : ℝ)
    (X Y : Configuration N L) (hY : Y ∉ torusAllowed N L a) :
    Fix2.OP.torusKernel N L a t X Y = 0 := by
  rw [kernel_symmetry]
  exact kernel_zero_left N L a t Y X hY

theorem kernel_star (N : ℕ) (L : Length) (a t : ℝ) (X Y : Configuration N L) :
    star (Fix2.OP.torusKernel N L a t X Y) = Fix2.OP.torusKernel N L a t X Y := by
  unfold Fix2.OP.torusKernel
  split_ifs <;> simp

theorem row_memLp (N : ℕ) (L : Length) (a t : ℝ) (ht : 0 < t)
    (X : Configuration N L) :
    MemLp (Fix2.OP.torusKernel N L a t X) 2 (torusLaw N L) := by
  let := OPW009.torusLaw_finite N L
  obtain ⟨C, _, hC⟩ := F2OP007.torusKernel_uniform_bound N L t ht
  exact MemLp.of_bound
    ((F2OP007.torusKernel_measurable N L a t).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun Y => hC a X Y)

theorem kernel_memLp_prod (N : ℕ) (L : Length) (a t : ℝ) (ht : 0 < t) :
    MemLp (fun z : Configuration N L × Configuration N L =>
      Fix2.OP.torusKernel N L a t z.1 z.2) 2
        ((torusLaw N L).prod (torusLaw N L)) := by
  let := OPW009.torusLaw_finite N L
  obtain ⟨C, _, hC⟩ := F2OP007.torusKernel_uniform_bound N L t ht
  exact MemLp.of_bound (F2OP007.torusKernel_measurable N L a t).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun z => hC a z.1 z.2)

theorem row_mem_space (N : ℕ) (L : Length) (a t : ℝ) (ht : 0 < t)
    (X : Configuration N L) :
    (row_memLp N L a t ht X).toLp (Fix2.OP.torusKernel N L a t X) ∈
      torusSpace N L a := by
  change (row_memLp N L a t ht X).toLp (Fix2.OP.torusKernel N L a t X) ∈
    (torusSpace N L a : Set (TorusL2 N L))
  rw [OPW009.TorusCarrierDensityStatement_holds N L a
    (PATH013.DomainMeasurableStatement_holds.1 N L a).1]
  constructor
  · filter_upwards [(row_memLp N L a t ht X).coeFn_toLp] with Y hY
    intro hout
    exact hY.trans (kernel_zero_right N L a t X Y hout)
  · intro σ
    filter_upwards [(row_memLp N L a t ht X).coeFn_toLp,
      (OPW009.torusPermute_measurePreserving σ).quasiMeasurePreserving.ae_eq_comp
        (row_memLp N L a t ht X).coeFn_toLp] with Y hY hp
    exact hp.trans ((kernel_permute_right N L a t σ X Y).trans hY.symm)

theorem action_mem_space (N : ℕ) (L : Length) (a t : ℝ)
    [IsFiniteMeasure (torusLaw N L)]
    (C : ℝ) (hb : ∀ z : Configuration N L × Configuration N L,
      ‖Fix2.OP.torusKernel N L a t z.1 z.2‖ ≤ C)
    (f : TorusL2 N L) :
    (Contrib.CC01.HalfTrace.bounded_kernel_action_memLp
      (μ := torusLaw N L) (fun z => Fix2.OP.torusKernel N L a t z.1 z.2)
      (F2OP007.torusKernel_measurable N L a t) C hb f).toLp
        (fun X => ∫ Y, Fix2.OP.torusKernel N L a t X Y * f Y ∂torusLaw N L) ∈
      torusSpace N L a := by
  change _ ∈ (torusSpace N L a : Set (TorusL2 N L))
  rw [OPW009.TorusCarrierDensityStatement_holds N L a
    (PATH013.DomainMeasurableStatement_holds.1 N L a).1]
  let hf := Contrib.CC01.HalfTrace.bounded_kernel_action_memLp
    (μ := torusLaw N L) (fun z => Fix2.OP.torusKernel N L a t z.1 z.2)
    (F2OP007.torusKernel_measurable N L a t) C hb f
  constructor
  · filter_upwards [hf.coeFn_toLp] with X hX
    intro hout
    rw [hX]
    simp only [kernel_zero_left N L a t X _ hout, zero_mul, integral_zero]
  · intro σ
    filter_upwards [hf.coeFn_toLp,
      (OPW009.torusPermute_measurePreserving σ).quasiMeasurePreserving.ae_eq_comp
        hf.coeFn_toLp] with X hX hp
    dsimp only [Function.comp_def] at hp
    rw [hp, hX]
    simp_rw [kernel_permute_left]

end SFLean.Full.W.CC01.HalfTrace
