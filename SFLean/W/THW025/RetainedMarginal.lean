module

public import SFLean.W.THW025.KernelTrace

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW025

open SFLean.Full.Thermal.Energy

theorem configLaw_zero_univ (g : Geometry) :
    configLaw g 0 univ = 1 := by
  simp [configLaw]

theorem configLaw_empty_univ (g : Geometry) (j : ℕ) (hj : j = 0) :
    configLaw g j univ = 1 := by
  subst j
  exact configLaw_zero_univ g

theorem joinConfig_self {j : ℕ} (X : Config j) (Y : Config (j - j)) :
    joinConfig (le_refl j) X Y = X := by
  funext k
  change Fin.append X Y (Fin.cast _ k) = X k
  convert Fin.append_left X Y k using 2
  exact Fin.ext rfl

theorem kinetic_zero (g : Geometry) (u : Jet g 0) : kinetic u = 0 := by
  simp [kinetic, Direction]

theorem stateKinetic_zero (g : Geometry) (σ : State g 0) : stateKinetic σ = 0 := by
  simp [stateKinetic, kinetic_zero]

theorem finiteKinetic_zero (g : Geometry) (σ : State g 0) : finiteKinetic σ := by
  simp [finiteKinetic, kinetic_zero]

theorem stateValid_spectralStateValid {g : Geometry} {j : ℕ} {r : ℝ}
    {O : Set Point} {σ : State g j} (hσ : stateValid r O σ) :
    spectralStateValid σ := by
  exact ⟨hσ.1, hσ.2.1, fun k hk => (hσ.2.2.1 k hk).2, hσ.2.2.2⟩

theorem coordinateMarginal_self {g : Geometry} {j : ℕ} (σ : State g j) :
    coordinateMarginal (le_refl j) σ σ := by
  have hmass : configLaw g (j-j) univ = 1 :=
    configLaw_empty_univ g (j-j) (Nat.sub_self j)
  have hfinite : IsFiniteMeasure (configLaw g (j-j)) :=
    ⟨by rw [hmass]; exact ENNReal.one_lt_top⟩
  filter_upwards [] with X
  filter_upwards [] with Y
  simp only [joinConfig_self]
  exact ⟨integrable_const _, by simp [integral_const, measureReal_def, hmass]⟩

theorem retainedMarginal_self (p : Parameters) (j : ℕ) (σ : State p.geometry j)
    (hσ : stateValid (radius p) univ σ) (hkin : finiteKinetic σ) :
    ∃ ρ : State p.geometry j, stateValid (radius p) univ ρ ∧ finiteKinetic ρ ∧
      (j : ℝ) * stateKinetic ρ = (j : ℝ) * stateKinetic σ ∧
        coordinateMarginal (le_refl j) σ ρ := by
  exact ⟨σ, hσ, hkin, rfl, coordinateMarginal_self σ⟩

theorem vacuum_memLp (g : Geometry) :
    MemLp (fun _ : Config 0 => (1 : ℂ)) 2 (configLaw g 0) := by
  have : IsProbabilityMeasure (configLaw g 0) := ⟨configLaw_zero_univ g⟩
  exact memLp_const 1

def vacuumJet (g : Geometry) : Jet g 0 :=
  ((vacuum_memLp g).toLp (fun _ => 1), 0)

theorem vacuumJet_norm (g : Geometry) : ‖(vacuumJet g).1‖ = 1 := by
  rw [vacuumJet, Lp.norm_toLp]
  simp [eLpNorm_const', configLaw_zero_univ]

theorem vacuumJet_smoothCore (g : Geometry) (r : ℝ) (O : Set Point) (b : Bool) :
    vacuumJet g ∈ smoothCore g r 0 O b := by
  refine ⟨fun _ => 1, contDiff_const, ?_, ?_, ?_, ?_, vacuum_memLp g,
    fun p => Fin.elim0 p.1, ?_⟩
  · cases g <;> simp [periodic]
  · cases g with
    | torus _ => trivial
    | container _ => exact HasCompactSupport.of_compactSpace _
  · intro X _
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · intro _ π X
    rfl
  · apply Prod.ext
    · rfl
    · funext p
      exact Fin.elim0 p.1

theorem vacuumJet_formDomain (g : Geometry) (r : ℝ) (O : Set Point) (b : Bool) :
    vacuumJet g ∈ formDomain g r 0 O b :=
  subset_closure (vacuumJet_smoothCore g r O b)

def pureState {g : Geometry} {j : ℕ} (u : Jet g j) : State g j where
  weight k := if k = 0 then 1 else 0
  vector _ := u

theorem pureState_valid {g : Geometry} {j : ℕ} {r : ℝ} {O : Set Point}
    {u : Jet g j} (hu : u ∈ formDomain g r j O true) (hnorm : ‖u.1‖ = 1) :
    stateValid r O (pureState u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    simp only [pureState]
    split_ifs <;> norm_num
  · simpa only [pureState] using (hasSum_ite_eq 0 (1 : ℝ))
  · intro k _
    exact ⟨hu, hnorm⟩
  · intro k l hk hl hkl
    have hk0 : k = 0 := by
      by_contra hk0
      simp [pureState, hk0] at hk
    have hl0 : l = 0 := by
      by_contra hl0
      simp [pureState, hl0] at hl
    exact (hkl (hk0.trans hl0.symm)).elim

theorem pureState_finiteKinetic {g : Geometry} {j : ℕ} (u : Jet g j) :
    finiteKinetic (pureState u) := by
  simp only [finiteKinetic, pureState]
  simpa only [ite_mul, one_mul, zero_mul] using
    (hasSum_ite_eq 0 (kinetic u)).summable

theorem pureState_kernel {g : Geometry} {j : ℕ} (u : Jet g j) (X Y : Config j) :
    stateKernel (pureState u) X Y = u.1 X * star (u.1 Y) := by
  rw [stateKernel, tsum_eq_single 0]
  · simp [pureState]
  · intro k hk
    simp [pureState, hk]

theorem joinConfig_zero {j : ℕ} (X : Config 0) (Y : Config (j-0)) :
    joinConfig (Nat.zero_le j) X Y = Y := by
  funext k
  change Fin.append X Y (Fin.cast _ k) = Y k
  convert Fin.append_right X Y k using 2
  exact Fin.ext (Nat.zero_add _).symm

theorem coordinateMarginal_vacuum {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) :
    coordinateMarginal (Nat.zero_le j) σ (pureState (vacuumJet g)) := by
  filter_upwards [(vacuum_memLp g).coeFn_toLp] with X hX
  filter_upwards [(vacuum_memLp g).coeFn_toLp] with Y hY
  simp only [joinConfig_zero]
  refine ⟨stateKernel_diagonal_integrable hσ, ?_⟩
  rw [pureState_kernel]
  change _ = ∫ Z : Config j, stateKernel σ Z Z ∂configLaw g j
  rw [stateKernel_diagonal_integral hσ]
  change (vacuum_memLp g).toLp (fun _ => 1) X *
    star ((vacuum_memLp g).toLp (fun _ => 1) Y) = 1
  rw [hX, hY]
  simp

theorem retainedMarginal_vacuum (p : Parameters) (j : ℕ) (σ : State p.geometry j)
    (hσ : stateValid (radius p) univ σ) :
    ∃ ρ : State p.geometry 0, stateValid (radius p) univ ρ ∧ finiteKinetic ρ ∧
      (j : ℝ) * stateKinetic ρ = (0 : ℝ) * stateKinetic σ ∧
        coordinateMarginal (Nat.zero_le j) σ ρ := by
  refine ⟨pureState (vacuumJet p.geometry),
    pureState_valid (vacuumJet_formDomain p.geometry (radius p) univ true)
      (vacuumJet_norm p.geometry), pureState_finiteKinetic _, ?_,
    coordinateMarginal_vacuum (stateValid_spectralStateValid hσ)⟩
  simp [stateKinetic_zero]

theorem retainedMarginal_le_one (p : Parameters) (j : ℕ) (hj : j ≤ 1)
    (i : ℕ) (hi : i ≤ j) (σ : State p.geometry j)
    (hσ : stateValid (radius p) univ σ) (hkin : finiteKinetic σ) :
    ∃ ρ : State p.geometry i, stateValid (radius p) univ ρ ∧ finiteKinetic ρ ∧
      (j : ℝ) * stateKinetic ρ = (i : ℝ) * stateKinetic σ ∧
        coordinateMarginal hi σ ρ := by
  by_cases hij : i = j
  · subst i
    exact retainedMarginal_self p j σ hσ hkin
  · have hi0 : i = 0 := by omega
    subst i
    simpa only [Nat.cast_zero] using retainedMarginal_vacuum p j σ hσ

end SFLean.Full.W.THW025
