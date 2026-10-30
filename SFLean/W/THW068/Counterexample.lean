module

public import SFLean.Full.Thermal.Spatial.Penalty

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW068

open Thermal.Energy Thermal.Spatial

theorem vacuumMemLp (g : Geometry) :
    MemLp (fun _ : Config 0 => (1 : ℂ)) 2 (configLaw g 0) := by
  apply (memLp_const_iff (by norm_num) (by norm_num)).2
  exact Or.inr (by simp [configLaw])

def vacuumVector (g : Geometry) : Jet g 0 :=
  ⟨(vacuumMemLp g).toLp (fun _ => (1 : ℂ)), fun d => Fin.elim0 d.1⟩

theorem vacuumVector_domain (g : Geometry) (r : ℝ) :
    vacuumVector g ∈ formDomain g r 0 univ true := by
  apply subset_closure
  refine ⟨fun _ => (1 : ℂ), contDiff_const, ?_, ?_, ?_, ?_, vacuumMemLp g, ?_⟩
  · cases g <;> simp [periodic]
  · cases g with
    | torus L => trivial
    | container U => exact (Set.toFinite _).isCompact
  · intro X hX
    simp [allowed]
  · intro _ π X
    rfl
  · refine ⟨fun d => Fin.elim0 d.1, ?_⟩
    apply Prod.ext
    · rfl
    · funext d
      exact Fin.elim0 d.1

theorem vacuumVector_norm (g : Geometry) : ‖(vacuumVector g).1‖ = 1 := by
  change ‖(vacuumMemLp g).toLp (fun _ => (1 : ℂ))‖ = 1
  rw [Lp.norm_toLp]
  norm_num [eLpNorm_const', configLaw]

def vacuumState (g : Geometry) : State g 0 where
  weight := fun k => if k = 0 then 1 else 0
  vector := fun _ => vacuumVector g

theorem vacuumState_valid (g : Geometry) (r : ℝ) :
    stateValid r univ (vacuumState g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    simp [vacuumState]
    positivity
  · simpa only [vacuumState] using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  · intro k _hk
    exact ⟨vacuumVector_domain g r, vacuumVector_norm g⟩
  · intro k l hk hl hkl
    have hk0 : k = 0 := by
      by_contra h
      simp [vacuumState, h] at hk
    have hl0 : l = 0 := by
      by_contra h
      simp [vacuumState, h] at hl
    exact (hkl (hk0.trans hl0.symm)).elim

theorem vacuumState_finiteKinetic (g : Geometry) : finiteKinetic (vacuumState g) := by
  simp [finiteKinetic, kinetic]

theorem vacuumState_functional (p : Parameters) (W : Point → ℝ) :
    functional p W (vacuumState p.geometry) = 0 := by
  have hS : entropy (vacuumState p.geometry) = 0 := by
    unfold entropy entropyMass
    have hterms : (fun k => ENNReal.ofReal
        (-(vacuumState p.geometry).weight k * Real.log ((vacuumState p.geometry).weight k))) =
        fun _ => (0 : ℝ≥0∞) := by
      funext k
      by_cases hk : k = 0 <;> simp [vacuumState, hk]
    rw [hterms]
    simp
  simp [functional, stateKinetic, kinetic, expect, particleSum, hS]

theorem siteValid_origin (g : Geometry) : siteValid g (0 : Site) := by
  cases g with
  | torus L =>
    intro c
    exact ⟨le_rfl, by simpa using L.property⟩
  | container U => trivial

theorem shellPenalty_error_nonneg (p : Parameters) (b a B E : ℝ)
    (hp : ShellPenaltyStatement p b a B E) : 0 ≤ E * p.alpha := by
  have hA : sitesValid p.geometry {0} := by
    intro v hv'
    have hv0 : v = 0 := Finset.mem_singleton.mp hv'
    exact hv0 ▸ siteValid_origin p.geometry
  obtain ⟨O, m, _, _, hineq⟩ := hp {0} (Finset.singleton_nonempty 0) hA 0
    (Nat.zero_le _) (fun _ => 0) ⟨measurable_const, by simp⟩
    (vacuumState p.geometry) (vacuumState_valid _ _) (vacuumState_finiteKinetic _)
    0 le_rfl
  norm_num [expect, cellCount, particleSum, vacuumState_functional, freeEnergy_vacuum]
    at hineq
  nlinarith

def counterexampleParameters : Parameters where
  geometry := .torus ⟨100, by norm_num⟩
  N := 1
  alpha := 1
  T := 1

theorem counterexampleParameters_valid : parametersValid counterexampleParameters := by
  apply parametersValid_of_geometry
  · refine ⟨⟨100, by norm_num, by norm_num [counterexampleParameters]⟩, ?_⟩
    norm_num [counterexampleParameters, size]
  · norm_num [counterexampleParameters]
  · norm_num [counterexampleParameters]
  · norm_num [counterexampleParameters]

theorem shellPenalty_counterexample :
    ¬ ShellPenaltyStatement counterexampleParameters 1 1 1 (-1) := by
  intro hp
  have h := shellPenalty_error_nonneg counterexampleParameters 1 1 1 (-1) hp
  norm_num [counterexampleParameters] at h

end SFLean.Full.W.THW068
