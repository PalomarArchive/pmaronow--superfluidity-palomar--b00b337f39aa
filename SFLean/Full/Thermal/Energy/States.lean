module

public import SFLean.Full.Thermal.Energy.Geometry
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Thermal.Energy

def levelSup {g : Geometry} {j : ℕ} (q : Jet g j → ℝ)
    (E : Submodule ℂ (Jet g j)) : EReal :=
  sSup {e | ∃ u ∈ E, ‖u.1‖ = 1 ∧ e = (q u : EReal)}

def minmaxOn {g : Geometry} {j : ℕ} (D : Set (Jet g j)) (q : Jet g j → ℝ)
    (k : ℕ) : EReal :=
  sInf {e | ∃ E : Submodule ℂ (Jet g j), FiniteDimensional ℂ E ∧
    Module.finrank ℂ E = k + 1 ∧ (E : Set (Jet g j)) ⊆ D ∧ e = levelSup q E}

def spectralLevel (g : Geometry) (r : ℝ) (j : ℕ) (W : Point → ℝ) (k : ℕ) : EReal :=
  minmaxOn (formDomain g r j univ true) (fieldEnergy W) k

def heatWeight (T : ℝ) (e : EReal) : ℝ≥0∞ :=
  if e = ⊤ then 0 else if e = ⊥ then ⊤ else ENNReal.ofReal (Real.exp (-e.toReal / T))

def partition (p : Parameters) (j : ℕ) (W : Point → ℝ) : ℝ≥0∞ :=
  if j = 0 then 1 else ∑' k, heatWeight p.T (spectralLevel p.geometry (radius p) j W k)

def partitionValid (p : Parameters) (j : ℕ) (W : Point → ℝ) : Prop :=
  partition p j W ≠ 0 ∧ partition p j W ≠ ⊤

def freeEnergy (p : Parameters) (j : ℕ) (W : Point → ℝ) : ℝ :=
  if partitionValid p j W then -p.T * Real.log (partition p j W).toReal else 0

structure State (g : Geometry) (j : ℕ) where
  weight : ℕ → ℝ
  vector : ℕ → Jet g j

def spectralStateValid {g : Geometry} {j : ℕ} (σ : State g j) : Prop :=
  (∀ k, 0 ≤ σ.weight k) ∧ HasSum σ.weight 1 ∧
  (∀ k, 0 < σ.weight k → ‖(σ.vector k).1‖ = 1) ∧
  ∀ k l, 0 < σ.weight k → 0 < σ.weight l → k ≠ l →
    inner ℂ (σ.vector k).1 (σ.vector l).1 = 0

def stateValid {g : Geometry} {j : ℕ} (r : ℝ) (O : Set Point) (σ : State g j) : Prop :=
  (∀ k, 0 ≤ σ.weight k) ∧ HasSum σ.weight 1 ∧
  (∀ k, 0 < σ.weight k → σ.vector k ∈ formDomain g r j O true ∧ ‖(σ.vector k).1‖ = 1) ∧
  ∀ k l, 0 < σ.weight k → 0 < σ.weight l → k ≠ l →
    inner ℂ (σ.vector k).1 (σ.vector l).1 = 0

def finiteKinetic {g : Geometry} {j : ℕ} (σ : State g j) : Prop :=
  Summable (fun k => σ.weight k * kinetic (σ.vector k))

def stateKinetic {g : Geometry} {j : ℕ} (σ : State g j) : ℝ :=
  ∑' k, σ.weight k * kinetic (σ.vector k)

def entropyMass {g : Geometry} {j : ℕ} (σ : State g j) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (-σ.weight k * Real.log (σ.weight k))

def finiteEntropy {g : Geometry} {j : ℕ} (σ : State g j) : Prop := entropyMass σ ≠ ⊤

def entropy {g : Geometry} {j : ℕ} (σ : State g j) : ℝ := (entropyMass σ).toReal

def positionLaw {g : Geometry} {j : ℕ} (σ : State g j) : Measure (Config j) :=
  (configLaw g j).withDensity (fun X => ∑' k, ENNReal.ofReal (σ.weight k * ‖(σ.vector k).1 X‖ ^ 2))

def expect {g : Geometry} {j : ℕ} (σ : State g j) (f : Config j → ℝ) : ℝ :=
  ∫ X, f X ∂positionLaw σ

def functional (p : Parameters) {j : ℕ} (W : Point → ℝ) (σ : State p.geometry j) : ℝ :=
  stateKinetic σ - expect σ (particleSum W) - p.T * entropy σ

def statePair {g : Geometry} {j : ℕ} (σ : State g j) (u v : Scalar g j) : ℂ :=
  ∑' k, (σ.weight k : ℂ) * inner ℂ u (σ.vector k).1 * inner ℂ (σ.vector k).1 v

structure ThermalData (g : Geometry) where
  eigenjet : (j : ℕ) → (Point → ℝ) → ℕ → Jet g j

def gibbs (p : Parameters) (d : ThermalData p.geometry) (j : ℕ) (W : Point → ℝ) : State p.geometry j where
  vector := d.eigenjet j W
  weight := fun k => if j = 0 then (if k = 0 then 1 else 0) else
    (heatWeight p.T (spectralLevel p.geometry (radius p) j W k)).toReal /
      (partition p j W).toReal

def formPair {g : Geometry} {j : ℕ} (W : Point → ℝ) (v u : Jet g j) : ℂ :=
  (∑ p : Direction j, inner ℂ (v.2 p) (u.2 p)) -
    ∫ X, (particleSum W X : ℂ) * star (v.1 X) * u.1 X ∂configLaw g j

def weakEigenvector (g : Geometry) (r : ℝ) (j : ℕ) (W : Point → ℝ)
    (e : ℝ) (u : Jet g j) : Prop :=
  u ∈ formDomain g r j univ true ∧
    ∀ v ∈ formDomain g r j univ true, formPair W v u = (e : ℂ) * inner ℂ v.1 u.1

def gibbsValid (p : Parameters) (d : ThermalData p.geometry) (j : ℕ) (W : Point → ℝ) : Prop :=
  partitionValid p j W ∧ stateValid (radius p) univ (gibbs p d j W) ∧
    finiteKinetic (gibbs p d j W) ∧ finiteEntropy (gibbs p d j W)

def equilibriumLaw (p : Parameters) (d : ThermalData p.geometry) : Measure (Config p.N) :=
  positionLaw (gibbs p d p.N (fun _ => 0))

theorem partition_vacuum (p : Parameters) (W : Point → ℝ) : partition p 0 W = 1 := by
  simp [partition]

theorem freeEnergy_vacuum (p : Parameters) (W : Point → ℝ) : freeEnergy p 0 W = 0 := by
  simp [freeEnergy, partitionValid, partition]

end SFLean.Full.Thermal.Energy
