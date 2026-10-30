module

public import SFLean.Full.Thermal.Energy.Comparisons

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Thermal.Energy

def oldSymmetric (g : Geometry) (j : ℕ) (u : Scalar g j) : Prop :=
  ∀ n (h : j = n+1) (π : Equiv.Perm (Fin n)),
    (fun X : Config (n+1) => u (Fin.cons (X 0) (fun i => Fin.tail X (π i)) ∘ Fin.cast h))
      =ᵐ[configLaw g (n+1)] (fun X => u (X ∘ Fin.cast h))

def PlaneWaveInsertionStatement (p : Parameters) (j : ℕ)
    (f : FrameData p.geometry j) (w : Orbital) : Prop :=
  ∀ n (hj : j = n+1), ∀ k ∈ f.frequencies, ∀ u : Scalar p.geometry (j-1),
    ∀ᵐ Y ∂configLaw p.geometry (n+1),
      f.insertion k u (Y ∘ Fin.cast hj) =
        u (Fin.tail Y ∘ Fin.cast (by omega : j-1 = n)) *
        (normalizedOrbital p.geometry (radius p) w (Fin.tail Y) (Y 0) : ℂ) *
        Complex.exp (Complex.I * ((∑ c, k c * Y 0 c : ℝ) : ℂ))

def FrameEnergyStatement (p : Parameters) (j : ℕ) (f : FrameData p.geometry j)
    (Cins : ℝ) : Prop :=
  ∀ W, boundedField W → ∀ u ∈ formDomain p.geometry (radius p) (j-1) univ true,
    ∀ k ∈ f.frequencies,
      ∃ v ∈ formDomain p.geometry (radius p) j univ false,
        v.1 = f.insertion k u.1 ∧ oldSymmetric p.geometry j v.1 ∧ ‖v.1‖ = ‖u.1‖ ∧
        fieldEnergy W v ≤ fieldEnergy W u + (Cins*p.alpha+1)*‖u.1‖^2

def FourierFrameStatement (p : Parameters) (Cins Cf : ℝ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ 2*p.N → ∃ f : FrameData p.geometry j, ∃ Cframe : ℝ,
    0 < Cframe ∧ size p.geometry*Cframe/Cf ≤ (f.frequencies.card : ℝ) ∧
    FrameBoundStatement p j f Cframe ∧ FrameEnergyStatement p j f Cins

def FrameRatioStatement (p : Parameters) (Cins Cf : ℝ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ 2*p.N → ∀ W, boundedField W →
    ENNReal.ofReal (size p.geometry) * ENNReal.ofReal (Real.exp (-(Cins*p.alpha+1)/p.T)) *
      partition p (j-1) W ≤ ENNReal.ofReal (Cf*(j : ℝ)) * partition p j W

def InsertionPartitionStatement (p : Parameters) (Cins Cf : ℝ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ 2*p.N → ∀ W, boundedField W →
    partitionValid p j W ∧ partitionValid p (j-1) W ∧
      Real.exp (-(Cins*p.alpha+1+p.T*max (Real.log (Cf*(j : ℝ)/size p.geometry)) 0)/p.T) *
        (partition p (j-1) W).toReal ≤ (partition p j W).toReal

def FormJensenStatement : Prop :=
  ∀ (g : Geometry) (j : ℕ) (D : Set (Jet g j)) (q : Jet g j → ℝ)
    (e : ℕ → ℝ) (v : ℕ → Jet g j),
    Orthonormal ℂ (fun k => (v k).1) →
    (∀ k, v k ∈ D ∧ q (v k) = e k) →
    (∀ u ∈ D, ‖u.1‖=1 → HasSum (fun k => ‖inner ℂ (v k).1 u.1‖^2) 1 ∧
      Summable (fun k => e k*‖inner ℂ (v k).1 u.1‖^2) ∧
      ∑' k, e k*‖inner ℂ (v k).1 u.1‖^2 = q u) →
    ∀ T, 0 < T → ∀ u ∈ D, ‖u.1‖=1 →
      ENNReal.ofReal (Real.exp (-q u/T)) ≤
        ∑' k, ENNReal.ofReal (Real.exp (-e k/T)*‖inner ℂ (v k).1 u.1‖^2)

theorem rawIncrement_from_partition (p : Parameters) (Cins Cf : ℝ)
    (hT : 0 < p.T) (h : InsertionPartitionStatement p Cins Cf) :
    RawIncrementStatement p Cins Cf := by
  intro j hj hmax W hW
  obtain ⟨hZj, hZold, hr⟩ := h j hj hmax W hW
  have hposOld : 0 < (partition p (j-1) W).toReal := ENNReal.toReal_pos hZold.1 hZold.2
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hposOld) hr
  rw [Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hposOld), Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hT.le
  rw [freeEnergy, ite_eq_left hZj, freeEnergy, ite_eq_left hZold]
  have heq : p.T * (-(Cins*p.alpha+1+p.T*max (Real.log (Cf*(j : ℝ)/size p.geometry)) 0)/p.T) =
      -(Cins*p.alpha+1+p.T*max (Real.log (Cf*(j : ℝ)/size p.geometry)) 0) := by
    field_simp
  nlinarith

end SFLean.Full.Thermal.Energy
