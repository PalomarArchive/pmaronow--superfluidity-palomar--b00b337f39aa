module

public import SFLean.W.MGX078.SmoothChart
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import OAI.Analysis.HardSphere.Geometry.CoordinateLine

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.MGX078
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem liftEquiv_direction (N : ℕ) (d : Paths.Direction N) :
    liftEquiv N (Pi.single d.1 (Pi.single d.2 1)) =
      EuclideanSpace.basisFun (Paths.Direction N) ℝ d := by
  ext e
  change ((Pi.single d.1 (Pi.single d.2 (1 : ℝ)) : Operators.Lift N) e.1 e.2) =
    (EuclideanSpace.basisFun (Paths.Direction N) ℝ d) e
  simp only [Pi.single_apply, EuclideanSpace.basisFun_apply]
  by_cases h1 : d.1 = e.1 <;> by_cases h2 : d.2 = e.2 <;>
    simp [h1, h2, Prod.ext_iff, eq_comm]

theorem torusDerivative_flat (N : ℕ) (M : Length) (g : Paths.Configuration N M → ℂ)
    (d : Paths.Direction N) (X : Paths.Configuration N M) :
    Operators.torusDerivative N M g d X =
      Operators.ambientDerivative N (fun Y => g (chartProject N M Y)) d
        (chartRepresentative N M X) := by
  have he := (liftEquiv N).comp_right_fderiv
    (f := fun Y => g (chartProject N M Y)) (x := Operators.representative N M X)
  have hd := congrArg
    (fun A : Operators.Lift N →L[ℝ] ℂ => A (Pi.single d.1 (Pi.single d.2 1))) he
  change Operators.torusDerivative N M g d X =
    (fderiv ℝ (fun Y => g (chartProject N M Y)) (chartRepresentative N M X))
      (liftEquiv N (Pi.single d.1 (Pi.single d.2 1))) at hd
  rw [liftEquiv_direction] at hd
  exact hd

theorem torusDerivative_zero_off_support (N : ℕ) (M : Length)
    (g : Paths.Configuration N M → ℂ) (d : Paths.Direction N)
    {X : Paths.Configuration N M} (hX : X ∉ tsupport g) :
    Operators.torusDerivative N M g d X = 0 := by
  have ht : Tendsto (chartProject N M) (𝓝 (chartRepresentative N M X)) (𝓝 X) := by
    have ht := (continuous_chartProject N M).continuousAt (x := chartRepresentative N M X)
    change Tendsto (chartProject N M) (𝓝 (chartRepresentative N M X))
      (𝓝 (chartProject N M (chartRepresentative N M X))) at ht
    rwa [chartProject_representative] at ht
  have he := (notMem_tsupport_iff_eventuallyEq.mp hX).comp_tendsto ht
  have hd : fderiv ℝ (fun Y => g (chartProject N M Y)) (chartRepresentative N M X) = 0 := by
    have hd := he.fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ (fun Y => g (chartProject N M Y)) (chartRepresentative N M X) =
      fderiv ℝ (fun _ : Operators.Ambient N => (0 : ℂ)) (chartRepresentative N M X) at hd
    exact hd.trans (fderiv_const_apply _)
  rw [torusDerivative_flat]
  change fderiv ℝ (fun Y => g (chartProject N M Y)) (chartRepresentative N M X) _ = 0
  rw [hd, ContinuousLinearMap.zero_apply]

theorem torusDerivative_support_subset (N : ℕ) (M : Length)
    (g : Paths.Configuration N M → ℂ) (d : Paths.Direction N) :
    tsupport (Operators.torusDerivative N M g d) ⊆ tsupport g := by
  apply closure_minimal _ (isClosed_tsupport g)
  intro X hX
  by_contra hn
  exact hX (torusDerivative_zero_off_support N M g d hn)

theorem continuous_torusDerivative (N : ℕ) (M : Length)
    {g : Paths.Configuration N M → ℂ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Operators.Lift N => g (Operators.project N M Y)))
    (d : Paths.Direction N) : Continuous (Operators.torusDerivative N M g d) :=
  OAI.HardSphere.continuous_coordDerivative hg d

theorem descend_derivative (p : Problem) (hp : Valid p)
    {f : Operators.Ambient p.N → ℂ} (hf : HasCompactSupport f)
    (hs : tsupport f ⊆ euclideanDomain p) (d : Paths.Direction p.N) :
    Operators.torusDerivative p.N p.M (descend p.N p.M f) d =
      descend p.N p.M (Operators.ambientDerivative p.N f d) := by
  funext X
  by_cases hX : X ∈ p.domain
  · have hi : chartRepresentative p.N p.M X ∈ openCube p.N p.M :=
      (chartRepresentative_mem p hp hX).1
    have he := (representative_local_identity p.N p.M hi).fun_comp f
    rw [torusDerivative_flat]
    exact congrArg
      (fun A : Operators.Ambient p.N →L[ℝ] ℂ =>
        A (EuclideanSpace.basisFun (Paths.Direction p.N) ℝ d)) he.fderiv_eq
  · have hn : X ∉ tsupport (descend p.N p.M f) :=
      fun h => hX (descend_support_domain p hf hs h)
    rw [torusDerivative_zero_off_support p.N p.M _ d hn]
    have hnf : chartRepresentative p.N p.M X ∉ tsupport f := by
      intro h
      have hd := (hs h).2
      change chartProject p.N p.M (chartRepresentative p.N p.M X) ∈ p.domain at hd
      rw [chartProject_representative] at hd
      exact hX hd
    unfold descend Operators.ambientDerivative
    rw [fderiv_of_notMem_tsupport ℝ hnf, ContinuousLinearMap.zero_apply]

theorem ambientDerivative_tsupport_subset (N : ℕ) (f : Operators.Ambient N → ℂ)
    (d : Paths.Direction N) : tsupport (Operators.ambientDerivative N f d) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ _

end SFLean.Full.W.MGX078
