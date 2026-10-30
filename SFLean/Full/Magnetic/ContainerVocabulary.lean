module

public import SFLean.Full.Magnetic.KernelNodes

@[expose] public section

/-! Concrete physical partitions, tensor curvatures, and the frozen Bose law. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Magnetic
open SFLean.Full.Defs

structure Gas where
  N : ℕ
  L : Length
  exclusion : ℝ
  shape : Set R3
  temperature : Operators.Temperature

def ValidGas (g : Gas) : Prop :=
  1 ≤ g.N ∧ 0 < g.exclusion ∧ IsOpen g.shape ∧ Bornology.IsBounded g.shape ∧
    g.shape.Nonempty ∧ (Paths.containerAllowed g.N g.L g.exclusion g.shape).Nonempty

def beta (g : Gas) : Duration := ⟨g.temperature.val⁻¹, inv_pos.mpr g.temperature.property⟩

def container (g : Gas) : Set R3 := Operators.dilate g.L g.shape

def gasDomain (g : Gas) : Set (Operators.ContainerJet g.N) :=
  Operators.containerFormDomain g.N (container g) g.exclusion

def gasLaw (g : Gas) : Measure (Paths.ContainerSample g.N) :=
  Paths.containerBose g.N g.L g.exclusion g.shape (beta g)

def rawGasLaw (g : Gas) : Measure (Paths.ContainerSample g.N) :=
  Paths.rawContainerBose g.N g.L g.exclusion g.shape (beta g)

def inertiaDensity {N : ℕ} (center : R3) (X : Operators.Ambient N)
    (i j : Fin 3) : ℝ :=
  (1/2 : ℝ) * ∑ k : Fin N,
    (‖Operators.position X k - center‖^2 * (if i=j then 1 else 0) -
      (Operators.position X k - center) i * (Operators.position X k - center) j)

def integratedInertia (g : Gas) (center : R3) (s : Paths.ContainerSample g.N) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (beta g).val * ∫ t, inertiaDensity center (startAmbient (s.2 t)) i j ∂timeLaw

def containerCoefficient {N : ℕ} (center field : R3) (X : Operators.Ambient N)
    (d : Paths.Direction N) : ℝ :=
  (1/2 : ℝ) * Paths.cross3 field (Operators.position X d.1 - center) d.2

def containerMagneticIntegrand {N : ℕ} (center field : R3)
    (v u : Operators.ContainerJet N) (X : Operators.Ambient N) : ℂ :=
  ∑ d : Paths.Direction N,
    star (-Complex.I * Operators.gradient v d X -
      (containerCoefficient center field X d : ℂ) * Operators.scalar v X) *
    (-Complex.I * Operators.gradient u d X -
      (containerCoefficient center field X d : ℂ) * Operators.scalar u X)

def containerMagneticPair {N : ℕ} (center field : R3) (v u : Operators.ContainerJet N) : ℂ :=
  ∫ X, containerMagneticIntegrand center field v u X ∂Operators.ambientLaw N

def containerMagneticEnergy {N : ℕ} (center field : R3) (u : Operators.ContainerJet N) : ℝ :=
  (containerMagneticPair center field u u).re

def rotatingVectorPair {N : ℕ} (center field : R3) (v u : Operators.ContainerJet N) : ℂ :=
  Operators.kineticPair v u - Operators.angularPair field center v u

def rotatingVectorEnergy {N : ℕ} (center field : R3) (u : Operators.ContainerJet N) : ℝ :=
  Operators.kinetic u - (Operators.angularPair field center u u).re

def rotatingPartition (g : Gas) (center field : R3) : ℝ≥0∞ :=
  Operators.partition Operators.scalar (gasDomain g) (rotatingVectorEnergy center field) g.temperature

def magneticPartition (g : Gas) (center field : R3) : ℝ≥0∞ :=
  Operators.partition Operators.scalar (gasDomain g) (containerMagneticEnergy center field) g.temperature

def rotatingEnergy (g : Gas) (center field : R3) : ℝ :=
  Operators.freeEnergy g.temperature (rotatingPartition g center field)

def magneticEnergy (g : Gas) (center field : R3) : ℝ :=
  Operators.freeEnergy g.temperature (magneticPartition g center field)

def inertiaTensor (g : Gas) (center : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => - fderiv ℝ (fun w => fderiv ℝ (rotatingEnergy g center) w) 0
    (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)

def magneticHessian (g : Gas) (center : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => fderiv ℝ (fun w => fderiv ℝ (magneticEnergy g center) w) 0
    (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)

def classicalTensor (g : Gas) (center : R3) : Matrix (Fin 3) (Fin 3) ℝ := by
  classical
  exact fun i j => Operators.gibbsExpectation (Operators.ambientLaw g.N) (gasDomain g)
    Operators.kinetic Operators.kineticPair g.temperature
    ((Operators.containerAllowed g.N (container g) g.exclusion).indicator
      (fun X => inertiaDensity center X i j))

def areaCovariance (g : Gas) (center : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Paths.covariance (gasLaw g) (Paths.area g.N center)

def areaVariance (g : Gas) (center n : R3) : ℝ :=
  Paths.variance (gasLaw g) (Paths.directionalArea g.N center n)

def rotationIntegrand (g : Gas) (center field : R3) (s : Paths.ContainerSample g.N) : ℂ :=
  Complex.exp (-Complex.I * (inner ℝ field (Paths.area g.N center s) : ℂ) +
    ((1/2 : ℝ) * Paths.rayleigh (integratedInertia g center s) field : ℝ))

def magneticIntegrandPath (g : Gas) (center field : R3) (s : Paths.ContainerSample g.N) : ℂ :=
  Complex.exp (-Complex.I * (inner ℝ field (Paths.area g.N center s) : ℂ))

def centrifugalPotential {N : ℕ} (center field : R3) (X : Operators.Ambient N) : ℝ :=
  -(1/4 : ℝ) * ∑ k : Fin N, ‖Paths.cross3 field (Operators.position X k - center)‖^2

def translatedDomain (g : Gas) (M : Length) (offset : R3) : Set (Paths.Configuration g.N M) :=
  Paths.projectConfiguration g.N M ''
    ((fun X : Paths.Start g.N => fun i => X i + offset) ''
      Paths.containerAllowed g.N g.L g.exclusion g.shape)

def embeddedProblem (g : Gas) (M : Length) (offset center field : R3)
    (rotating : Bool) (b R : ℝ) : Problem where
  N := g.N
  M := M
  domain := translatedDomain g M offset
  center := center + offset
  field := field
  potential := fun X => if rotating then centrifugalPotential center field
    (startAmbient (fun i => Paths.representative g.N M X i - offset)) else 0
  bound := b
  radius := R

def containerKernel (g : Gas) (center field : R3) (rotating : Bool) (t : Duration)
    (X Y : Paths.Start g.N) : ℂ := by
  classical
  exact ∫ x, (Paths.containerSurvives g.N g.L g.exclusion g.shape).indicator
    (fun x => Complex.exp (-Complex.I * (inner ℝ field (euclideanArea center x) : ℂ) -
      ((t.val * ∫ s, (if rotating then centrifugalPotential center field (startAmbient (x s))
        else 0) ∂timeLaw : ℝ) : ℂ))) x ∂Paths.euclideanBridge g.N t X Y

def containerSymKernel (g : Gas) (center field : R3) (rotating : Bool) (t : Duration)
    (X Y : Paths.Start g.N) : ℂ :=
  (g.N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin g.N),
    containerKernel g center field rotating t X (fun i => Y (σ i))

def containerDiagonal (g : Gas) (center field : R3) (rotating : Bool) : ℂ :=
  ∫ X in Paths.containerAllowed g.N g.L g.exclusion g.shape,
    containerSymKernel g center field rotating (beta g) X X ∂Paths.configurationLebesgue g.N

def PositivePartition (z : ℝ≥0∞) : Prop := z ≠ 0 ∧ z ≠ ⊤

def TensorNonnegative (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  A.IsSymm ∧ ∀ n : R3, 0 ≤ Paths.rayleigh A n

end SFLean.Full.Magnetic
