module

public import SFLean.Full.Contrib.RESID06.NativeHeat
public import SFLean.W.THW003.Transport
public import SFLean.W.PATH013.Domains
public import SFLean.Full.Challenge.V2.L2Correspondence

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.RESID319
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD
open SFLean.Full.Thermal.Energy
open SFLean.Full.Thermal.Sandwich (ColorGeometry Assignment SectorSpace Hamiltonian)

def labelledGeometry (q : SUPT.Job) (J : ℕ) :
    ColorGeometry (Defs.Paths.Torus (SUPT.length q)) J 0 where
  law := W.THW003.quotientLaw J (SUPT.length q)
  originalRegion := univ
  pairAllowed := fun x y => radius (energy q) < Defs.Paths.torusDistance (SUPT.length q) x y
  region := Fin.elim0
  cutoff := Fin.elim0
  weight := Fin.elim0
  gap := Fin.elim0

def uncoloured (J : ℕ) : Assignment J 0 := fun _ => none

theorem labelledAllowed_eq (q : SUPT.Job) (J : ℕ) :
    Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J) =
      Defs.Paths.allowed J (SUPT.length q) (radius (energy q)) := by
  ext X
  simp [Thermal.Sandwich.colorAllowed, labelledGeometry, uncoloured, Defs.Paths.allowed]

theorem labelledAllowed_measurable (q : SUPT.Job) (J : ℕ) :
    MeasurableSet (Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J)) := by
  rw [labelledAllowed_eq]
  exact (W.PATH013.isOpen_allowed _ _ _).measurableSet

abbrev LabelledSpace (q : SUPT.Job) (J : ℕ) :=
  SectorSpace (labelledGeometry q J) (uncoloured J)

def labelledExtension (q : SUPT.Job) (J : ℕ) :
    LabelledSpace q J →ₗᵢ[ℂ] Scalar (energy q).geometry J :=
  (W.THW003.scalarTransport J (SUPT.length q)).symm.toLinearIsometry.comp
    (Challenge.V2.L2Correspondence.zeroExtensionIsometry
      (labelledGeometry q J).law
      (Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J))
      (labelledAllowed_measurable q J))

def labelledRestriction (q : SUPT.Job) (J : ℕ) :
    Scalar (energy q).geometry J →L[ℂ] LabelledSpace q J :=
  (labelledExtension q J).toContinuousLinearMap.adjoint

def carrierRestriction (q : SUPT.Job) (J : ℕ) :
    RESID06.nativeCarrier q J →L[ℂ] LabelledSpace q J :=
  (labelledRestriction q J).comp (RESID06.nativeCarrier q J).subtypeL

def labelledPotential (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (X : Defs.Paths.Configuration J (SUPT.length q)) : ℝ :=
  -∑ i, W (Defs.Paths.representative J (SUPT.length q) X i)

def labelledKernel (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (X Y : Config J) : ℂ :=
  ((Thermal.Slab.fieldKernel (SUPT.native q).geometry J
    (Thermal.Slab.radius (SUPT.native q)) (Thermal.Slab.beta (SUPT.native q) / 2) W
    (configEquiv J X) (configEquiv J Y)).toReal : ℂ)

def halfTime (q : SUPT.Job) : Defs.Paths.Duration :=
  ⟨1 / (2 * q.T.val), one_div_pos.mpr (mul_pos (by norm_num) q.T.property)⟩

end SFLean.Full.Contrib.RESID319
