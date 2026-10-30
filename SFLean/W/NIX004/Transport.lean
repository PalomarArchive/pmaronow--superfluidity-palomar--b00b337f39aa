module

public import SFLean.Full.Normal.FrameNodes
public import SFLean.W.OPW001.NamedLaw
public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.NIX004
open SFLean.Full.Operators SFLean.Full.Normal

/-- Probability Haar measure on the three-dimensional torus. -/
abbrev probabilityLaw (L : Length) : Measure (Torus L) :=
  Measure.pi (fun _ : Fin 3 => @AddCircle.haarAddCircle L.val ⟨L.property⟩)

def circleScale (L : Length) : UnitAddCircle ≃ᵐ AddCircle L.val :=
  (AddCircle.homeomorphAddCircle 1 L.val one_ne_zero L.property.ne').toMeasurableEquiv

def torusScale (L : Length) : UnitAddTorus (Fin 3) ≃ᵐ Torus L :=
  MeasurableEquiv.piCongrRight (fun _ : Fin 3 => circleScale L)

theorem circleScale_preserving (L : Length) :
    MeasurePreserving (circleScale L) AddCircle.haarAddCircle
      (@AddCircle.haarAddCircle L.val ⟨L.property⟩) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  exact (AddCircle.equivAddCircle 1 L.val one_ne_zero L.property.ne').toAddMonoidHom.measurePreserving
    (AddCircle.continuous_equivAddCircle 1 L.val one_ne_zero L.property.ne')
    (AddCircle.equivAddCircle 1 L.val one_ne_zero L.property.ne').surjective (by simp)

theorem torusScale_preserving (L : Length) :
    MeasurePreserving (torusScale L) (probabilityLaw ⟨1, zero_lt_one⟩) (probabilityLaw L) :=
  measurePreserving_pi _ _ (fun _ => circleScale_preserving L)

theorem singleLaw_eq_smul (L : Length) :
    singleLaw L = ENNReal.ofReal (L.val ^ 3) • probabilityLaw L := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  have hc : circleLaw L = ENNReal.ofReal L.val • AddCircle.haarAddCircle := by
    rw [SFLean.Full.W.OPW001.circleLaw_eq, AddCircle.volume_eq_smul_haarAddCircle]
  let : IsFiniteMeasure (circleLaw L) := by
    rw [SFLean.Full.W.OPW001.circleLaw_eq]
    infer_instance
  unfold singleLaw
  apply Measure.pi_eq
  intro s hs
  simp only [probabilityLaw, Measure.smul_apply, smul_eq_mul, Measure.pi_pi, hc,
    Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow L.property.le]

theorem character_eq_product (L : Length) (p : Fin 3 → ℤ) (y : Torus L) :
    character L p y = ∏ c, fourier (p c) (y c) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  have ht (c : Fin 3) : fourier (p c) (y c) =
      Complex.exp (Complex.I * ((momentum L p c *
        (AddCircle.equivIco L.val 0 (y c)).val : ℝ) : ℂ)) := by
    have he : (((AddCircle.equivIco L.val 0 (y c)).val : ℝ) : AddCircle L.val) = y c :=
      AddCircle.coe_equivIco
    nth_rw 1 [← he]
    rw [fourier_coe_apply]
    congr 1
    simp only [momentum, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_intCast]
    ring
  simp_rw [ht]
  rw [← Complex.exp_sum]
  unfold character
  congr 1
  simp only [Complex.ofReal_sum, Finset.mul_sum]

theorem fourier_circleScale (L : Length) (p : ℤ) (x : UnitAddCircle) :
    fourier p (circleScale L x) = fourier p x := by
  induction x using Quotient.inductionOn with
  | h x =>
    change fourier p ((x * (1⁻¹ * L.val) : ℝ) : AddCircle L.val) =
      fourier p (x : UnitAddCircle)
    simp only [inv_one, one_mul, fourier_coe_apply, Complex.ofReal_mul,
      Complex.ofReal_one, div_one]
    congr 1
    field_simp [Complex.ofReal_ne_zero.mpr L.property.ne']

theorem character_torusScale (L : Length) (p : Fin 3 → ℤ)
    (x : UnitAddTorus (Fin 3)) :
    character L p (torusScale L x) = UnitAddTorus.mFourier p x := by
  rw [character_eq_product]
  change (∏ c, fourier (p c) (circleScale L (x c))) = ∏ c, fourier (p c) (x c)
  simp_rw [fourier_circleScale]

end SFLean.Full.W.NIX004
