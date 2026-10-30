module

public import SFLean.Full.Contrib.RESID313.Native
public import SFLean.W.CMM24.FieldOperator

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.W.RESID313
open SFLean.Full.Contrib.CMM SFLean.Full.Contrib.RESID313
open SFLean.Full.Thermal.Sandwich SFLean.Full.Fix2.SAND

theorem linked_domain (a : Application) (D : SectorData (d := 3) a.geometry)
    {J : Type} (K L : Hamiltonian (Colored a) J) (hK : ColorHeatLinked a D K)
    (M : ColorMaps a) (G : Colored a →L[ℂ] Colored a)
    (hTilt : TiltedForm K L M.A G (Thermal.Slab.delta a.q)) (f : Colored a) :
    (∀ σ, (colorInclusion a) f σ ∈ formDomain (D.K σ)) ↔ f ∈ formDomain L := by
  rw [hTilt.1, (hK.2.1).1 f]
  exact (SDX035.finiteSumHamiltonian_domain D.K ((colorInclusion a) f)).symm

theorem linked_field_energy (a : Application) (ha : a.Valid)
    (M : ColorMaps a) (hM : MapsLinked a M)
    (G : Colored a →L[ℂ] Colored a) (hG : GradientLinked a G) (f : Colored a) :
    (inner ℂ f (fieldOperator M.A G (Thermal.Slab.delta a.q) f)).re =
      ∑ σ, ∫ X, (∑ i, field a (X i)) * ‖((colorInclusion a) f σ) X‖^2
        ∂Contrib.CMM24.sectorLaw a σ := by
  rw [← (colorInclusion a).inner_map_map, PiLp.inner_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have hr : (∫ X, (inner ℂ (((colorInclusion a) f σ) X)
      (((colorInclusion a) (fieldOperator M.A G (Thermal.Slab.delta a.q) f) σ) X)).re
        ∂Contrib.CMM24.sectorLaw a σ) =
      (inner ℂ ((colorInclusion a) f σ)
        ((colorInclusion a) (fieldOperator M.A G (Thermal.Slab.delta a.q) f) σ)).re := by
    rw [L2.inner_def]
    exact integral_re (L2.integrable_inner (𝕜 := ℂ) ((colorInclusion a) f σ)
      ((colorInclusion a) (fieldOperator M.A G (Thermal.Slab.delta a.q) f) σ))
  rw [← hr]
  apply integral_congr_ae
  filter_upwards [CMM24.fieldOperator_formula a ha M hM G hG f σ] with X hX
  rw [hX]
  simp only [RCLike.inner_apply, starRingEnd_apply]
  have hz (r : ℝ) (z : ℂ) : (star z * ((r : ℂ) * z)).re = r * ‖z‖^2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    ring
  exact (congrArg Complex.re (mul_comm _ _)).trans (hz _ _)

theorem linked_value (a : Application) (ha : a.Valid)
    (D : SectorData (d := 3) a.geometry) {J : Type}
    (K L : Hamiltonian (Colored a) J) (hK : ColorHeatLinked a D K)
    (M : ColorMaps a) (hM : MapsLinked a M)
    (G : Colored a →L[ℂ] Colored a) (hG : GradientLinked a G)
    (hTilt : TiltedForm K L M.A G (Thermal.Slab.delta a.q))
    (f : Colored a) (hf : f ∈ formDomain L) :
    (∑ σ, sectorValue a (field a) D σ ((colorInclusion a) f σ)) = formValue L f := by
  have hfK : f ∈ formDomain K := hTilt.1 ▸ hf
  have hfD := (hK.2.1).1 f |>.mp hfK
  have hpair := (hK.2.1).2 f hfK f hfK
  rw [SDX035.finiteSumHamiltonian_pair D.K hfD hfD] at hpair
  have hv : formValue K f = ∑ σ, formValue (D.K σ) ((colorInclusion a) f σ) := by
    exact (congrArg Complex.re hpair).trans (Complex.re_sum _ _)
  unfold sectorValue
  rw [Finset.sum_sub_distrib, ← hv, ← linked_field_energy a ha M hM G hG f]
  exact (congrArg Complex.re (hTilt.2 f hfK f hfK)).symm

end SFLean.Full.W.RESID313
