module

public import SFLean.W.CRM10.Coordinates
public import SFLean.W.F2SAN006.Support
public import SFLean.W.F2OP008.Transport
public import SFLean.W.F2OP008.KernelBounds

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CRM10
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.CRM

attribute [local irreducible] SFLean.Full.Thermal.Slab.labelledKernel

theorem toStart_measurable (j : ℕ) : Measurable (Contrib.ARM.toStart (j := j)) := by
  unfold Contrib.ARM.toStart
  fun_prop

theorem labelled_split_config (hs : ConfigurationLawStatement)
    (U : Set Point) (hg : geometryValid (.container U))
    (r : ℝ) (j : ℕ) (t : ℝ) (ht : 0 < t) (X Y : Config j) :
    (∫⁻ Z : Config j,
      Thermal.Slab.labelledKernel (pathGeometry (.container U)) j r (t/2)
        (Contrib.ARM.toStart X) (Contrib.ARM.toStart Z) *
      Thermal.Slab.labelledKernel (pathGeometry (.container U)) j r (t/2)
        (Contrib.ARM.toStart Z) (Contrib.ARM.toStart Y) ∂configLaw (.container U) j) =
      Thermal.Slab.labelledKernel (pathGeometry (.container U)) j r t
        (Contrib.ARM.toStart X) (Contrib.ARM.toStart Y) := by
  have hopen : IsOpen (Thermal.Slab.physicalRegion (pathGeometry (.container U))) :=
    hg.1.1.preimage (PiLp.continuous_ofLp 2 _)
  have hm := F2SAN006.measurable_labelledKernel (pathGeometry (.container U)) j r (t/2) hopen
  have hprod : Measurable (fun Z : Defs.Paths.Start j =>
      Thermal.Slab.labelledKernel (pathGeometry (.container U)) j r (t/2)
        (Contrib.ARM.toStart X) Z *
      Thermal.Slab.labelledKernel (pathGeometry (.container U)) j r (t/2)
        Z (Contrib.ARM.toStart Y)) := hm.of_uncurry_left.mul hm.of_uncurry_right
  rw [← lintegral_map hprod (toStart_measurable j), hs U j]
  simpa only [add_halves] using
    F2SAN006.labelled_split (pathGeometry (.container U)) j r (t/2) (t/2)
      hopen (half_pos ht) (half_pos ht) (Contrib.ARM.toStart X) (Contrib.ARM.toStart Y)

theorem splitKernel_ofReal (hb : NativeKernelBoundsStatement) (hs : ConfigurationLawStatement)
    (U : Set Point) (hg : geometryValid (.container U))
    (r : ℝ) (j : ℕ) (t : ℝ) (hr : 0 < r) (ht : 0 < t) (X Y : Config j) :
    ENNReal.ofReal (splitKernel (.container U) (zeroKernel (.container U))
      r j (fun _ => 0) t X Y) =
      Thermal.Slab.labelledKernel (pathGeometry (.container U)) j r t
        (Contrib.ARM.toStart X) (Contrib.ARM.toStart Y) := by
  obtain ⟨hf, hm, _⟩ := hb U hg r j (t/2) hr (half_pos ht)
  have hfFull := (hb U hg r j t hr ht).1 X Y
  let F : Config j → ℝ≥0∞ := fun Z =>
    Thermal.Slab.labelledKernel (pathGeometry (.container U)) j r (t/2)
      (Contrib.ARM.toStart X) (Contrib.ARM.toStart Z) *
    Thermal.Slab.labelledKernel (pathGeometry (.container U)) j r (t/2)
      (Contrib.ARM.toStart Z) (Contrib.ARM.toStart Y)
  have hopen : IsOpen (Thermal.Slab.physicalRegion (pathGeometry (.container U))) :=
    hg.1.1.preimage (PiLp.continuous_ofLp 2 _)
  have hk := F2SAN006.measurable_labelledKernel (pathGeometry (.container U)) j r (t/2) hopen
  have hF : Measurable F :=
    (hk.of_uncurry_left.comp (toStart_measurable j)).mul
      (hk.of_uncurry_right.comp (toStart_measurable j))
  have hsplit : (∫⁻ Z, F Z ∂configLaw (.container U) j) =
      Thermal.Slab.labelledKernel (pathGeometry (.container U)) j r t
        (Contrib.ARM.toStart X) (Contrib.ARM.toStart Y) :=
    labelled_split_config hs U hg r j t ht X Y
  have hi : Integrable (fun Z => (zeroKernel (.container U)).labelled r j (fun _ => 0)
      (t/2) X Z * (zeroKernel (.container U)).labelled r j (fun _ => 0) (t/2) Z Y)
      (configLaw (.container U) j) := by
    have h := integrable_toReal_of_lintegral_ne_top hF.aemeasurable
      (hsplit ▸ hfFull)
    simpa only [F, ENNReal.toReal_mul, zeroKernel] using h
  rw [splitKernel, ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ =>
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  simp_rw [zeroKernel, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (hf _ _)]
  exact hsplit

theorem symmetricKernel_flat (U : Set Point) (j : ℕ) (r t : ℝ) (ht : 0 < t)
    (X Y : Config j) :
    Thermal.Slab.symmetricKernel (pathGeometry (.container U)) j r t
      (Contrib.ARM.toStart X) (Contrib.ARM.toStart Y) =
    Fix2.OP.containerKernelMass j (WithLp.ofLp ⁻¹' U) r ⟨t, ht⟩
      (flatEquiv j X) (flatEquiv j Y) := by
  have htime : Thermal.Slab.duration t = ⟨t, ht⟩ := by
    apply Subtype.ext
    simp only [Thermal.Slab.duration, ite_eq_left ht]
  unfold Thermal.Slab.symmetricKernel Fix2.OP.containerKernelMass
  simp only [Thermal.Slab.labelledKernel, Thermal.Slab.freeBridge, pathGeometry,
    F2SAN006.survival_container, htime]
  rfl

theorem fullTrace_eq_diagonal (hb : NativeKernelBoundsStatement) (hs : ConfigurationLawStatement)
    (p : Parameters) (U : Set Point) (hgeom : p.geometry = .container U)
    (hg : geometryValid (.container U)) (hr : 0 < radius p) (hT : 0 < p.T) (j : ℕ) :
    fullTrace p j = ∫⁻ X, Fix2.OP.containerKernelMass j (WithLp.ofLp ⁻¹' U)
      (radius p) ⟨p.T⁻¹, inv_pos.mpr hT⟩ X X ∂Operators.ambientLaw j := by
  have ht : 0 < p.T⁻¹ := inv_pos.mpr hT
  have hopen : IsOpen (Thermal.Slab.physicalRegion (pathGeometry (.container U))) :=
    hg.1.1.preimage (PiLp.continuous_ofLp 2 _)
  have hm := F2SAN006.measurable_labelledKernel
    (pathGeometry (.container U)) j (radius p) p.T⁻¹ hopen
  have hterm (π : Equiv.Perm (Fin j)) : Measurable (fun X : Config j =>
      Thermal.Slab.labelledKernel (pathGeometry (.container U)) j (radius p) p.T⁻¹
        (Contrib.ARM.toStart X) (Contrib.ARM.toStart (fun i => X (π i)))) := by
    exact hm.comp (f := fun X : Config j =>
      (Contrib.ARM.toStart X, Contrib.ARM.toStart (fun i => X (π i))))
        ((toStart_measurable j).prodMk
          ((toStart_measurable j).comp (by fun_prop)))
  have hc : ENNReal.ofReal ((j.factorial : ℝ)⁻¹) = (j.factorial : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  have hK (X Y : Config j) :
      ENNReal.ofReal (splitKernel p.geometry (zeroKernel p.geometry) (radius p)
        j (fun _ => 0) p.T⁻¹ X Y) =
      Thermal.Slab.labelledKernel (pathGeometry (.container U)) j (radius p) p.T⁻¹
        (Contrib.ARM.toStart X) (Contrib.ARM.toStart Y) := by
    cases p
    cases hgeom
    exact splitKernel_ofReal hb hs U hg _ j _ hr ht X Y
  unfold fullTrace
  simp_rw [hK]
  simp only [hgeom]
  rw [← lintegral_finsetSum _ (fun π _ => hterm π),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [hc]
  change (∫⁻ X : Config j, Thermal.Slab.symmetricKernel (pathGeometry (.container U))
    j (radius p) p.T⁻¹ (Contrib.ARM.toStart X) (Contrib.ARM.toStart X)
      ∂configLaw (.container U) j) = _
  simp_rw [symmetricKernel_flat U j _ _ ht]
  exact (flat_preserving U j).lintegral_comp
    ((F2OP008.measurable_containerKernelMass j (WithLp.ofLp ⁻¹' U) _ hopen
      ⟨p.T⁻¹, ht⟩).comp (measurable_id.prodMk measurable_id))

end SFLean.Full.W.CRM10
