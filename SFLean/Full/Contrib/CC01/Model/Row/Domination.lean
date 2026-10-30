module

public import SFLean.Full.Contrib.CC01.Model.Concrete.Insertion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem fixed_mass_normalize_le {A : Type*} [MeasurableSpace A]
    (ν B : Measure A) (c : ℝ≥0∞) (hc : c ≤ ν univ) (hν : ν ≤ B) :
    c • normalize ν ≤ B := by
  have hcoef : c * (ν univ)⁻¹ ≤ 1 :=
    (mul_le_mul' hc le_rfl).trans (ENNReal.mul_inv_le_one _)
  apply le_trans _ hν
  intro s
  change c * ((ν univ)⁻¹ * ν s) ≤ ν s
  rw [← mul_assoc]
  exact (mul_le_mul' hcoef le_rfl).trans_eq (one_mul _)

def checkedRow (d : Context) (E : Exposed d.parameters)
    (τ : ↥(Concrete.rowSet d.parameters E) ≃ ↥(Concrete.slotSet d.parameters E))
    (i : ↥(Concrete.rowSet d.parameters E))
    (T : Finset ↥(Concrete.rowSet d.parameters E))
    (ω : ↥(Concrete.rowSet d.parameters E) → Path) : Measure Path :=
  (rowKernel d.parameters E i.val (τ i).val).restrict
    {w | ∀ k ∈ T, pass d.parameters E i.val k.val w (ω k)}

theorem checkedRow_mass (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready)
    (E : Exposed d.parameters) (hE : attained d.parameters E)
    (τ : ↥(Concrete.rowSet d.parameters E) ≃ ↥(Concrete.slotSet d.parameters E))
    (i : ↥(Concrete.rowSet d.parameters E))
    (hx : SFLean.Surgery.crossed (SFLean.Full.Routes.surgeryGeom 0)
      (Concrete.localRows d E) i (τ i))
    (T : Finset ↥(Concrete.rowSet d.parameters E)) (hi : i ∉ T)
    (ω : ↥(Concrete.rowSet d.parameters E) → Path)
    (hω : ∀ k ∈ T, ω k ∈ permitted d.parameters E k.val (τ k).val) :
    ENNReal.ofReal (lowerRowMass d.choices.t.val/2) ≤ checkedRow d E τ i T ω univ := by
  have hη := (comparison_mass d hd).2.2
  have hcoef_nn : (1/2 : ℝ≥0) ≤ 1-(comparison d).ηglob := by
    have hηreal : ((comparison d).ηglob : ℝ) ≤ 1/2 := by exact_mod_cast hη
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_sub (hη.trans (by norm_num))]
    norm_num
    linarith
  have hcoef : (1/2 : ℝ≥0∞) ≤ ((1-(comparison d).ηglob : ℝ≥0) : ℝ≥0∞) := by
    simpa using (ENNReal.coe_le_coe.mpr hcoef_nn)
  have hmass : ENNReal.ofReal (lowerRowMass d.choices.t.val) ≤
      rowKernel d.parameters E i.val (τ i).val univ :=
    (Concrete.crossed_mass_at hLocal d (d.standing hd) E hE i (τ i) hx).1
  have hins := Concrete.insertion_at hLocal d hd E hE τ i hx T hi ω hω
  rw [checkedRow, Measure.restrict_apply_univ]
  calc
    ENNReal.ofReal (lowerRowMass d.choices.t.val/2) =
        (1/2 : ℝ≥0∞)*ENNReal.ofReal (lowerRowMass d.choices.t.val) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num [div_eq_mul_inv, mul_comm]
    _ ≤ ((1-(comparison d).ηglob : ℝ≥0) : ℝ≥0∞) *
        rowKernel d.parameters E i.val (τ i).val univ := mul_le_mul hcoef hmass bot_le bot_le
    _ ≤ _ := hins

theorem checkedRow_domination (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready)
    (E : Exposed d.parameters) (hE : attained d.parameters E)
    (τ : ↥(Concrete.rowSet d.parameters E) ≃ ↥(Concrete.slotSet d.parameters E))
    (i : ↥(Concrete.rowSet d.parameters E))
    (hx : SFLean.Surgery.crossed (SFLean.Full.Routes.surgeryGeom 0)
      (Concrete.localRows d E) i (τ i))
    (T : Finset ↥(Concrete.rowSet d.parameters E)) (hi : i ∉ T)
    (ω : ↥(Concrete.rowSet d.parameters E) → Path)
    (hω : ∀ k ∈ T, ω k ∈ permitted d.parameters E k.val (τ k).val) :
    ENNReal.ofReal (lowerRowMass d.choices.t.val/2) •
      normalize (checkedRow d E τ i T ω) ≤
        bridgeMeasure d.duration (E.1.1 i.val) (E.1.2 (τ i).val) := by
  apply fixed_mass_normalize_le _ _ _ (checkedRow_mass hLocal d hd E hE τ i hx T hi ω hω)
  exact Measure.restrict_le_self.trans Measure.restrict_le_self

theorem crossed_endpoint_distance (hLocal : Local.PackageStatement) (d : Context)
    (hd : d.ready) (E : Exposed d.parameters) (hE : attained d.parameters E)
    (i : ↥(Concrete.rowSet d.parameters E)) (j : ↥(Concrete.slotSet d.parameters E))
    (hx : SFLean.Surgery.crossed (SFLean.Full.Routes.surgeryGeom 0)
      (Concrete.localRows d E) i j) :
    dist (E.1.1 i.val) (E.1.2 j.val) ≤ 40 := by
  have hmass := (Concrete.crossed_mass_at hLocal d (d.standing hd) E hE i j hx).1
  have hz : 0 < rowKernel d.parameters E i.val j.val univ :=
    (ENNReal.ofReal_pos.mpr (lowerRowMass_pos d.choices.t.property)).trans_le hmass
  rw [rowKernel, Measure.restrict_apply_univ] at hz
  obtain ⟨w,hm,hp,_⟩ := nonempty_of_measure_ne_zero hz.ne'
  have h := (half_range d.parameters _ _ w hm hp).1
  rw [hm.1,hp.1] at h
  simpa only [dist_eq_norm, norm_sub_rev] using h

end SFLean.Full.Contrib.CC01.Model.Row
