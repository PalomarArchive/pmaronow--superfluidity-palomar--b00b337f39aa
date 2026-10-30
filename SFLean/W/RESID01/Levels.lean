module

public import SFLean.Full.Contrib.RESID01.Occupation
public import SFLean.W.THW021.ScalarInjectivity

@[expose] public section

noncomputable section
open Classical Set
open scoped BigOperators

namespace SFLean.Full.W.RESID01
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID01

theorem minmax_nonneg {g : Geometry} (hg : geometryValid g) (r : ℝ) (j : ℕ)
    (O : Set Point) (b : Bool) (q : Jet g j → ℝ)
    (hq : ∀ u, 0 ≤ q u) (k : ℕ) :
    0 ≤ minmaxOn (formDomain g r j O b) q k := by
  apply le_sInf
  rintro e ⟨E, hE, hdim, hD, rfl⟩
  let _ := hE
  obtain ⟨u, hu⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ) (M := E)).mp
    (by omega : 0 < Module.finrank ℂ E)
  have hs : (u.val).1 ≠ 0 := by
    intro hz
    have hu0 : (u.val : Jet g j) = 0 :=
      SFLean.Full.W.THW021.ScalarInjectivityStatement_holds g hg r j O b _ _
        (hD u.property) (by
          obtain ⟨Q, hQ⟩ := SFLean.Full.W.THW021.FormLinearityStatement_holds g r j O b
          rw [← hQ]
          exact Q.zero_mem) hz
    exact hu (Subtype.ext hu0)
  have hn : 0 < ‖(u.val).1‖ := norm_pos_iff.mpr hs
  have hw : (‖(u.val).1‖⁻¹ : ℂ) • u.val ∈ E := E.smul_mem _ u.property
  have hunit : ‖((‖(u.val).1‖⁻¹ : ℂ) • u.val).1‖ = 1 := by
    change ‖(‖(u.val).1‖⁻¹ : ℂ) • (u.val).1‖ = 1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ hn.ne']
  exact (EReal.coe_nonneg.mpr (hq _)).trans (le_sSup ⟨_, hw, hunit, rfl⟩)

theorem oneParticleLevel_nonneg {g : Geometry} (hg : geometryValid g)
    (O : Set Point) {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    0 ≤ oneParticleLevel g O a k :=
  minmax_nonneg hg 0 1 O true _ (fun u => mul_nonneg ha (kinetic_nonneg u)) k

theorem modeEnergy_nonneg {g : Geometry} (hg : geometryValid g)
    {O : Set Point} {a : ℝ} (ha : 0 ≤ a) (k : Mode g O a) :
    0 ≤ (oneParticleLevel g O a k.val).toReal :=
  EReal.toReal_nonneg (oneParticleLevel_nonneg hg O ha k.val)

end SFLean.Full.W.RESID01
