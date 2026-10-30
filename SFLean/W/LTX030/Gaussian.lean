module

public import SFLean.W.LTX030.Geometry
public import SFLean.W.PATH016.PhysicalBridgeLaw
public import OAI.Analysis.HardSphere.Bridges.BridgeNoise

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace SFLean.Full.W.LTX030

open SFLean.Full.Defs.Paths
open OAI.HardSphere.GaussianPacking

abbrev Point := Fin 3 → ℝ
def pointLebesgue : Measure Point := MeasureTheory.volume

theorem separated_density_tsum {I : Type*} (q : I → Point) (x : Point)
    {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε)
    (hsep : ∀ i j, i ≠ j → ε^2 ≤ square (q i-q j)) :
    (∑' i, ENNReal.ofReal (density b (x-q i))) ≤
      ENNReal.ofReal (packingConstant*(ε⁻¹^3+(Real.sqrt b)^3)) := by
  classical
  apply ENNReal.summable.tsum_le_of_sum_le
  intro s
  let e := Fintype.equivFin s
  have hh := density_packing (fun i => q ((e.symm i : s) : I)) x hb hε
    (fun i j hij => hsep _ _ (fun he => hij (e.symm.injective (Subtype.ext he))))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => density_nonneg _ _)]
  apply ENNReal.ofReal_le_ofReal
  convert hh using 1
  exact (Finset.sum_coe_sort s (fun i => density b (x-q i))).symm.trans
    (Fintype.sum_equiv e (fun i : s => density b (x-q i))
      (fun i => density b (x-q (e.symm i))) (fun i => by simp))

def latticePoint (L : Length) (c : Point) (k : Fin 3 → ℤ) : Point :=
  fun j => c j+L.val*(k j : ℝ)

theorem lattice_separated (L : Length) (c : Point) (k l : Fin 3 → ℤ) (hkl : k ≠ l) :
    L.val^2 ≤ square (latticePoint L c k-latticePoint L c l) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hkl
  have hz : (1 : ℝ) ≤ |((k j-l j : ℤ) : ℝ)| := by
    exact_mod_cast (Int.one_le_abs (sub_ne_zero.mpr hj))
  have ha : L.val ≤ |latticePoint L c k j-latticePoint L c l j| := by
    have he : latticePoint L c k j-latticePoint L c l j = L.val*((k j-l j : ℤ) : ℝ) := by
      simp only [latticePoint, Int.cast_sub]
      ring
    rw [he, abs_mul, abs_of_pos L.property]
    nlinarith [L.property]
  apply (pow_le_pow_left₀ L.property.le ha 2).trans
  have h := Finset.single_le_sum (fun i _ => sq_nonneg
    ((latticePoint L c k-latticePoint L c l) i)) (Finset.mem_univ j)
  simpa only [square, Pi.sub_apply, sq_abs] using h

theorem lattice_density_tsum (L : Length) (hL : 1 ≤ L.val) (c x : Point)
    {b : ℝ} (hb : 0 < b) :
    (∑' k : Fin 3 → ℤ, ENNReal.ofReal (density b (x-latticePoint L c k))) ≤
      ENNReal.ofReal (packingConstant*(1+(Real.sqrt b)^3)) := by
  simpa only [inv_one, one_pow] using separated_density_tsum (latticePoint L c) x hb
    zero_lt_one (fun k l hkl =>
      (by nlinarith : (1 : ℝ)^2 ≤ L.val^2).trans (lattice_separated L c k l hkl))

theorem torus_ball_subset_cubes (L : Length) (z : Torus L) (R : ℝ) :
    {x : Point | torusDistance L (fun j => (x j : AddCircle L.val)) z ≤ R} ⊆
      ⋃ k : Fin 3 → ℤ, cube (latticePoint L
        (fun j => (AddCircle.equivIco L.val 0 (z j)).val) k) R := by
  intro x hx
  let c : Point := fun j => (AddCircle.equivIco L.val 0 (z j)).val
  have hc (j : Fin 3) : (c j : AddCircle L.val) = z j := AddCircle.coe_equivIco
  have he (j : Fin 3) : ∃ k : ℤ, |x j-(c j+L.val*(k : ℝ))| ≤ R := by
    have hd : dist (x j : AddCircle L.val) (c j : AddCircle L.val) ≤ R := by
      rw [hc]
      exact (OAI.HardSphere.CellOrbital.dist_coord_le_torusDistance L
        (fun d => (x d : AddCircle L.val)) z j).trans hx
    have hm : x j ∈ (fun a : ℝ => (a : AddCircle L.val)) ⁻¹'
        Metric.closedBall (c j : AddCircle L.val) R := hd
    rw [AddCircle.coe_real_preimage_closedBall_eq_iUnion] at hm
    obtain ⟨k, hk⟩ := mem_iUnion.mp hm
    refine ⟨k, ?_⟩
    simpa only [Metric.mem_closedBall, Real.dist_eq, zsmul_eq_mul, mul_comm] using hk
  choose k hk using he
  apply mem_iUnion.mpr
  refine ⟨k, ?_, ?_⟩
  · intro j
    have h := (abs_le.mp (hk j)).1
    change c j+L.val*(k j : ℝ)-R ≤ x j
    linarith
  · intro j
    have h := (abs_le.mp (hk j)).2
    change x j ≤ c j+L.val*(k j : ℝ)+R
    linarith

theorem cube_integral_translate (a : Point) (R : ℝ) (f : Point → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ x in cube a R, f x ∂pointLebesgue) =
      ∫⁻ x in cube 0 R, f (x+a) ∂pointLebesgue := by
  have he : (fun x : Point => x+a) ⁻¹' cube a R = cube 0 R := by
    ext x
    change ((∀ j, a j-R ≤ x j+a j) ∧ (∀ j, x j+a j ≤ a j+R)) ↔
      ((∀ j, 0-R ≤ x j) ∧ (∀ j, x j ≤ 0+R))
    constructor
    · intro h
      exact ⟨fun j => by linarith [h.1 j], fun j => by linarith [h.2 j]⟩
    · intro h
      exact ⟨fun j => by linarith [h.1 j], fun j => by linarith [h.2 j]⟩
  have hp := (measurePreserving_add_right (MeasureTheory.volume : Measure Point) a).setLIntegral_comp_preimage
    (show MeasurableSet (cube a R) from measurableSet_Icc) hf
  rw [he] at hp
  exact hp.symm

theorem periodic_gaussian_ball (L : Length) (hL : 1 ≤ L.val) (q : Point)
    (v : ℝ≥0) (hv : v ≠ 0) (z : Torus L) (R : ℝ) (hR : 0 ≤ R) :
    (Measure.pi (fun j : Fin 3 => ProbabilityTheory.gaussianReal (q j) v))
      {x | torusDistance L (fun j => (x j : AddCircle L.val)) z ≤ R} ≤
      ENNReal.ofReal (packingConstant*(1+(Real.sqrt ((2*(v : ℝ))⁻¹))^3)*(2*R)^3) := by
  let b : ℝ := (2*(v : ℝ))⁻¹
  have hvp : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hb : 0 < b := by dsimp [b]; positivity
  let c : Point := fun j => (AddCircle.equivIco L.val 0 (z j)).val
  let f (x : Point) : ℝ≥0∞ := ENNReal.ofReal (density b (x-q))
  have hf : Measurable f := ((density_continuous b).comp
    (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  rw [gaussian_pi_eq q hv]
  change (pointLebesgue.withDensity f) _ ≤ _
  apply (measure_mono (torus_ball_subset_cubes L z R)).trans
  apply (measure_iUnion_le _).trans
  have he (k : Fin 3 → ℤ) :
      (pointLebesgue.withDensity f) (cube (latticePoint L c k) R) =
        ∫⁻ x in cube 0 R, f (x+latticePoint L c k) ∂pointLebesgue := by
    rw [withDensity_apply f (s := cube (latticePoint L c k) R)
      (show MeasurableSet (cube (latticePoint L c k) R) from measurableSet_Icc),
      cube_integral_translate _ _ _ hf]
  change (∑' k : Fin 3 → ℤ, (pointLebesgue.withDensity f) (cube (latticePoint L c k) R)) ≤ _
  simp_rw [he]
  rw [← lintegral_tsum (μ := pointLebesgue.restrict (cube (0 : Point) R))
    (f := fun k x => f (x+latticePoint L c k))
    (fun k => (show Measurable (fun x => f (x+latticePoint L c k)) from
      hf.comp (by fun_prop)).aemeasurable)]
  calc
    _ ≤ ∫⁻ _ in cube (0 : Point) R,
        ENNReal.ofReal (packingConstant*(1+(Real.sqrt b)^3)) ∂pointLebesgue := by
      apply lintegral_mono
      intro x
      have hsep : ∀ k l : Fin 3 → ℤ, k ≠ l →
          (1 : ℝ)^2 ≤ square (latticePoint L (q-c) (-k)-latticePoint L (q-c) (-l)) := by
        intro k l hkl
        apply (by nlinarith : (1 : ℝ)^2 ≤ L.val^2).trans
        exact lattice_separated L (q-c) (-k) (-l) (fun h => hkl (neg_injective h))
      have hh := separated_density_tsum (fun k : Fin 3 → ℤ => latticePoint L (q-c) (-k))
        x hb zero_lt_one hsep
      have heq (k : Fin 3 → ℤ) :
          x+latticePoint L c k-q = x-latticePoint L (q-c) (-k) := by
        ext j
        simp only [latticePoint, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Int.cast_neg]
        ring
      simpa only [f, heq, inv_one, one_pow] using hh
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      have hc : pointLebesgue (cube (0 : Point) R) = ENNReal.ofReal ((2*R)^3) :=
        OAI.HardSphere.GaussianPacking.cube_volume 0 hR
      have hpc := packingConstant_pos
      rw [hc, ← ENNReal.ofReal_mul (by positivity)]

end SFLean.Full.W.LTX030
