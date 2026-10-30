module

public import SFLean.W.LNX044.HalfDependence
public import SFLean.W.LNX016.EligibleCount

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.W.CC01.Vuln
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem radius_positive (p : Parameters) (hp : standing p) : 0 < r p := by
  rcases hp with ⟨_, hs, _, _, hD, ha, _⟩
  exact div_pos (lt_of_lt_of_le (by linarith [hs.1.1]) ha.1) (by linarith)

theorem halfMesh_positive (p : Parameters) (hp : standing p) : 0 < halfMesh p :=
  Nat.ceil_pos.mpr (div_pos p.t.property (sq_pos_of_pos (radius_positive p hp)))

theorem mesh_image (p : Parameters) (k : Fin (meshCount (D p) p.alpha p.t.val)) :
    meshTime k '' (Icc (0 : Time) 1) = window p k.val := by
  have hn : 0 < meshCount (D p) p.alpha p.t.val := k.pos
  have hn' : (0 : ℝ) < meshCount (D p) p.alpha p.t.val := by exact_mod_cast hn
  have he : (meshCount (D p) p.alpha p.t.val : ℝ) = 2*(halfMesh p : ℝ) := by
    simp [meshCount, halfMesh, r]
  ext s
  constructor
  · rintro ⟨u, _, rfl⟩
    change (k.val : ℝ)/(2*halfMesh p) ≤ _ ∧ _ ≤ (k.val+1 : ℕ)/(2*(halfMesh p : ℝ))
    simp only [meshTime, he]
    constructor <;> apply div_le_div_of_nonneg_right _ (by positivity)
    · linarith [u.property.1]
    · push_cast; linarith [u.property.2]
  · intro hs
    have hs' : (k.val : ℝ) ≤ s.val*(meshCount (D p) p.alpha p.t.val : ℝ) ∧
        s.val*(meshCount (D p) p.alpha p.t.val : ℝ) ≤ (k.val : ℝ)+1 := by
      constructor
      · exact (div_le_iff₀ hn').mp (by simpa only [he] using hs.1)
      · exact (le_div_iff₀ hn').mp (by simpa only [he, Nat.cast_add, Nat.cast_one] using hs.2)
    let u : Time := ⟨s.val*(meshCount (D p) p.alpha p.t.val : ℝ)-k.val,
      by constructor <;> linarith⟩
    refine ⟨u, ⟨u.property.1, u.property.2⟩, ?_⟩
    apply Subtype.ext
    change ((k.val : ℝ)+(s.val*meshCount (D p) p.alpha p.t.val-k.val)) /
      meshCount (D p) p.alpha p.t.val = s.val
    field_simp
    <;> ring

theorem mesh_diameter (p : Parameters) (z : Path)
    (k : Fin (meshCount (D p) p.alpha p.t.val)) :
    diameter 0 1 (meshPath k z) = diameterOn z (window p k.val) := by
  unfold diameter diameterOn
  rw [show (meshPath k z : Time → R3) = (z : Time → R3) ∘ meshTime k from rfl,
    image_comp, mesh_image]

theorem regular_oscillation (p : Parameters) (z : Path)
    (hz : regular p.spatial (D p) p.alpha p.t.val z)
    (k : ℕ) (hk : k < 2*halfMesh p) : oscillation p z k ≤ D p^(1/12 : ℝ) := by
  have hk' : k < meshCount (D p) p.alpha p.t.val := by simpa [meshCount, halfMesh, r] using hk
  simpa only [mesh_diameter, Local.oscillation, r] using hz.1 ⟨k, hk'⟩

theorem regular_sum (p : Parameters) (hp : standing p) (z : Path)
    (hz : regular p.spatial (D p) p.alpha p.t.val z)
    (F : Finset ℕ) (hF : F ⊆ Finset.range (2*halfMesh p)) :
    (∑ k ∈ F, (1+oscillation p z k)^3)/(halfMesh p : ℝ) ≤ 2*p.spatial.Creg := by
  have hn : (0 : ℝ) < halfMesh p := by exact_mod_cast halfMesh_positive p hp
  have htotal : (∑ k ∈ Finset.range (2*halfMesh p), (1+oscillation p z k)^3) ≤
      (2*(halfMesh p : ℝ))*p.spatial.Creg := by
    have hsum : (∑ j : Fin (meshCount (D p) p.alpha p.t.val),
        (1+diameter 0 1 (meshPath j z)/(p.alpha/D p))^3) =
        ∑ k ∈ Finset.range (2*halfMesh p), (1+oscillation p z k)^3 := by
      simp only [mesh_diameter, Local.oscillation, r]
      exact (Fin.sum_univ_eq_sum_range (fun k =>
        (1+diameterOn z (window p k)/(p.alpha/D p))^3) _).trans (by
          congr 1)
    have h := hz.2.1
    rw [hsum] at h
    have he : (meshCount (D p) p.alpha p.t.val : ℝ) = 2*(halfMesh p : ℝ) := by
      simp [meshCount, halfMesh, r]
    rw [he, ← div_eq_inv_mul] at h
    exact (div_le_iff₀ (by positivity)).mp h |>.trans_eq (mul_comm _ _)
  have hnon (k : ℕ) : 0 ≤ (1+oscillation p z k)^3 := by
    have ho : 0 ≤ oscillation p z k := div_nonneg Metric.diam_nonneg (radius_positive p hp).le
    positivity
  apply (div_le_iff₀ hn).mpr
  exact (Finset.sum_le_sum_of_subset_of_nonneg hF (fun k _ _ => hnon k)).trans
    (htotal.trans_eq (by ring))

theorem endpoint_windows (p : Parameters) (hp : standing p) :
    firstWindow p = Icc 0 (clampTime ((D p)⁻¹/(2*p.t.val))) ∧
    lastWindow p = Icc (reverseTime (clampTime ((D p)⁻¹/(2*p.t.val)))) 1 := by
  have hD : 0 < D p := by linarith [hp.2.2.2.2.1]
  have ht := p.t.property
  have ha : 0 ≤ (D p)⁻¹/(2*p.t.val) := by positivity
  have hb : (D p)⁻¹/(2*p.t.val) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    linarith [hp.2.2.2.2.2.2.2.2.1.2.2.1, p.t.property]
  have hc : (clampTime ((D p)⁻¹/(2*p.t.val))).val = (D p)⁻¹/(2*p.t.val) := by
    simp [clampTime, max_eq_right ha, min_eq_right hb]
  constructor <;> ext s
  · change _ ↔ 0 ≤ s.val ∧ s.val ≤ _
    rw [hc]
    exact ⟨fun h => ⟨s.property.1, h⟩, fun h => h.2⟩
  · change _ ↔ 1-(clampTime _).val ≤ s.val ∧ s.val ≤ 1
    rw [hc]
    exact ⟨fun h => ⟨h, s.property.2⟩, fun h => h.1⟩

theorem confined_regular_halves (p : Parameters) (hp : standing p) (v : Cell) (z : Path)
    (hz : z ∈ confinedRegular p.spatial (D p) p.alpha p.t.val v) :
    halfMinus p (z 0) z ∧ halfPlus p (z 1) z := by
  have hd (s t : Time) : ‖z s-z t‖ ≤ 20 := by
    have h := dist_triangle (z s) (center v) (z t)
    rw [dist_comm (center v) (z t), dist_eq_norm (z s)] at h
    linarith [hz.2 s, hz.2 t]
  have hw := endpoint_windows p hp
  constructor
  · refine ⟨rfl, fun s _ => hd s 0, ?_, ?_, ?_⟩
    · intro k hk
      exact regular_oscillation p z hz.1 k (by have := Finset.mem_range.mp hk; omega)
    · exact regular_sum p hp z hz.1 _ (Finset.range_mono (by omega))
    · simpa only [diameterOn, hw.1, diameter] using hz.1.2.2.1
  · refine ⟨rfl, fun s _ => hd s 1, ?_, ?_, ?_⟩
    · intro k hk
      exact regular_oscillation p z hz.1 k (Finset.mem_Ico.mp hk).2
    · exact regular_sum p hp z hz.1 _ (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
    · simpa only [diameterOn, hw.2, diameter] using hz.1.2.2.2

theorem thermal_eligible_rows (p : Parameters) (hp : standing p) (s : SlabSample p)
    (hs : ∀ i, pathOf p s i 0 = s.1.1 i ∧ pathOf p s i 1 = s.1.2 (s.2.1.val i))
    (v : Cell) : eligibleLabels p.spatial (D p) p.alpha p.t.val v s.2.2 ⊆ eligibleRows p s v := by
  intro i hi
  have he := (Finset.mem_filter.mp hi).2
  have hh := confined_regular_halves p hp v (pathOf p s i) ⟨he.2.2.2.1, he.2.2.2.2⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
  · simpa only [← (hs i).1, pathOf, particle, SFLean.Full.Defs.Paths.containerParticlePath,
      ContinuousMap.coe_mk] using he.1
  · intro k hk
    simpa only [← (hs i).1, ← (hs k).1, pathOf, particle,
      SFLean.Full.Defs.Paths.containerParticlePath, ContinuousMap.coe_mk] using (he.2.2.1 k hk).1
  · intro j hj
    obtain ⟨k, rfl⟩ := s.2.1.property.surjective j
    have hk : k ≠ i := fun h => hj (congrArg s.2.1.val h)
    simpa only [← (hs i).2, ← (hs k).2, pathOf, particle,
      SFLean.Full.Defs.Paths.containerParticlePath, ContinuousMap.coe_mk] using (he.2.2.1 k hk).2
  · exact ⟨(hs i).1 ▸ hh.1, (hs i).2 ▸ hh.2⟩

end SFLean.Full.W.CC01.Vuln
