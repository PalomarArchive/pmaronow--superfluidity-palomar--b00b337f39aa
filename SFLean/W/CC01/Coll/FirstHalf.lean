module

public import SFLean.W.CC01.Coll.Interval
public import SFLean.W.LNX029.Endpoint
public import SFLean.W.LNX029.MeshTail
public import SFLean.W.LNX030.Mesh

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CC01.Coll

open SFLean.Full.NCRI SFLean.Full.NCRI.Local

def firstHalfConstant (t : Duration) : ℝ := 12*Real.sqrt 2*LNX028.intervalConstant t

theorem firstHalfConstant_pos (t : Duration) : 0 < firstHalfConstant t := by
  have hC := LNX028.intervalConstant_pos t
  unfold firstHalfConstant
  positivity

theorem first_window_exclusion (p : Parameters) (hp : standing p) (y u : R3)
    (z w : Path) (hz : halfMinus p u z) (hw : halfMinus p y w)
    (hsep : closeScale p.spatial (D p) < dist y u) :
    ¬collidesOn p z w (firstWindow p) := by
  have hD : 0 < D p := by linarith [hp.2.2.2.2.1]
  have hfrac : 0 ≤ (D p)⁻¹/(2*p.t.val) :=
    div_nonneg (inv_nonneg.mpr hD.le) (mul_nonneg (by norm_num) p.t.property.le)
  have hr : r p < 3*closeScale p.spatial (D p)/4 := hp.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1
  rintro ⟨a, ha, hhit⟩
  have hzero : (0 : Time) ∈ firstWindow p := hfrac
  have hstart : closeScale p.spatial (D p) < dist (w 0) (z 0) := by
    rw [hw.1, hz.1]
    exact hsep
  exact (not_le_of_gt (LNX029.separated_paths_at z w (firstWindow p) 0 a _ _
    hzero ha hz.2.2.2.2 hw.2.2.2.2 hstart hr)) hhit

/-- Free first-half control is independent of anchors and frozen paths. -/
theorem free_first_half_bound (p : Parameters) (hp : standing p) (y x u : R3)
    (z : Path) (hz : halfMinus p u z)
    (hsep : closeScale p.spatial (D p) < dist y u) :
    bridgeMeasure (delta p) y x
      {w | (halfMinus p y w ∧ halfPlus p x w) ∧
        collidesOn p z w {a | a.val ≤ 1/2}} ≤
      ENNReal.ofReal (firstHalfConstant p.t*p.spatial.alpha0*
        p.t.val^(-(3/2) : ℝ)*D p^(-(1/4) : ℝ)) := by
  obtain ⟨hD, hr, hn, hrτ, hτh⟩ := LNX030.standing_mesh_facts p hp
  have htp := p.t.property
  let C := LNX028.intervalConstant p.t
  have hC : 0 < C := LNX028.intervalConstant_pos p.t
  let τ := p.t.val/(halfMesh p : ℝ)
  let h := (D p)⁻¹
  have hτ : 0 < τ := div_pos p.t.property hn
  have hh : 0 < h := inv_pos.mpr hD
  let F := (Finset.range (halfMesh p)).filter (fun q => ⌈h/(2*τ)⌉₊ ≤ q)
  let B (q : ℕ) : Set Path :=
    {w | (halfMinus p y w ∧ halfPlus p x w) ∧ collidesOn p z w (window p q)}
  let μ := bridgeMeasure (delta p) y x
  let A := C*r p^3*D p^(1/4 : ℝ)/p.t.val^(3/2 : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hqt (q : ℕ) : (q : ℝ)*τ = (q : ℝ)*p.t.val/(halfMesh p : ℝ) := by
    dsimp [τ]
    ring
  have hcut (q : ℕ) (hq : ⌈h/(2*τ)⌉₊ ≤ q) :
      (D p)⁻¹/2 ≤ (q : ℝ)*p.t.val/(halfMesh p : ℝ) := by
    have hq' := Nat.le_of_ceil_le hq
    rw [div_le_iff₀ (by positivity : 0 < 2*τ)] at hq'
    rw [← hqt]
    dsimp [h] at hq'
    linarith
  have hcover : {w | (halfMinus p y w ∧ halfPlus p x w) ∧
      collidesOn p z w {a | a.val ≤ 1/2}} ⊆ ⋃ q ∈ F, B q := by
    rintro w ⟨hw, a, ha, hcoll⟩
    have hf : a ∉ firstWindow p := by
      intro hf
      exact first_window_exclusion p hp y u z w hz hw.1 hsep ⟨a, hf, hcoll⟩
    obtain ⟨q, hqn, hwin, hlow⟩ := LNX030.collision_mesh_cover p hp a ha hf
    have hqc : ⌈h/(2*τ)⌉₊ ≤ q := by
      apply Nat.ceil_le.mpr
      apply (div_le_iff₀ (by positivity : 0 < 2*τ)).mpr
      rw [← hqt] at hlow
      dsimp [h]
      linarith
    apply mem_iUnion.mpr
    refine ⟨q, mem_iUnion.mpr ⟨?_, hw, a, hwin, hcoll⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqn, hqc⟩
  have hinterval (q : ℕ) (hq : q ∈ F) :
      μ (B q) ≤ ENNReal.ofReal (A*((q : ℝ)*τ)^(-(3/2) : ℝ)) := by
    have hq' := Finset.mem_filter.mp hq
    have hb := interval_collision_bound p hp y x z hz.2.2.1
      q (Finset.mem_range.mp hq'.1) (hcut q hq'.2)
    convert hb using 1
    rw [← hqt, Real.rpow_neg (by positivity : 0 ≤ (q : ℝ)*τ)]
    dsimp [A, C]
    congr 1
    ring
  have hsum : (∑ q ∈ F, ((q : ℝ)*τ)^(-(3/2) : ℝ)) =
      ∑ q ∈ Finset.range (halfMesh p), if ⌈h/(2*τ)⌉₊ ≤ q then
        ((q : ℝ)*τ)^(-(3/2) : ℝ) else 0 := by
    exact Finset.sum_filter _ _
  have hsum_bound : (∑ q ∈ F, ((q : ℝ)*τ)^(-(3/2) : ℝ)) ≤
      3*Real.sqrt 2/(τ*Real.sqrt h) := by
    rw [hsum]
    exact LNX030.mesh_tail_finite LNX029.MeshTailStatement_holds τ h hτ hh hτh _
  have hα : p.alpha ≤ 2*p.spatial.alpha0 := hp.2.2.2.2.2.1.2
  have hαp : 0 < p.alpha := by
    have he : p.alpha = r p*D p := (div_mul_cancel₀ p.alpha hD.ne').symm
    rw [he]
    positivity
  have hfinal : A*(3*Real.sqrt 2/(τ*Real.sqrt h)) ≤
      firstHalfConstant p.t*p.spatial.alpha0*p.t.val^(-(3/2) : ℝ)*
        D p^(-(1/4) : ℝ) := by
    have hb := LNX030.collision_coefficient_bound C (D p) p.alpha p.spatial.alpha0
      p.t.val τ hC hD hαp hα p.t.property hτ hrτ
    simpa only [A, r, h, firstHalfConstant, C] using hb
  calc
    μ {w | (halfMinus p y w ∧ halfPlus p x w) ∧
        collidesOn p z w {a | a.val ≤ 1/2}} ≤ μ (⋃ q ∈ F, B q) := measure_mono hcover
    _ ≤ ∑ q ∈ F, μ (B q) := measure_biUnion_finset_le F B
    _ ≤ ∑ q ∈ F, ENNReal.ofReal (A*((q : ℝ)*τ)^(-(3/2) : ℝ)) :=
      Finset.sum_le_sum hinterval
    _ = ENNReal.ofReal (A*∑ q ∈ F, ((q : ℝ)*τ)^(-(3/2) : ℝ)) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun q _ => by positivity)]
    _ ≤ ENNReal.ofReal (A*(3*Real.sqrt 2/(τ*Real.sqrt h))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum_bound hA)
    _ ≤ ENNReal.ofReal (firstHalfConstant p.t*p.spatial.alpha0*
        p.t.val^(-(3/2) : ℝ)*D p^(-(1/4) : ℝ)) := ENNReal.ofReal_le_ofReal hfinal

end SFLean.Full.W.CC01.Coll
