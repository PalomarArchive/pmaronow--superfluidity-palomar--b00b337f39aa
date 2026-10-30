module

public import SFLean.W.LNX030.Mesh

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.LNX030

open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem FirstHalfCollisionStatement_holds :
    SFLean.Full.NCRI.Local.FirstHalfCollisionStatement := by
  intro hend htail s hs t ht hi
  obtain ⟨C, hC, hi⟩ := hi
  refine ⟨12*Real.sqrt 2*C, by positivity, ?_⟩
  intro p hp hps hpt E hE hsep i hirow j hjslot k hkrow hki l hlslot hlj z hz
  obtain ⟨hD, hr, hn, hrτ, hτh⟩ := standing_mesh_facts p hp
  have htp := p.t.property
  let τ := p.t.val/(halfMesh p : ℝ)
  let h := (D p)⁻¹
  have hτ : 0 < τ := div_pos p.t.property hn
  have hh : 0 < h := inv_pos.mpr hD
  let F := (Finset.range (halfMesh p)).filter (fun q => ⌈h/(2*τ)⌉₊ ≤ q)
  let B (q : ℕ) : Set Path := {w | w ∈ widened p E i j ∧ collidesOn p z w (window p q)}
  let μ := bridgeMeasure (delta p) (E.1.1 i) (E.1.2 j)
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
  have hcover : {w | w ∈ widened p E i j ∧ collidesOn p z w {a | a.val ≤ 1/2}} ⊆
      ⋃ q ∈ F, B q := by
    rintro w ⟨hw, a, ha, hcoll⟩
    have hf : a ∉ firstWindow p := by
      intro hf
      exact hend p hp E hE hsep i hirow j hjslot k hkrow hki l hlslot hlj z hz w hw
        ⟨a, Or.inl hf, hcoll⟩
    obtain ⟨q, hqn, hwin, hlow⟩ := collision_mesh_cover p hp a ha hf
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
    have hb := hi p hp hps hpt E hE hsep i hirow j hjslot k hkrow hki l hlslot hlj z hz
      q (Finset.mem_range.mp hq'.1) (hcut q hq'.2)
    convert hb using 1
    rw [← hqt, Real.rpow_neg (by positivity : 0 ≤ (q : ℝ)*τ)]
    dsimp [A]
    congr 1
    ring
  have hsum : (∑ q ∈ F, ((q : ℝ)*τ)^(-(3/2) : ℝ)) =
      ∑ q ∈ Finset.range (halfMesh p), if ⌈h/(2*τ)⌉₊ ≤ q then
        ((q : ℝ)*τ)^(-(3/2) : ℝ) else 0 := by
    exact Finset.sum_filter _ _
  have hsum_bound : (∑ q ∈ F, ((q : ℝ)*τ)^(-(3/2) : ℝ)) ≤
      3*Real.sqrt 2/(τ*Real.sqrt h) := by
    rw [hsum]
    exact mesh_tail_finite htail τ h hτ hh hτh _
  have hα : p.alpha ≤ 2*p.spatial.alpha0 := hp.2.2.2.2.2.1.2
  have hαp : 0 < p.alpha := by
    have he : p.alpha = r p*D p := (div_mul_cancel₀ p.alpha hD.ne').symm
    rw [he]
    positivity
  have hfinal : A*(3*Real.sqrt 2/(τ*Real.sqrt h)) ≤
      (12*Real.sqrt 2*C)*s.alpha0*t.val^(-(3/2) : ℝ)*D p^(-(1/4) : ℝ) := by
    have hb := collision_coefficient_bound C (D p) p.alpha p.spatial.alpha0 p.t.val τ
      hC hD hαp hα p.t.property hτ hrτ
    simpa only [A, r, h, hps, hpt] using hb
  calc
    μ {w | w ∈ widened p E i j ∧ collidesOn p z w {a | a.val ≤ 1/2}} ≤
        μ (⋃ q ∈ F, B q) := measure_mono hcover
    _ ≤ ∑ q ∈ F, μ (B q) := measure_biUnion_finset_le F B
    _ ≤ ∑ q ∈ F, ENNReal.ofReal (A*((q : ℝ)*τ)^(-(3/2) : ℝ)) :=
      Finset.sum_le_sum hinterval
    _ = ENNReal.ofReal (A*∑ q ∈ F, ((q : ℝ)*τ)^(-(3/2) : ℝ)) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun q _ => by positivity)]
    _ ≤ ENNReal.ofReal (A*(3*Real.sqrt 2/(τ*Real.sqrt h))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum_bound hA)
    _ ≤ ENNReal.ofReal ((12*Real.sqrt 2*C)*s.alpha0*t.val^(-(3/2) : ℝ)*
        D p^(-(1/4) : ℝ)) := ENNReal.ofReal_le_ofReal hfinal

end SFLean.Full.W.LNX030
