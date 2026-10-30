module

public import SFLean.Statements.Skeleton.Nodes

@[expose] public section

/-!
# Uniform finite size stiffness in physical units

Source: Section 10.4, proof of Theorem 1.1 and Remark 1.7,
`09-proof-stiffness.tex`, lines 187–210, at edaf382.
The rescaling and final power comparisons are the node's explicit premises.
-/

noncomputable section
open Real
namespace SFLean.Skeleton

/-- The physical dilation scale is positive on its physical domain. -/
lemma q2a_srho_pos {α0 a ρ : ℝ} (hα : 0 < α0) (ha : 0 < a) (hρ : 0 < ρ) :
    0 < srho α0 a ρ :=
  Real.rpow_pos_of_pos (div_pos hα (mul_pos ha hρ)) _

/-- The dilation scale decreases as the positive density increases. -/
lemma q2a_srho_antitone {α0 a ρ1 ρ2 : ℝ} (hα : 0 < α0) (ha : 0 < a)
    (hρ1 : 0 < ρ1) (hρ : ρ1 ≤ ρ2) : srho α0 a ρ2 ≤ srho α0 a ρ1 := by
  have hρ2 : 0 < ρ2 := hρ1.trans_le hρ
  unfold srho
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  exact div_le_div_of_nonneg_left hα.le (mul_pos ha hρ1)
    (mul_le_mul_of_nonneg_left hρ ha.le)

/-- Step 8's comparison, together with positive time, forces positive Csharp. -/
lemma q2a_csharp_pos {W : World} (s : VolumeThreshold W) : 0 < s.toStep6.Csharp := by
  have hδ : 0 < s.toStep5.delta := mul_pos (by norm_num) s.t_mem.1
  have hp : 0 < s.Dmin ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith [s.Dmin_gt]) _
  apply pos_of_mul_pos_left (b := 8 * s.toStep5.delta * s.Dmin ^ (3 / 4 : ℝ))
  · nlinarith [s.comparison]
  · positivity

/-- Q2a: the fixed-density-interval finite size conclusion of Section 10.4. -/
theorem node_q2a (W : World) : NodeQ2aStatement W := by
  intro hrescale hpower hI hscaled s a ρ1 ρ2 ha hρ1 hρ12 hdilute
  have hα0 : 2 ≤ s.sc.α0 := s.spatial.1.1
  have hαpos : 0 < s.sc.α0 := by linarith
  have hs1 : 0 < srho s.sc.α0 a ρ1 := q2a_srho_pos hαpos ha hρ1
  have hK0pos : 0 < s.K0 := by have := s.K0_ge; omega
  refine ⟨srho s.sc.α0 a ρ1 * s.K0, mul_pos hs1 (by exact_mod_cast hK0pos), ?_⟩
  intro L hL0 N hρ T hT hTs
  have hL : 0 < L := lt_of_lt_of_le (mul_pos hs1 (by exact_mod_cast hK0pos)) hL0
  simp only [density, Domain.unitSize, mul_one] at hρ hTs ⊢
  let ρ : ℝ := N / L ^ 3
  have hρpos : 0 < ρ := lt_of_lt_of_le hρ1 hρ.1
  have hNreal : (0 : ℝ) < N := (div_pos_iff_of_pos_right (pow_pos hL 3)).mp hρpos
  have hN : 0 < N := by exact_mod_cast hNreal
  let K : ℕ := ⌈L / srho s.sc.α0 a ρ⌉₊
  have hsρ : 0 < srho s.sc.α0 a ρ := q2a_srho_pos hαpos ha hρpos
  have hsmono : srho s.sc.α0 a ρ ≤ srho s.sc.α0 a ρ1 :=
    q2a_srho_antitone hαpos ha hρ1 hρ.1
  have hK0 : s.K0 ≤ K := by
    have hratio : (s.K0 : ℝ) ≤ L / srho s.sc.α0 a ρ := by
      apply (le_div_iff₀ hsρ).2
      calc
        (s.K0 : ℝ) * srho s.sc.α0 a ρ ≤ srho s.sc.α0 a ρ1 * s.K0 := by
          nlinarith [mul_le_mul_of_nonneg_left hsmono (Nat.cast_nonneg s.K0 : (0 : ℝ) ≤ s.K0)]
        _ ≤ L := hL0
    exact_mod_cast hratio.trans (Nat.le_ceil (L / srho s.sc.α0 a ρ))
  have hK8 : 8 ≤ K := by have := s.K0_ge; omega
  have hK100 : 100 ≤ K := by have := s.K0_ge; omega
  have hKnat : 0 < K := by omega
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hKnat
  let σ : ℝ := L / K
  let D : ℝ := N / (K : ℝ) ^ 3
  let α : ℝ := ρ * a * σ ^ 2
  let TK : ℝ := σ ^ 2 * T
  have hσ : 0 < σ := div_pos hL hKpos
  have hD : 0 < D := div_pos hNreal (pow_pos hKpos 3)
  have hTK : 0 < TK := mul_pos (pow_pos hσ 2) hT
  have hδ : 0 < s.toStep5.delta := mul_pos (by norm_num) s.t_mem.1
  have hδle : s.toStep5.delta ≤ 2 := by
    dsimp [Step5.delta]
    linarith [s.t_mem.2, s.tbar_mem.2]
  have hdilute' : ρ * a ^ 3 ≤ 2 * (s.sc.α0 ^ 3 / (16 * s.Dmin ^ 2)) :=
    (mul_le_mul_of_nonneg_right hρ.2 (pow_pos ha 3).le).trans hdilute
  obtain ⟨hDmin, hDrho, hαlo, hαhi, hthermal, hβ⟩ :=
    hrescale hα0 (by norm_num [kappaT]) (by linarith [s.Dmin_gt])
      s.temperature hδle ha hL hN hdilute' hT hTs hK8
  let q : ScaledParams :=
    { K := K, N := N, α := α, T := TK, t := s.t, M := s.M, m := s.toStep7.m D }
  have hqD : q.D .torus = D := by simp [ScaledParams.D, Domain.unitSize, q, D]
  have hqvalid : ScaledValid .torus q := by
    exact ⟨hKnat, hN, by norm_num [Domain.unitSize], hqD.symm ▸ hD, hTK⟩
  have hαwin : q.α ∈ Set.Icc (s.sc.α0 / 2) (2 * s.sc.α0) := by
    exact ⟨hαlo, hαhi.trans (by linarith)⟩
  have hwindow : ThermalWindow s.sc .torus q kappaT := by
    refine ⟨hqvalid, ?_, hαwin, ?_⟩
    · rw [hqD]
      linarith [s.Dmin_gt]
    · change TK ≤ kappaT * s.sc.α0 / log (q.D .torus)
      rw [hqD]
      exact (le_div_iff₀ (Real.log_pos (by linarith [s.Dmin_gt] : 1 < D))).2 hthermal
  have hD0 : s.D0 ≤ q.D .torus := by
    rw [hqD]
    exact (le_max_left _ _).trans (s.D1_spec.1.trans (s.Dmin_ge.trans hDmin))
  have hcfg : W.cfg .torus q.N q.K (q.r .torus) :=
    s.nonempty .torus q trivial hK100 hD0 hwindow
  have hjoint : (W.slab s.sc .torus q).JointBound
      (W.slab s.sc .torus q).P s.H1 s.p1 :=
    s.thermal .torus q trivial rfl hK100 hD0 hwindow
  have hinput : ScaledInput W s .torus q := by
    refine ⟨trivial, hqvalid, hcfg, rfl, rfl, ?_, ?_, hαwin, hβ, hjoint⟩
    · change s.toStep7.m D = s.toStep7.m (q.D .torus)
      rw [hqD]
    · rwa [hqD]
  have hr : q.r .torus = a / σ := by
    dsimp [ScaledParams.r, q, α, ρ, σ, ScaledParams.D, Domain.unitSize]
    field_simp
    <;> ring
  have hLscale : L / σ = (K : ℝ) := by
    dsimp [σ]
    field_simp
  obtain ⟨hdilate, hfs⟩ := hI.stiffDilation N L a σ T hN hL ha hσ hT
  have hcfgPhysical : W.cfg .torus N L a := by
    apply hdilate.mpr
    simpa only [hLscale, ← hr] using hcfg
  refine ⟨hcfgPhysical, ?_⟩
  rw [(hfs hcfgPhysical).2, hLscale, ← hr]
  have hbound := hscaled s q hinput hK0
  have hCs : 0 < s.toStep6.Csharp := q2a_csharp_pos s
  have hlast := hpower hαpos ha hρpos hD hDrho hCs hδ
  change s.toStep9.c1 * (ρ * a ^ 3) ^ (3 / 8 : ℝ) ≤ _
  apply hlast.trans
  have hneg : D ^ (-(3 / 4) : ℝ) / (16 * s.toStep6.Csharp * s.toStep5.delta) =
      1 / (16 * s.toStep6.Csharp * s.toStep5.delta * D ^ (3 / 4 : ℝ)) := by
    rw [Real.rpow_neg hD.le]
    ring
  rw [hneg]
  simpa only [hqD] using hbound.2.2.trans hbound.2.1

end SFLean.Skeleton
