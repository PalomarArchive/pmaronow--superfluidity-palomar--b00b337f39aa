module

public import SFLean.W.ACAL26.TorusTransfer

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology ComplexConjugate

namespace SFLean.Full.W.ACAL26
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

lemma real_orbital_square {L : OAI.HardSphere.Length}
    (m : OAI.HardSphere.SmoothMultiplier 1 L)
    (hr : ∀ X, conj (m.toFun X) = m.toFun X) (y : OAI.HardSphere.Torus L) :
    (m.orbital y).re ^ 2 = ‖m.orbital y‖^2 := by
  have hi : (m.orbital y).im = 0 := by
    have hh := congrArg Complex.im (hr (fun _ => y))
    simp only [Complex.conj_im] at hh
    change -(m.orbital y).im = (m.orbital y).im at hh
    linarith
  rw [← (Complex.abs_re_eq_norm.mpr hi), sq_abs]

lemma torus_cell_orbitals : ∃ B E : ℝ, 0 < B ∧ 0 < E ∧
    ∀ L : OAI.HardSphere.Length, 100 ≤ L.val → ∀ v : Site,
    ∃ w : Orbital, orbitalValid (.torus L) w ∧
      tsupport w.value ⊆ centralRegion (.torus L) {v} (1/8) ∧
      w.bound ≤ B ∧ w.cost ≤ E := by
  obtain ⟨B, E, hB, hE, hdonor⟩ := OAI.HardSphere.CellOrbital.uniform_orbitals
  refine ⟨B, E, hB, hE, ?_⟩
  intro L hL v
  let y : OAI.HardSphere.Torus L := pointProjection L (sitePoint v)
  let m := OAI.HardSphere.CellOrbital.normalized L (1/100) y
  obtain ⟨hr, hm, hb, he, hs⟩ := hdonor L (by linarith) y
  change (∀ X, conj (m.toFun X) = m.toFun X) at hr
  change (∫ z, ‖m.orbital z‖^2 ∂torusLaw L) = 1 at hm
  change m.orbitalBound ≤ B at hb
  change m.orbitalEnergy ≤ E at he
  change tsupport m.orbital ⊆ OAI.HardSphere.TightCutoff.near L.val (1/100) y at hs
  let w : Orbital := ⟨realTorusValue m, m.orbitalBound, m.orbitalEnergy⟩
  have hsquare (x : Point) : w.value x ^ 2 = ‖m.orbital (pointProjection L x)‖^2 :=
    real_orbital_square m hr _
  have hi : Integrable (fun z => ‖m.orbital z‖^2) (torusLaw L) :=
    (m.orbital_continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨w, ?_, ?_, hb, he⟩
  · refine ⟨realTorusValue_smooth m, ?_, ?_, ?_, sq_nonneg _, ?_, ?_, ?_⟩
    · intro z x
      change (m.orbital (pointProjection L (fun c => x c + L.val * (z c : ℝ)))).re = _
      congr 2
      funext c
      change ((x c + L.val * (z c : ℝ) : ℝ) : AddCircle L.val) = (x c : AddCircle L.val)
      rw [AddCircle.coe_add, mul_comm L.val, ← zsmul_eq_mul, AddCircle.coe_zsmul,
        AddCircle.coe_period, smul_zero, add_zero]
    · simp_rw [hsquare]
      exact (pointProjection_preserving L).integrable_comp_of_integrable hi
    · simp_rw [hsquare]
      exact (integral_pointProjection L (fun z => ‖m.orbital z‖^2)
        (m.orbital_continuous.norm.pow 2)).trans hm
    · intro x
      rw [hsquare]
      exact m.orbital_le_bound _
    · exact realTorusValue_gradient_integrable m
    · exact realTorusValue_energy m
  · intro x hx
    have h1 : pointProjection L x ∈ tsupport (fun z => (m.orbital z).re) :=
      tsupport_comp_subset_preimage (fun z => (m.orbital z).re) (pointProjection_continuous L) hx
    have h2 : pointProjection L x ∈ tsupport m.orbital :=
      tsupport_comp_subset (g := Complex.re) (by simp) m.orbital h1
    have hbox := OAI.HardSphere.TightCutoff.near_subset_box L.val (by norm_num : (0:ℝ) < 1/100) y
      (hs h2)
    refine ⟨v, by simp, ?_⟩
    intro c
    have hh := Set.mem_univ_pi.mp hbox c
    change dist (pointProjection L x c) (y c) ≤ 2 * (1/100) at hh
    change dist (pointProjection L x c) (y c) < 1/8
    linarith

end SFLean.Full.W.ACAL26
