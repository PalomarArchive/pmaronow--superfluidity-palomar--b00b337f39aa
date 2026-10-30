module

public import SFLean.W.THW046.TorusCore
public import OAI.Analysis.HardSphere.Geometry.LocalizedNearLabels

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW046

open SFLean.Full.Thermal.Energy

def scalarPullback (L : OAI.HardSphere.Length) (j : ℕ) :
    OAI.HardSphere.ScalarL2 j L →ₗᵢ[ℂ] Scalar (.torus L) j :=
  Lp.compMeasurePreservingₗᵢ ℂ (OAI.HardSphere.project j L) (project_preserving L j)

def jetPullback (L : OAI.HardSphere.Length) (j : ℕ) :
    OAI.HardSphere.Jet j L →ₗᵢ[ℂ] Jet (.torus L) j where
  toFun u := (scalarPullback L j u.1, fun p => scalarPullback L j (u.2 p))
  map_add' u v := by
    apply Prod.ext
    · exact map_add _ _ _
    · funext p
      exact map_add _ _ _
  map_smul' c u := by
    apply Prod.ext
    · exact (scalarPullback L j).map_smul c u.1
    · funext p
      exact (scalarPullback L j).map_smul c (u.2 p)
  norm_map' u := by
    change max ‖scalarPullback L j u.1‖ ‖fun p => scalarPullback L j (u.2 p)‖ =
      max ‖u.1‖ ‖u.2‖
    simp only [Prod.norm_def, Pi.norm_def, LinearIsometry.norm_map,
      LinearIsometry.nnnorm_map]

theorem scalarPullback_toLp {L : OAI.HardSphere.Length} {j : ℕ}
    {f : Config j → ℂ} {v : OAI.HardSphere.Configuration j L → ℂ}
    (hf : MemLp f 2 (configLaw (.torus L) j)) (hv : MemLp v 2 (torusLaw L j))
    (he : (fun X => v (OAI.HardSphere.project j L X)) = f) :
    scalarPullback L j (hv.toLp v) = hf.toLp f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (hv.toLp v) (project_preserving L j),
    (project_preserving L j).quasiMeasurePreserving.ae_eq_comp hv.coeFn_toLp,
    hf.coeFn_toLp] with X h1 h2 h3
  exact h1.trans (h2.trans ((congrFun he X).trans h3.symm))

theorem descendTest_pullback {L : OAI.HardSphere.Length} {j : ℕ} {r : ℝ}
    {f : Config j → ℂ} (hp : periodic (.torus L) j f)
    (hs : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hz : tsupport f ⊆ allowed (.torus L) r j univ)
    (hf : MemLp f 2 (configLaw (.torus L) j))
    (hd : ∀ p, MemLp (derivative j f p) 2 (configLaw (.torus L) j)) :
    jetPullback L j (descendTest hp hs hz).jet =
      (hf.toLp f, fun p => (hd p).toLp (derivative j f p)) := by
  apply Prod.ext
  · exact scalarPullback_toLp hf (descendTest hp hs hz).memLp (descend_project hp)
  · funext p
    apply scalarPullback_toLp (hd p) ((descendTest hp hs hz).partial_memLp p)
    funext X
    rw [OAI.HardSphere.coordDerivative_project]
    change fderiv ℝ (fun Y => descend f (OAI.HardSphere.project j L Y)) X
      (Pi.single p.1 (Pi.single p.2 1)) = derivative j f p X
    rw [descend_project hp]
    rfl

theorem formDomain_torus_lift {L : OAI.HardSphere.Length} {j : ℕ} {r : ℝ}
    {u : Jet (.torus L) j} (hu : u ∈ formDomain (.torus L) r j univ false) :
    ∃ v ∈ OAI.HardSphere.dirichletDomain j L r, jetPullback L j v = u := by
  have hc : IsClosed ((jetPullback L j) '' OAI.HardSphere.dirichletDomain j L r) :=
    (jetPullback L j).isometry.isClosedEmbedding.isClosedMap _ isClosed_closure
  apply hc.closure_subset_iff.mpr ?_ hu
  rintro u ⟨f, hs, hp, _, hz, _, hf, hd, rfl⟩
  exact ⟨(descendTest hp hs hz).jet, subset_closure ⟨_, rfl⟩,
    descendTest_pullback hp hs hz hf hd⟩

theorem selectedKinetic_pullback {L : OAI.HardSphere.Length} {j : ℕ}
    (I : Finset (Fin j)) (v : OAI.HardSphere.Jet j L) :
    selectedKinetic I (jetPullback L j v) = OAI.HardSphere.selectedEnergy (fun i => i ∈ I) v := by
  classical
  simp only [selectedKinetic, jetPullback, LinearIsometry.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, LinearIsometry.norm_map, OAI.HardSphere.selectedEnergy]
  exact Finset.sum_subtype I (fun _ => Iff.rfl) (fun i => ∑ c : Fin 3, ‖v.2 (i,c)‖^2)

theorem nearExpect_pullback {L : OAI.HardSphere.Length} {j : ℕ}
    (I : Finset (Fin j)) (s : ℝ) (v : OAI.HardSphere.Jet j L) :
    ENNReal.ofReal (vectorExpect (jetPullback L j v) (fun X => nearCount (.torus L) I s X)) =
      ∫⁻ X, ((OAI.HardSphere.nearLabels (fun i => i ∈ I) s X).card : ℝ≥0∞) *
        ENNReal.ofReal (‖v.1 X‖^2) ∂torusLaw L j := by
  rw [vectorExpect, ofReal_integral_eq_lintegral_ofReal
    (nearCount_integrable I s (jetPullback L j v))
    (Eventually.of_forall (fun X => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))]
  have hm : Measurable (fun X : OAI.HardSphere.Configuration j L =>
      ((OAI.HardSphere.nearLabels (fun i => i ∈ I) s X).card : ℝ≥0∞) *
        ENNReal.ofReal (‖v.1 X‖^2)) :=
    ((measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp
      (OAI.HardSphere.nearLabels_card_measurable _ s)).mul
        ((Lp.stronglyMeasurable v.1).measurable.norm.pow_const 2).ennreal_ofReal
  rw [← (project_preserving L j).lintegral_comp hm]
  apply lintegral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving v.1 (project_preserving L j)] with X hX
  simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    nearCount_project I s X]
  change _ * ENNReal.ofReal (‖scalarPullback L j v.1 X‖^2) = _
  rw [show scalarPullback L j v.1 X = v.1 (OAI.HardSphere.project j L X) from hX]

theorem nearEnergy_torus {L : OAI.HardSphere.Length} (hg : geometryValid (.torus L))
    {r s : ℝ} {j : ℕ} (I : Finset (Fin j)) (u : Jet (.torus L) j)
    (hr : 0 < r) (hrs : r < s) (hs : s < 1)
    (hu : u ∈ formDomain (.torus L) r j univ false) :
    Integrable (fun X => (nearCount (.torus L) I s X : ℝ) * ‖u.1 X‖^2)
        (configLaw (.torus L) j) ∧
      nearConstant * r / s^3 * vectorExpect u (fun X => nearCount (.torus L) I s X) ≤
        selectedKinetic I u := by
  refine ⟨nearCount_integrable I s u, ?_⟩
  obtain ⟨v, hv, rfl⟩ := formDomain_torus_lift hu
  obtain ⟨K, hK, hL⟩ := hg.1
  have hKL : (100 : ℝ) ≤ L.val := by
    rw [hL]
    exact_mod_cast hK
  have hsize : 10*s ≤ L.val := by linarith
  have hsp : 0 < s := hr.trans hrs
  have h := OAI.HardSphere.dirichlet_near_energy (hr.trans hrs) hsize
    (fun i => i ∈ I) hr v hv
  change ENNReal.ofReal (nearConstant * r / s^3) *
    (∫⁻ X, ((OAI.HardSphere.nearLabels (fun i => i ∈ I) s X).card : ℝ≥0∞) *
      ENNReal.ofReal (‖v.1 X‖^2) ∂torusLaw L j) ≤
    ENNReal.ofReal (OAI.HardSphere.selectedEnergy (fun i => i ∈ I) v) at h
  rw [← nearExpect_pullback I s v, ← selectedKinetic_pullback I v,
    ← ENNReal.ofReal_mul (by unfold nearConstant; positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (selectedKinetic_nonneg I _)).mp h

end SFLean.Full.W.THW046
