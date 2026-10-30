module

public import SFLean.W.ACAL25.Geometry
public import SFLean.W.ACAL25.Calculus

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped NNReal ENNReal Topology BigOperators
namespace SFLean.Full.W.ACAL25
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Fix2.THM1

def cellRoot (g : Geometry) (chi : ℝ → ℝ) (v : Site) (x : Point) : ℝ :=
  ∏ c : Fin 3, chi (coordinateDistance g x (sitePoint v) c)

theorem cellRoot_mem (g : Geometry) (chi : ℝ → ℝ) (hc : CentralBumpStatementV2 chi)
    (v : Site) (x : Point) : 0 ≤ cellRoot g chi v x ∧ cellRoot g chi v x ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg fun c _ => (hc.2.1 _).1
  · exact Finset.prod_le_one₀ (fun c _ => (hc.2.1 _).1) (fun c _ => (hc.2.1 _).2)

theorem cellRoot_nonzero (g : Geometry) (chi : ℝ → ℝ) (hc : CentralBumpStatementV2 chi)
    (v : Site) (x : Point) (h : cellRoot g chi v x ≠ 0) :
    ∀ c, coordinateDistance g x (sitePoint v) c < 5/12 := by
  intro c
  by_contra hn
  have hz : chi (coordinateDistance g x (sitePoint v) c) = 0 :=
    hc.2.2.2 _ (by rw [abs_of_nonneg (coordinateDistance_nonneg g x _ c)]; linarith)
  apply h
  exact Finset.prod_eq_zero (Finset.mem_univ c) hz

theorem cellRoot_disjoint (g : Geometry) (hg : geometryValid g)
    (chi : ℝ → ℝ) (hc : CentralBumpStatementV2 chi) (v w : Site)
    (hv : siteValid g v) (hw : siteValid g w) (hne : v ≠ w) (x : Point) :
    cellRoot g chi v x = 0 ∨ cellRoot g chi w x = 0 := by
  by_contra h
  push Not at h
  exact hne (central_site_unique g hg v w hv hw x
    (fun c => lt_trans (cellRoot_nonzero g chi hc v x h.1 c) (by norm_num))
    (fun c => lt_trans (cellRoot_nonzero g chi hc w x h.2 c) (by norm_num)))

theorem centralRoot_mem (g : Geometry) (hg : geometryValid g) (A : Finset Site)
    (hA : sitesValid g A) (chi : ℝ → ℝ) (hc : CentralBumpStatementV2 chi) (x : Point) :
    0 ≤ centralRootV2 g A chi x ∧ centralRootV2 g A chi x ≤ 1 :=
  disjoint_sum_mem A (fun v => cellRoot g chi v x)
    (fun v _ => (cellRoot_mem g chi hc v x).1)
    (fun v _ => (cellRoot_mem g chi hc v x).2)
    (fun v hv w hw hne => cellRoot_disjoint g hg chi hc v w (hA v hv) (hA w hw) hne x)

theorem centralRoot_one (g : Geometry) (hg : geometryValid g) (A : Finset Site)
    (hA : sitesValid g A) (chi : ℝ → ℝ) (hc : CentralBumpStatementV2 chi)
    (v : Site) (hv : v ∈ A) (x : Point)
    (hx : ∀ c, coordinateDistance g x (sitePoint v) c ≤ 1/3) :
    centralRootV2 g A chi x = 1 := by
  have hv1 : cellRoot g chi v x = 1 := by
    apply Finset.prod_eq_one
    intro c _
    exact hc.2.2.1 _ (by
      rw [abs_of_nonneg (coordinateDistance_nonneg g x _ c)]
      exact hx c)
  change ∑ w ∈ A, cellRoot g chi w x = 1
  rw [disjoint_sum_eq A _
    (fun v hv w hw hne => cellRoot_disjoint g hg chi hc v w (hA v hv) (hA w hw) hne x)
    hv (by rw [hv1]; norm_num), hv1]

theorem chi_lipschitz (chi : ℝ → ℝ) (hc : CentralBumpStatementV2 chi)
    (D : ℝ≥0) (hd : ∀ t, |deriv chi t| ≤ D) : LipschitzWith D chi := by
  apply lipschitzWith_of_nnnorm_deriv_le (hc.1.differentiable (by simp))
  intro t
  exact_mod_cast hd t

theorem cellRoot_lipschitz (g : Geometry) (chi : ℝ → ℝ)
    (hc : CentralBumpStatementV2 chi) (D : ℝ≥0) (hd : ∀ t, |deriv chi t| ≤ D)
    (v : Site) : LipschitzWith (3*D) (cellRoot g chi v) := by
  have hh := lipschitz_prod_unit Finset.univ
    (fun c x => chi (coordinateDistance g x (sitePoint v) c)) (fun _ => D)
    (fun c _ => by simpa only [mul_one, Function.comp_def] using
      (chi_lipschitz chi hc D hd).comp (coordinateDistance_lipschitz g v c))
    (fun _ _ _ => hc.2.1 _)
  have he : (∑ _ : Fin 3, D) = 3*D := by simp
  rw [he] at hh
  exact hh

theorem centralRoot_lipschitz (g : Geometry) (hg : geometryValid g) (A : Finset Site)
    (hA : sitesValid g A) (chi : ℝ → ℝ) (hc : CentralBumpStatementV2 chi)
    (D : ℝ≥0) (hd : ∀ t, |deriv chi t| ≤ D) :
    LipschitzWith (3*D) (centralRootV2 g A chi) :=
  disjoint_sum_lipschitz A (cellRoot g chi) (3*D)
    (fun v _ => cellRoot_lipschitz g chi hc D hd v)
    (fun v _ x => (cellRoot_mem g chi hc v x).1)
    (fun v hv w hw => cellRoot_disjoint g hg chi hc v w (hA v hv) (hA w hw))

theorem centralProfile_mem (g : Geometry) (hg : geometryValid g) (A : Finset Site)
    (hA : sitesValid g A) (chi : ℝ → ℝ) (hc : CentralBumpStatementV2 chi) (x : Point) :
    0 ≤ centralProfileV2 g A chi x ∧ centralProfileV2 g A chi x ≤ 1 := by
  have h := centralRoot_mem g hg A hA chi hc x
  dsimp [centralProfileV2]
  constructor <;> nlinarith

theorem centralProfile_one (g : Geometry) (hg : geometryValid g) (A : Finset Site)
    (hA : sitesValid g A) (chi : ℝ → ℝ) (hc : CentralBumpStatementV2 chi)
    (v : Site) (hv : v ∈ A) (x : Point)
    (hx : ∀ c, coordinateDistance g x (sitePoint v) c ≤ 1/3) :
    centralProfileV2 g A chi x = 1 := by
  simp only [centralProfileV2, centralRoot_one g hg A hA chi hc v hv x hx, one_pow]

theorem centralProfile_support (g : Geometry) (A : Finset Site)
    (chi : ℝ → ℝ) (hc : CentralBumpStatementV2 chi) :
    tsupport (centralProfileV2 g A chi) ⊆ centralRegion g A (1/2) := by
  let S : Set Point := ⋃ v ∈ A, {x | ∀ c, coordinateDistance g x (sitePoint v) c ≤ 5/12}
  have hs : IsClosed S := isClosed_biUnion_finset fun v _ => by
    simpa only [ofPred_forall] using
      (isClosed_iInter fun c => isClosed_le (coordinateDistance_lipschitz g v c).continuous
        (continuous_const : Continuous (fun _ : Point => (5/12 : ℝ))))
  have hf : Function.support (centralProfileV2 g A chi) ⊆ S := by
    intro x hx
    have hn : ∃ v ∈ A, cellRoot g chi v x ≠ 0 := by
      by_contra h
      push Not at h
      have hz : centralRootV2 g A chi x = 0 := Finset.sum_eq_zero h
      exact hx (by simp [centralProfileV2, hz])
    obtain ⟨v, hv, hn⟩ := hn
    exact mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv, fun c =>
      (cellRoot_nonzero g chi hc v x hn c).le⟩⟩
  intro x hx
  have hh := closure_minimal hf hs hx
  simp only [S, mem_iUnion, mem_ofPred_eq] at hh
  obtain ⟨v, hv, hh⟩ := hh
  exact ⟨v, hv, fun c => lt_of_le_of_lt (hh c) (by norm_num)⟩

end SFLean.Full.W.ACAL25
