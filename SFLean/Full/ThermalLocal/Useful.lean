module

public import SFLean.Full.ThermalLocal.Easy
public import SFLean.Full.ThermalLocal.TrialFacts
public import SFLean.Full.ThermalLocal.DonorUseful

@[expose] public section

/-! The literal deterministic certificate-to-useful-label theorem. -/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace SFLean.Full.ThermalLocal
open SFLean.Full.Defs.Paths

def GeometryEventuallyStatement : Prop :=
  ∀ A b t : ℝ, 0 < A → 0 < b → 0 < t →
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ D α : ℝ, D₀ ≤ D → 0 < α → α ≤ A →
    ∀ (L : Length), 50 < L.val → ∀ C ell theta H : ℝ,
      GeometryConditions L (Parameters.mk D α t b C ell theta H)
def EndpointLocalStatement : Prop :=
  ∀ (N K : ℕ) (L : Length), 50 < L.val → ∀ (p : Parameters) (v : Fin 3 → Fin K)
    (c : Point), projectPoint L c = cellCenter L v →
    ∀ (x : ConfigurationPath N L) (i : Fin N), eligible L p v i x →
    ∀ y z : Point, projectPoint L y = x zeroTime i → projectPoint L z = x oneTime i →
    ‖y-c‖ ≤ 3 → ‖z-c‖ ≤ 3 → localEndpoints L c x i y z

theorem geometry_eventually : GeometryEventuallyStatement := by
  intro A b t hA hb ht
  have hclose : Tendsto (fun D : ℝ => b*D^(-(1/3):ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).const_mul b
  obtain ⟨D₀,hD₀⟩ := eventually_atTop.mp
    ((OAI.HardSphere.Bridge.source_trial_geometry hA hb ht).and
      (hclose.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))))
  refine ⟨max 1 D₀, le_max_left _ _, ?_⟩
  intro D α hDD hα hαA L hL C ell theta H
  obtain ⟨hg,hc⟩ := hD₀ D ((le_max_right _ _).trans hDD)
  rcases hg α hα hαA with
    ⟨hD,hn,hr,hsmall,hτ,hnscale,hw0,hw1,hwindow,hlarge,hdrift,hdrift',hwin,hrelax,hiso⟩
  have hDp : 0 < D := zero_lt_one.trans_le hD
  refine ⟨hDp,hα,ht,hb,(div_le_one ht).mp hw1,?_,?_,by linarith⟩
  · exact hsmall.trans_lt (by linarith)
  · change b*D^(-(1/3):ℝ)/8 < L.val/2
    linarith

theorem endpoint_local : EndpointLocalStatement := by
  intro N K L hL p v c hc x i hi y z hy hz hny hnz
  let : Fact (0 < L.val) := ⟨L.property⟩
  refine ⟨hy,hz,?_,?_⟩
  · have hcell : projectPoint L y ∈ cell L (projectPoint L c) := by
      rw [hy,hc]
      exact hi.1
    intro j
    have hcoord : |y j-c j| ≤ 3 := (norm_le_pi_norm (y-c) j).trans hny
    have hrange : y j-c j ∈ Ico (-L.val/2) (-L.val/2+L.val) :=
      ⟨by have := (abs_le.mp hcoord).1; linarith,
        by have := (abs_le.mp hcoord).2; linarith⟩
    have hrep := hcell j
    change ((AddCircle.equivIco L.val (-L.val/2))
      ((y j : AddCircle L.val)-(c j : AddCircle L.val))).val ∈ Ico (-1/2:ℝ) (1/2) at hrep
    rw [← AddCircle.coe_sub, AddCircle.equivIco_coe_eq hrange] at hrep
    simpa only [targetCell, targetOffset, Matrix.cons_val_zero, Pi.zero_apply, add_zero] using hrep
  · rw [← local_distance_eq L z c (hnz.trans (by norm_num)) hL, hz,hc]
    exact hi.2.1

theorem strong_transfer {N : ℕ} (L : Length) (p : Parameters) (hp : GeometryConditions L p)
    (hL : 50 < L.val) (c y z : Point) (x : ConfigurationPath N L) (i : Fin N)
    (h : OAI.HardSphere.Bridge.StrongExcept (halfMesh p) p.t (radius p) (oscillationBound p)
      p.Creg (endpointScale p) (legEndpointTime p) y z c
      (fun j => OAI.HardSphere.onePathAt j x) i (targetCell c)) : strong L p c y z x i := by
  intro j
  simpa only [coordinateLebesgue_eq, trial_law_correspondence p.t y z,
    success_correspondence N L p hp hL c x i] using h j

theorem enumerate_finset {N : ℕ} (E : Finset (Fin N)) :
    ∃ label : Fin E.card → Fin N, Function.Injective label ∧ Finset.univ.image label = E := by
  classical
  let label : Fin E.card → Fin N := fun k => (E.equivFin.symm k).val
  have hinj : Function.Injective label :=
    Subtype.val_injective.comp E.equivFin.symm.injective
  refine ⟨label,hinj,?_⟩
  ext i
  constructor
  · rintro hi
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
    exact (E.equivFin.symm k).property
  · intro hi
    exact Finset.mem_image.mpr ⟨E.equivFin ⟨i,hi⟩, Finset.mem_univ _, by simp [label]⟩

theorem useful_labels : UsefulLabelsStatement := by
  classical
  intro ell b Alo A H C hell hb hAlo hA hH hC
  have hC' : 64*(OAI.HardSphere.PathCutoff.meanCost+1) ≤ C := by
    rwa [← regularityThreshold_eq]
  obtain ⟨t₀,ht₀,hs⟩ := Donor.donor_certificate_useful ell b Alo A H C hell hb hAlo hA hH hC'
  refine ⟨min 1 t₀, lt_min zero_lt_one ht₀, min_le_left _ _, ?_⟩
  intro t ht htt
  obtain ⟨D₁,hD₁,hs⟩ := hs t ht (htt.trans (min_le_right _ _))
  obtain ⟨D₂,hD₂,hg⟩ := geometry_eventually A b t hA hb ht
  refine ⟨max D₁ D₂,hD₁.trans (le_max_left _ _),?_⟩
  intro D α hDD hαlo hαA N K _ L hL theta htheta p v c hc x hcert
  have hα : 0 < α := hAlo.trans_le hαlo
  have hp : GeometryConditions L p := hg D α ((le_max_right _ _).trans hDD) hα hαA L hL C ell theta H
  have hd : D₁ ≤ D := (le_max_left _ _).trans hDD
  let E := eligibleLabels L p v x
  obtain ⟨label,hinj,himage⟩ := enumerate_finset E
  have himage' : Finset.univ.image label =
      OAI.HardSphere.Groups.eligibleList (meshCount p) (radius p) (oscillationBound p)
        C (endpointScale p) (closeScale p) (endpointTime p) v x :=
    himage.trans (eligibleLabels_eq L p hp v x)
  have hcert' := (certificate_correspondence N K L p hp v x).mp hcert
  rw [endpointTime_eq_prefix hp] at hcert' himage'
  obtain ⟨y,z,hy,hz,hny,hnz,hbad⟩ := hs D α hd hαlo hαA N K E.card (halfMesh p) L hL rfl
    (legEndpointTime p) (legEndpointTime_physical hp) theta htheta v c hc x hcert'
      label hinj himage' (targetCell c)
      (fun j => (target_cells c j).1)
      (fun j => by rw [← coordinateLebesgue_eq]; exact (target_cells c j).2.1)
      (fun j u hu => (pi_norm_le_euclidean (u-c)).trans ((target_cells c j).2.2 u hu))
  let P : Fin E.card → Prop := fun k =>
    OAI.HardSphere.Bridge.StrongExcept (halfMesh p) p.t (radius p) (oscillationBound p)
      C (endpointScale p) (legEndpointTime p) (y k) (z k) c
      (fun j => OAI.HardSphere.onePathAt j x) (label k) (targetCell c)
  let good := Finset.univ.filter P
  have hmem (k : Fin E.card) : eligible L p v (label k) x := by
    have h : label k ∈ E := by rw [←himage]; exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
    exact (Finset.mem_filter.mp h).2
  have hsub : good.image label ⊆ usefulLabels L p v c x := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmem k⟩,y k,z k,?_,?_⟩
    · exact endpoint_local N K L hL p v c hc x (label k) (hmem k) (y k) (z k)
        (hy k) (hz k) (hny k) (hnz k)
    · exact strong_transfer L p hp hL c (y k) (z k) x (label k) (Finset.mem_filter.mp hk).2
  have hgood : (good.card : ℝ) ≤ ((usefulLabels L p v c x).card : ℝ) := by
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective good hinj] at hcard
    exact_mod_cast hcard
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  have hpart' : (good.card : ℝ) + ((Finset.univ.filter (fun k => ¬P k)).card : ℝ) = (E.card : ℝ) := by
    exact_mod_cast (by simpa [good] using hpart : good.card + (Finset.univ.filter (fun k => ¬P k)).card = E.card)
  have hfrac : (9/10:ℝ)*(E.card:ℝ) ≤ ((usefulLabels L p v c x).card : ℝ) := by
    change ((Finset.univ.filter (fun k => ¬P k)).card : ℝ) ≤ (E.card:ℝ)/10 at hbad
    linarith
  have hcount := certificate_eligible_count N K L p hp htheta v x hcert
  exact ⟨hcount,hfrac,by dsimp [E] at hfrac; nlinarith,certificate_start_bound N K L p v x hcert⟩

end SFLean.Full.ThermalLocal
