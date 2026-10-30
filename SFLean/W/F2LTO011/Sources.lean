module

public import SFLean.W.F2LTO011.Geometry

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO011

open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem inCell_iff_centered (p : SlabParams) (v : Cell p) (x : Torus (side p)) :
    inCell p v x ↔ x ∈ OAI.HardSphere.CellOrbital.centeredCell (side p)
      (OAI.HardSphere.CellOrbital.gridCenter (side p) v) := by
  let : Fact (0 < (side p).val) := ⟨(side p).property⟩
  have hK : (1 : ℝ) ≤ (side p).val := by
    change (1 : ℝ) ≤ p.K.val
    exact_mod_cast (Nat.succ_le_of_lt p.K.property)
  constructor
  · intro hx c
    obtain ⟨u,hu,he⟩ := hx c
    have hrange : u ∈ Ico (-(side p).val/2) (-(side p).val/2+(side p).val) :=
      ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have hsub : x c-(((v c).val : ℝ) : AddCircle (side p).val) =
        (u : AddCircle (side p).val) := by
      rw [he,AddCircle.coe_add]
      abel
    change ((AddCircle.equivIco (side p).val (-(side p).val/2))
      (x c-(((v c).val : ℝ) : AddCircle (side p).val))).val ∈ Ico (-1/2:ℝ) (1/2)
    rw [hsub,AddCircle.equivIco_coe_eq hrange]
    simpa only [neg_div] using hu
  · intro hx c
    let u := ((AddCircle.equivIco (side p).val (-(side p).val/2))
      (x c-(((v c).val : ℝ) : AddCircle (side p).val))).val
    refine ⟨u,?_,?_⟩
    · simpa only [u, OAI.HardSphere.CellOrbital.gridCenter, neg_div] using hx c
    · have he : (u : AddCircle (side p).val) =
          x c-(((v c).val : ℝ) : AddCircle (side p).val) := AddCircle.coe_equivIco
      rw [AddCircle.coe_add,he]
      abel

set_option maxHeartbeats 800000 in
theorem certificate_to_donor (p : SlabParams) (hp : standing p) (H : ℝ)
    [Nontrivial (Fin p.N)]
    (s : SlabSample p) (v : Cell p) (hc : certificate p H v s) :
    OAI.HardSphere.Groups.Certificate (2*mt p) (r p) (D p^(1/12 : ℝ)) p.sc.Creg
      (s0 p/8) (s0 p) p.sc.ℓ p.sc.θ0 H (D p) (endpoint p) v s.2.2 := by
  have hclose (X : Configuration p.N (side p)) :
      (OAI.HardSphere.localCloseLabels (side p) (s0 p)
        (OAI.HardSphere.CellOrbital.gridCenter (side p) v) X).card = closeCount p X v := by
    rw [← SFLean.Full.ThermalLocal.close_labels_correspondence]
    rfl
  refine ⟨?_, ?_, ?_, hc.2.2.2.1, ?_, ?_⟩
  · have hstart : OAI.HardSphere.CellOrbital.centeredCount (side p)
        (OAI.HardSphere.CellOrbital.gridCenter (side p) v) (s.2.2 0) =
          occupancy p (initial p s) v := by
      unfold OAI.HardSphere.CellOrbital.centeredCount occupancy
      congr 1
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact (inCell_iff_centered p v (initial p s i)).symm
    simpa only [hstart] using hc.1
  · rw [hclose]
    change (closeCount p (initial p s) v : ℝ) < p.sc.θ0*D p
    exact hc.2.1
  · rw [hclose]
    change (closeCount p (terminal p s) v : ℝ) < p.sc.θ0*D p
    exact hc.2.2.1
  · intro i hi
    apply regular_to_donor p hp (pathOf p s i)
    exact hc.2.2.2.2.1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  · apply lt_of_le_of_lt _ hc.2.2.2.2.2
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    obtain ⟨_,hvis,hlong⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvis⟩,?_⟩
    apply hlong.trans_le
    apply intervalDiameter_le_diameterOn p (pathOf p s i) 0 1 univ
    exact fun _ => mem_univ _

theorem confined_to_torus (p : SlabParams) (v : Cell p) (ω : RowPath p)
    (h : confined p v ω) :
    ∀ s : Time, torusDistance (side p) (ω s) (project (side p) (cellCenter p v)) ≤ 10 := by
  obtain ⟨z,hz,hbound⟩ := h
  intro s
  have he : project (side p) (z s) = ω s := funext (hz s)
  rw [←he]
  exact (torusDistance_project_le_norm (side p) _ _).trans (hbound s)

theorem confined_of_donor (p : SlabParams) (hp : standing p) (v : Cell p) (ω : RowPath p)
    (f : C(Time, Fin 3 → ℝ))
    (hf : OAI.HardSphere.Bridge.projectCurve (side p) f = SFLean.Full.ThermalLocal.oneCurve ω)
    (hconf : OAI.HardSphere.Bridge.TrialConfined (side p) (fun c => (v c).val) f) :
    confined p v ω := by
  have hL : 50 < (side p).val := by
    change (50 : ℝ) < p.K.val
    exact_mod_cast (show 50 < p.K.val by have := hp.2.2.1; omega)
  refine ⟨SFLean.Full.ThermalLocal.euclideanCurve f, ?_, ?_⟩
  · intro t c
    exact congrArg (fun g : ConfigurationPath 1 (side p) => g t 0 c) hf
  · intro s
    change ‖SFLean.Full.ThermalLocal.euclideanPoint (f s-(fun c => ((v c).val : ℝ)))‖ ≤ 10
    rw [← SFLean.Full.ThermalLocal.local_distance_eq (side p) (f s)
      (fun c => (v c).val) (hconf s).1 hL]
    exact (hconf s).2

theorem source_to_donor (p : SlabParams) (hp : standing p) (s : SlabSample p)
    (hs : validSample p s) (v : Cell p) (i : Row p) (hi : sourceEligible p s v i) :
    OAI.HardSphere.Groups.Eligible (2*mt p) (r p) (D p^(1/12 : ℝ)) p.sc.Creg
      (s0 p/8) (s0 p) (endpoint p) v i s.2.2 := by
  have hY (k : Row p) : s.2.2 0 k = s.1.1 k := (hs.2 k).1
  have hZ (k : Row p) : s.2.2 1 k = s.1.2 (s.2.1.val k) := (hs.2 k).2
  refine ⟨⟨?_, ?_, ?_⟩, regular_to_donor p hp (pathOf p s i) hi.2.2.2.2.1,
    confined_to_torus p v (pathOf p s i) hi.2.2.2.2.2⟩
  · rw [hY]
    exact (inCell_iff_centered p v _).mp hi.1
  · rw [hZ]
    exact hi.2.1
  · intro k hki
    rw [hY,hY,hZ,hZ]
    exact ⟨hi.2.2.1 k hki,hi.2.2.2.1 _ (s.2.1.property.1.ne hki)⟩

theorem donor_to_source (p : SlabParams) (hp : standing p) (H : ℝ)
    (s : SlabSample p) (hs : validSample p s) (v : Cell p) (hc : certificate p H v s)
    (i : Row p)
    (hi : OAI.HardSphere.Groups.Eligible (2*mt p) (r p) (D p^(1/12 : ℝ)) p.sc.Creg
      (s0 p/8) (s0 p) (endpoint p) v i s.2.2) : sourceEligible p s v i := by
  have hY (k : Row p) : s.2.2 0 k = s.1.1 k := (hs.2 k).1
  have hZ (k : Row p) : s.2.2 1 k = s.1.2 (s.2.1.val k) := (hs.2 k).2
  have hvis := OAI.HardSphere.Groups.eligible_in_visitors _ _ _ _ _ _ _ _ _ hi
  have hL : 50 < (side p).val := by
    change (50 : ℝ) < p.K.val
    exact_mod_cast (show 50 < p.K.val by have := hp.2.2.1; omega)
  obtain ⟨f,hf,_,_,hconf⟩ := OAI.HardSphere.Groups.eligible_near_lift hL _ _ _ _ _ _ _ v
    (fun c => (v c).val) rfl i s.2.2 hi
  refine ⟨?_, ?_, ?_, ?_, hc.2.2.2.2.1 i hvis,
    confined_of_donor p hp v (pathOf p s i) f hf hconf⟩
  · rw [←hY]
    exact (inCell_iff_centered p v _).mpr hi.1.1
  · rw [←hZ]
    exact hi.1.2.1
  · intro k hki
    rw [←hY,←hY]
    exact (hi.1.2.2 k hki).1
  · intro l hli
    obtain ⟨k,rfl⟩ := s.2.1.property.2 l
    rw [←hZ,←hZ]
    exact (hi.1.2.2 k (fun hki => hli (congrArg s.2.1.val hki))).2

theorem sourceRows_eq_donor (p : SlabParams) (hp : standing p) (H : ℝ)
    (s : SlabSample p) (hs : validSample p s) (v : Cell p) (hc : certificate p H v s) :
    sourceRows p s v = OAI.HardSphere.Groups.eligibleList (2*mt p) (r p)
      (D p^(1/12 : ℝ)) p.sc.Creg (s0 p/8) (s0 p) (endpoint p) v s.2.2 := by
  ext i
  simp only [sourceRows, OAI.HardSphere.Groups.eligibleList,
    Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨source_to_donor p hp s hs v i,donor_to_source p hp H s hs v hc i⟩

theorem standing_two_rows (p : SlabParams) (hp : standing p) : 1 < p.N := by
  have hK : (1 : ℝ) ≤ p.K.val := by exact_mod_cast p.K.property
  have hpow : (1 : ℝ) ≤ (p.K.val : ℝ)^3 := one_le_pow₀ hK
  have hNr : (2 : ℝ)*(p.K.val : ℝ)^3 < p.N := by
    have hd := hp.2.2.2.1
    change 2 < (p.N : ℝ)/(p.K.val : ℝ)^3 at hd
    exact (lt_div_iff₀ (by positivity)).1 hd
  have hn : (1 : ℝ) < p.N := by linarith
  exact_mod_cast hn

theorem sourceRows_bounds (p : SlabParams) (hp : standing p) (H : ℝ)
    (s : SlabSample p) (hs : validSample p s) (v : Cell p) (hc : certificate p H v s) :
    p.sc.ℓ*D p/2 ≤ ((sourceRows p s v).card : ℝ) ∧
      ((sourceRows p s v).card : ℝ) ≤ H*D p := by
  let : Nontrivial (Fin p.N) := Fin.nontrivial_iff_two_le.mpr (standing_two_rows p hp)
  have hcert := certificate_to_donor p hp H s v hc
  have hlo := OAI.HardSphere.Groups.certificate_eligible_count _ _ _ _ _ _ _ _ _ _ _ _ _ hcert
  rw [← sourceRows_eq_donor p hp H s hs v hc] at hlo
  have hsub : sourceRows p s v ⊆ visitors p s v := by
    intro i hi
    exact OAI.HardSphere.Groups.eligible_in_visitors _ _ _ _ _ _ _ _ _
      (source_to_donor p hp s hs v i (Finset.mem_filter.mp hi).2)
  refine ⟨?_, (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hc.2.2.2.1⟩
  have hD : 0 ≤ D p := by linarith [hp.2.2.2.1]
  have hθ := hp.1.2.2.2.1
  nlinarith

theorem certificate_H_lower (p : SlabParams) (hp : standing p) (H : ℝ)
    (s : SlabSample p) (hs : validSample p s) (v : Cell p) (hc : certificate p H v s) :
    p.sc.ℓ/2 ≤ H := by
  have hD : 0 < D p := by linarith [hp.2.2.2.1]
  have hb := sourceRows_bounds p hp H s hs v hc
  nlinarith

end SFLean.Full.W.F2LTO011
