module

public import SFLean.W.F2LTO010.TrialLaw
public import SFLean.Full.Defs.Paths.LiftNodes
public import SFLean.Full.ThermalLocal.TrialCorrespondence

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2LTO010
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem lift_increment_eq (L : Length) (ω : C(Time,Torus L)) (z : C(Time,R3))
    (hz : isLift L ω z) (a b : Time) :
    liftedPath L ω a-liftedPath L ω b = z a-z b := by
  letI : Fact (0 < L.val) := ⟨L.property⟩
  have hl := Classical.epsilon_spec (p := isLift L ω) ⟨z,hz⟩
  change isLift L ω (liftedPath L ω) at hl
  ext c
  have hc (t : Time) :
      ((liftedPath L ω t c-z t c : ℝ) : AddCircle L.val) = 0 := by
    rw [AddCircle.coe_sub, hl t c, hz t c, sub_self]
  have hh := (AddCircle.isCoveringMap_coe L.val).const_of_comp
    (show Continuous (fun t : Time => liftedPath L ω t c-z t c) by fun_prop)
    (fun s t => (hc s).trans (hc t).symm) a b
  change liftedPath L ω a c-liftedPath L ω b c = z a c-z b c
  linarith

theorem diameterOn_le_of_lift (p : SlabParams) (ω : RowPath p) (z : C(Time,R3))
    (hz : isLift (side p) ω z) (A : Set Time) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ a ∈ A, ∀ b ∈ A, ‖z a-z b‖ ≤ B) : diameterOn p ω A ≤ B := by
  unfold diameterOn
  by_cases he : {d : ℝ | ∃ a ∈ A, ∃ b ∈ A, d = ‖lift p ω a-lift p ω b‖}.Nonempty
  · apply csSup_le he
    rintro d ⟨a,ha,b,hb,rfl⟩
    change ‖liftedPath (side p) ω a-liftedPath (side p) ω b‖ ≤ B
    rw [lift_increment_eq (side p) ω z hz a b]
    exact hbound a ha b hb
  · rw [Set.not_nonempty_iff_eq_empty.mp he, Real.sSup_empty]
    exact hB

theorem liftedDistance_le (f : C(Time,Fin 3 → ℝ)) (a b u w : Time) :
    ‖WithLp.toLp 2 (f (OAI.HardSphere.PathCutoff.intervalTime a b u))-
      WithLp.toLp 2 (f (OAI.HardSphere.PathCutoff.intervalTime a b w))‖ ≤
    OAI.HardSphere.PathCutoff.liftedDiameter a b (OAI.HardSphere.Bridge.pathCoordinates f) := by
  change _ ≤ ‖OAI.HardSphere.PathCutoff.liftedDiameterMap a b
    (OAI.HardSphere.Bridge.pathCoordinates f)‖
  have he : ‖WithLp.toLp 2 (f (OAI.HardSphere.PathCutoff.intervalTime a b u))-
      WithLp.toLp 2 (f (OAI.HardSphere.PathCutoff.intervalTime a b w))‖ =
    OAI.HardSphere.PathCutoff.liftedDiameterMap a b
      (OAI.HardSphere.Bridge.pathCoordinates f) (u,w) := by
    simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs,
      OAI.HardSphere.PathCutoff.liftedDiameterMap, OAI.HardSphere.Bridge.pathCoordinates]
  rw [he]
  exact (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm
      (OAI.HardSphere.PathCutoff.liftedDiameterMap a b
        (OAI.HardSphere.Bridge.pathCoordinates f)) (u,w))

theorem intervalTime_surjective (a b s : Time) (hab : a.val ≤ b.val)
    (hs : a.val ≤ s.val ∧ s.val ≤ b.val) :
    ∃ u : Time, OAI.HardSphere.PathCutoff.intervalTime a b u = s := by
  by_cases he : a.val = b.val
  · refine ⟨0,?_⟩
    rw [OAI.HardSphere.PathCutoff.intervalTime_zero]
    apply Subtype.ext
    linarith
  · have hlt : a.val < b.val := lt_of_le_of_ne hab he
    have hpos : 0 < b.val-a.val := by linarith
    refine ⟨⟨(s.val-a.val)/(b.val-a.val),
      div_nonneg (by linarith) hpos.le,
      (div_le_one hpos).mpr (by linarith)⟩,?_⟩
    apply Subtype.ext
    change (1-(s.val-a.val)/(b.val-a.val))*a.val+
      ((s.val-a.val)/(b.val-a.val))*b.val = s.val
    field_simp
    ring

theorem diameterOn_interval_le (p : SlabParams) (f : C(Time,Fin 3 → ℝ))
    (a b : Time) (hab : a.val ≤ b.val) (A : Set Time)
    (hA : ∀ s ∈ A, a.val ≤ s.val ∧ s.val ≤ b.val) :
    diameterOn p (trialProjection p f) A ≤
      OAI.HardSphere.PathCutoff.liftedDiameter a b (OAI.HardSphere.Bridge.pathCoordinates f) := by
  apply diameterOn_le_of_lift p (trialProjection p f) (vectorCurve f)
    (fun _ _ => rfl) A (norm_nonneg _)
  intro u hu w hw
  obtain ⟨u',rfl⟩ := intervalTime_surjective a b u hab (hA u hu)
  obtain ⟨w',rfl⟩ := intervalTime_surjective a b w hab (hA w hw)
  exact liftedDistance_le f a b u' w'

theorem meshWindow_representation (p : SlabParams) (j : Fin (2*mt p))
    (a : Time) (ha : a ∈ meshWindow p j.val) :
    ∃ u : Time, OAI.HardSphere.PathCutoff.meshTime j u = a := by
  have hn : 0 < (2*mt p : ℝ) := by exact_mod_cast j.pos
  have hlo : (j.val : ℝ) ≤ (2*mt p : ℝ)*a.val := by
    simpa only [mul_comm] using (div_le_iff₀ hn).mp ha.1
  have hhi : (2*mt p : ℝ)*a.val ≤ (j.val : ℝ)+1 := by
    have hh := (le_div_iff₀ hn).mp ha.2
    simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using hh
  refine ⟨⟨(2*mt p : ℝ)*a.val-j.val, by linarith, by linarith⟩,?_⟩
  apply Subtype.ext
  change ((j.val : ℝ)+((2*mt p : ℝ)*a.val-j.val))/((2*mt p : ℕ) : ℝ) = a.val
  push_cast
  have hm : (mt p : ℝ) ≠ 0 := by
    have : (0 : ℝ) < mt p := by linarith
    exact this.ne'
  field_simp [hm]
  <;> ring

theorem diameterOn_mesh_le (p : SlabParams) (f : C(Time,Fin 3 → ℝ))
    (j : Fin (2*mt p)) :
    diameterOn p (trialProjection p f) (meshWindow p j.val) ≤
      OAI.HardSphere.PathCutoff.liftedDiameter 0 1
        (fun c => (OAI.HardSphere.Bridge.pathCoordinates f c).comp
          ⟨OAI.HardSphere.PathCutoff.meshTime j, OAI.HardSphere.PathCutoff.meshTime_continuous j⟩) := by
  apply diameterOn_le_of_lift p (trialProjection p f) (vectorCurve f)
    (fun _ _ => rfl) _ (norm_nonneg _)
  intro a ha b hb
  obtain ⟨a',rfl⟩ := meshWindow_representation p j a ha
  obtain ⟨b',rfl⟩ := meshWindow_representation p j b hb
  have h := liftedDistance_le
    (f.comp ⟨OAI.HardSphere.PathCutoff.meshTime j,
      OAI.HardSphere.PathCutoff.meshTime_continuous j⟩) 0 1 a' b'
  have he (s : Time) : OAI.HardSphere.PathCutoff.intervalTime 0 1 s = s := by
    apply Subtype.ext
    simp [OAI.HardSphere.PathCutoff.intervalTime]
  have heq : OAI.HardSphere.Bridge.pathCoordinates
      (f.comp ⟨OAI.HardSphere.PathCutoff.meshTime j,
        OAI.HardSphere.PathCutoff.meshTime_continuous j⟩) =
      (fun c => (OAI.HardSphere.Bridge.pathCoordinates f c).comp
        ⟨OAI.HardSphere.PathCutoff.meshTime j, OAI.HardSphere.PathCutoff.meshTime_continuous j⟩) := by
    funext c
    ext t
    rfl
  rw [heq] at h
  simpa only [he, ContinuousMap.comp_apply, vectorCurve, ContinuousMap.coe_mk,
    OAI.HardSphere.PathCutoff.liftedDiameter] using h

def thermalParameters (p : SlabParams) : SFLean.Full.ThermalLocal.Parameters :=
  ⟨D p,p.α,p.t.val,p.sc.b0,p.sc.Creg,p.sc.ℓ,p.sc.θ0,1⟩

theorem thermal_geometry (p : SlabParams) (hp : standing p) :
    SFLean.Full.ThermalLocal.GeometryConditions (side p) (thermalParameters p) := by
  rcases hp with ⟨hb,hN,hK,hD,hα,ht,hβ,hlocal,hm,hM⟩
  have hαp : 0 < p.α := by linarith [hb.1,hα.1]
  have hKr : (2000 : ℝ) ≤ p.K.val := by exact_mod_cast hK
  rcases hlocal with ⟨hτlo,hτhi,hw,hrR,hdr,hrs,hs⟩
  refine ⟨by change 0 < D p; linarith,hαp,p.t.property,hb.2.2.2.2.1.1,?_,?_,?_,?_⟩
  · change (D p)⁻¹ ≤ p.t.val
    linarith [p.t.property]
  · change r p*D p^(1/12:ℝ) < (p.K.val : ℝ)/2
    linarith
  · change s0 p/8 < (p.K.val : ℝ)/2
    linarith
  · change (2 : ℝ) < p.K.val
    linarith

theorem regularLift_count (q : SFLean.Full.ThermalLocal.Parameters) (z : C(Time,R3))
    (n : ℕ) (hn : SFLean.Full.ThermalLocal.meshCount q = n)
    (h : SFLean.Full.ThermalLocal.regularLift q z) :
    (∀ j : Fin n, SFLean.Full.ThermalLocal.euclideanDiameter zeroTime oneTime
      (SFLean.Full.ThermalLocal.meshLift j z)/SFLean.Full.ThermalLocal.radius q ≤
        SFLean.Full.ThermalLocal.oscillationBound q) ∧
    ((n : ℝ)⁻¹*∑ j : Fin n, (1+SFLean.Full.ThermalLocal.euclideanDiameter zeroTime oneTime
      (SFLean.Full.ThermalLocal.meshLift j z)/SFLean.Full.ThermalLocal.radius q)^3 ≤ q.Creg) ∧
    SFLean.Full.ThermalLocal.euclideanDiameter zeroTime
      (SFLean.Full.ThermalLocal.endpointTime q) z ≤ SFLean.Full.ThermalLocal.endpointScale q ∧
    SFLean.Full.ThermalLocal.euclideanDiameter
      (SFLean.Full.ThermalLocal.reverse (SFLean.Full.ThermalLocal.endpointTime q)) oneTime z ≤
        SFLean.Full.ThermalLocal.endpointScale q := by
  subst n
  exact h

theorem regular_of_thermal (p : SlabParams) (hp : standing p)
    (f : C(Time,Fin 3 → ℝ))
    (hreg : SFLean.Full.ThermalLocal.regularLift (thermalParameters p) (vectorCurve f)) :
    regular p (trialProjection p f) := by
  have hg := thermal_geometry p hp
  have hr : 0 < r p := div_pos hg.2.1 hg.1
  have hn : 0 < mt p := Nat.ceil_pos.mpr (div_pos p.t.property (sq_pos_of_pos hr))
  have hcount : SFLean.Full.ThermalLocal.meshCount (thermalParameters p) = 2*mt p := by
    simp [SFLean.Full.ThermalLocal.meshCount, SFLean.Full.ThermalLocal.halfMesh,
      SFLean.Full.ThermalLocal.radius, thermalParameters, SFLean.Full.Torus.mt, r, two_mul]
  have hreg := regularLift_count (thermalParameters p) (vectorCurve f) _ hcount hreg
  have hos (j : Fin (2*mt p)) : oscillation p (trialProjection p f) j.val ≤
      SFLean.Full.ThermalLocal.euclideanDiameter zeroTime oneTime
        (SFLean.Full.ThermalLocal.meshLift j (vectorCurve f))/r p := by
    apply div_le_div_of_nonneg_right _ hr.le
    convert diameterOn_mesh_le p f j using 1
    rfl
  have hpow (j : Fin (2*mt p)) :
      (1+oscillation p (trialProjection p f) j.val)^3 ≤
      (1+SFLean.Full.ThermalLocal.euclideanDiameter zeroTime oneTime
        (SFLean.Full.ThermalLocal.meshLift j (vectorCurve f))/r p)^3 :=
    (show Odd 3 by decide).pow_le_pow.mpr (add_le_add le_rfl (hos j))
  have hsum : (∑ k ∈ Finset.range (2*mt p),
      (1+oscillation p (trialProjection p f) k)^3) ≤
      ∑ j : Fin (2*mt p),
        (1+SFLean.Full.ThermalLocal.euclideanDiameter zeroTime oneTime
          (SFLean.Full.ThermalLocal.meshLift j (vectorCurve f))/r p)^3 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum (fun j _ => hpow j)
  let e := SFLean.Full.ThermalLocal.endpointTime (thermalParameters p)
  have ht : 0 < p.t.val := p.t.property
  have he : e.val = (D p)⁻¹/(2*p.t.val) := by
    change (SFLean.Full.ThermalLocal.clampTime ((D p)⁻¹/(2*p.t.val))).val = _
    apply SFLean.Full.ThermalLocal.clampTime_val
    · exact div_nonneg (inv_nonneg.mpr hg.1.le) (by positivity)
    · apply (div_le_one (by positivity : 0 < 2*p.t.val)).mpr
      have hw : (D p)⁻¹ ≤ p.t.val := hg.2.2.2.2.1
      linarith
  have hf0 := diameterOn_interval_le p f zeroTime e e.property.1 (firstWindow p)
    (fun s hs => ⟨s.property.1,by rw [he]; exact hs⟩)
  have hf1 := diameterOn_interval_le p f
    (SFLean.Full.ThermalLocal.reverse e) oneTime
    (SFLean.Full.ThermalLocal.reverse e).property.2 (lastWindow p)
    (fun s hs => ⟨by change 1-e.val ≤ s.val; rw [he]; exact hs,s.property.2⟩)
  refine ⟨?_,?_,hf0.trans hreg.2.2.1,hf1.trans hreg.2.2.2⟩
  · intro k hk
    let j : Fin (2*mt p) := ⟨k,Finset.mem_range.mp hk⟩
    exact (hos j).trans (hreg.1 j)
  · calc
      _ = ((2*mt p : ℕ) : ℝ)⁻¹*
          (∑ k ∈ Finset.range (2*mt p), (1+oscillation p (trialProjection p f) k)^3) := by
        push_cast
        ring
      _ ≤ ((2*mt p : ℕ) : ℝ)⁻¹*
          ∑ j : Fin (2*mt p),
            (1+SFLean.Full.ThermalLocal.euclideanDiameter zeroTime oneTime
              (SFLean.Full.ThermalLocal.meshLift j (vectorCurve f))/r p)^3 :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ _ := hreg.2.1

theorem cutoff_of_donor (p : SlabParams) (hp : standing p) (v : Cell p)
    (f : C(Time,Fin 3 → ℝ))
    (hf : OAI.HardSphere.Bridge.TrialCutoff (side p) (mt p) (r p) (D p^(1/12:ℝ))
      p.sc.Creg (SFLean.Full.ThermalLocal.legEndpointTime (thermalParameters p)) (s0 p/8)
      (fun j => cellCenter p v j) f) : cutoffSuccess p v (trialProjection p f) := by
  have hg := thermal_geometry p hp
  have hK : (50 : ℝ) < (side p).val := by
    have : (2000 : ℝ) ≤ p.K.val := by exact_mod_cast hp.2.2.1
    change (50 : ℝ) < p.K.val
    linarith
  have hc := (SFLean.Full.ThermalLocal.trial_cutoff_correspondence
    (side p) (thermalParameters p) hg hK (fun j => cellCenter p v j) f).mpr hf
  refine ⟨regular_of_thermal p hp f hc.1,vectorCurve f,(fun _ _ => rfl),?_⟩
  intro s
  exact hc.2 s

end SFLean.Full.W.F2LTO010
