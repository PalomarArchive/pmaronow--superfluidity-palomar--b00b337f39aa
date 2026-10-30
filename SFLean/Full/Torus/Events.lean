module

public import SFLean.Full.Torus.Vocabulary

@[expose] public section

/-! Six thermal tests, half-bridge probabilities, and accessibility, P:3321–3644. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Torus
open SFLean.Full.Defs.Paths

def initial (p : SlabParams) (s : SlabSample p) : Configuration p.N (side p) :=
  fun i => pathOf p s i zeroTime
def terminal (p : SlabParams) (s : SlabSample p) : Configuration p.N (side p) :=
  fun i => pathOf p s i oneTime
def occupancy (p : SlabParams) (X : Configuration p.N (side p)) (v : Cell p) : ℕ :=
  (Finset.univ.filter (fun i => inCell p v (X i))).card
/-- The existential competitor makes the singleton nearest distance infinite. -/
def closeCount (p : SlabParams) (X : Configuration p.N (side p)) (v : Cell p) : ℕ :=
  (Finset.univ.filter (fun i =>
    torusDistance (side p) (X i) (project (side p) (cellCenter p v)) ≤ 5 ∧
    ∃ j, j ≠ i ∧ torusDistance (side p) (X i) (X j) ≤ s0 p)).card
/-- Closed radius-12 hitting ball, as fixed in Plan S §3.2. -/
def visits (p : SlabParams) (v : Cell p) (ω : RowPath p) : Prop :=
  ∃ s : Time, torusDistance (side p) (ω s) (project (side p) (cellCenter p v)) ≤ 12
def visitors (p : SlabParams) (s : SlabSample p) (v : Cell p) : Finset (Row p) :=
  Finset.univ.filter (fun i => visits p v (pathOf p s i))
/-- Definition 8.4 (`def:thermal-certificate`), all six tests, P:3338–3346. -/
def certificate (p : SlabParams) (H : ℝ) (v : Cell p) (s : SlabSample p) : Prop :=
  p.sc.ℓ * D p ≤ occupancy p (initial p s) v ∧
  (closeCount p (initial p s) v : ℝ) < p.sc.θ0 * D p ∧
  (closeCount p (terminal p s) v : ℝ) < p.sc.θ0 * D p ∧
  ((visitors p s v).card : ℝ) ≤ H * D p ∧
  (∀ i ∈ visitors p s v, regular p (pathOf p s i)) ∧
  (((visitors p s v).filter (fun i =>
    1 < diameterOn p (pathOf p s i) univ)).card : ℝ) < p.sc.θ0 * D p
def jointBound (p : SlabParams) (H b : ℝ) : Prop :=
  ∀ A : Finset (Cell p), (ordinarySlab p) {s | ∀ v ∈ A, ¬ certificate p H v s} ≤
    ENNReal.ofReal (b ^ A.card)
def localScales (p : SlabParams) : Prop :=
  let τ := p.t.val / mt p
  r p ^ 2/2 ≤ τ ∧ τ ≤ (D p)⁻¹/2 ∧ (D p)⁻¹ < p.t.val/4 ∧
  r p * D p ^ (1/12 : ℝ) < 1 ∧ 60*τ/p.t.val ≤ r p ∧ r p < 3*s0 p/4 ∧ s0 p < 1/2
def standing (p : SlabParams) : Prop :=
  p.sc.Basic ∧ 0 < p.N ∧ 2000 ≤ p.K.val ∧ 2 < D p ∧
  p.α ∈ Icc (p.sc.α0/2) (2*p.sc.α0) ∧ p.t.val ≤ 1 ∧
  2*p.t.val < p.β.val ∧ localScales p ∧ 1 ≤ p.m ∧ 1 ≤ p.M
/-- Plan S §3.2 application input. Normalization and usefulness are separate nodes. -/
def TorusJointAt (sc : SFLean.Skeleton.Spatial) (b H t D0 : ℝ) : Prop :=
  ∀ p : SlabParams, p.sc = sc → 100 ≤ p.K.val → 0 < p.N → 2 < D p →
    D0 ≤ D p → p.t.val = t → p.α ∈ Icc (sc.α0/2) (2*sc.α0) →
    2*p.t.val < p.β.val → p.β.val⁻¹ ≤ sc.α0/(16*Real.log (D p)) → jointBound p H b
/-- Prop.8.5, with K≥100 and κT=1/16 fixed before the base. -/
def TorusSupplyStatement (sc : SFLean.Skeleton.Spatial) : Prop :=
  ∀ b ∈ Ioo (0 : ℝ) 1, ∃ H > 0, ∃ tbar ∈ Ioc (0 : ℝ) 1,
    ∀ t ∈ Ioc (0 : ℝ) tbar, ∃ D0 > 2, TorusJointAt sc b H t D0

def nearestLift (p : SlabParams) (center : R3) (x : Torus (side p)) : R3 :=
  center + WithLp.toLp 2 (fun c =>
    (QuotientAddGroup.equivIcoMod (side p).property (-((side p).val/2))
      (x c-(center c : AddCircle (side p).val))).val)
def minusTime (s : Time) : Time :=
  ⟨min 1 (2*s.val), le_min zero_le_one (by have := s.property.1; linarith), min_le_left _ _⟩
def plusTime (s : Time) : Time :=
  ⟨max 0 (2*s.val-1), le_max_left _ _, max_le zero_le_one (by have := s.property.2; linarith)⟩
def minusExtension (p : SlabParams) (b : C(Time,R3)) : RowPath p :=
  ⟨fun s => project (side p) (b (minusTime s)), by unfold minusTime project; fun_prop⟩
def plusExtension (p : SlabParams) (b : C(Time,R3)) : RowPath p :=
  ⟨fun s => project (side p) (b (plusTime s)), by unfold plusTime project; fun_prop⟩
def normalizedHalfBridge (p : SlabParams) (x y : R3) : Measure C(Time,R3) :=
  (normalizedEuclideanBridge 1 p.t (fun _ => x) (fun _ => y)).map
    (fun ω => containerParticlePath 1 ω 0)
def minusSuccess (p : SlabParams) (E : Exposed p) (i : Row p) (ω : RowPath p) : Prop :=
  halfMinus p (E.1.1 i) ω ∧
  ∀ k j η, E.2.2.2 k = Sum.inr (j,η) → ∀ s : Time, s.val ≤ 1/2 →
    r p < torusDistance (side p) (ω s) (η s)
def plusSuccess (p : SlabParams) (E : Exposed p) (j : Row p) (ω : RowPath p) : Prop :=
  halfPlus p (E.1.2 j) ω ∧
  ∀ k l η, E.2.2.2 k = Sum.inr (l,η) → ∀ s : Time, 1/2 ≤ s.val →
    r p < torusDistance (side p) (ω s) (η s)
def pMinus (p : SlabParams) (E : Exposed p) (i : Row p) (u : R3) : ℝ≥0∞ :=
  (normalizedHalfBridge p (nearestLift p (cellCenter p (anchor p E i)) (E.1.1 i)) u)
    {b | minusSuccess p E i (minusExtension p b)}
def pPlus (p : SlabParams) (E : Exposed p) (j : Row p) (u : R3) : ℝ≥0∞ :=
  if ‖nearestLift p u (E.1.2 j)-u‖ ≤ 20 then
    (normalizedHalfBridge p u (nearestLift p u (E.1.2 j)))
      {b | plusSuccess p E j (plusExtension p b)} else 0
/-- Definition 9.7 (`def:slab-access`), every one of seven unit target cells. -/
def accessible (p : SlabParams) (E : Exposed p) (i j : Row p) : Prop :=
  ∀ w ∈ targets p (anchor p E i),
    ENNReal.ofReal (0.99 : ℝ) ≤ (euclideanLebesgue.restrict (cellBox p w))
      {u | ENNReal.ofReal (0.9 : ℝ) ≤ pMinus p E i u * pPlus p E j u}
def accessibleCount (p : SlabParams) (z : Marked p) (a : ℕ) (v : Cell p) : ℕ :=
  ((groupRows p z.2 a v).filter (fun i => accessible p (expose p z) i (z.1.2.1.val i))).card
def vulnerable (p : SlabParams) (mst a : ℕ) (z : Marked p) : Finset (Cell p) :=
  Finset.univ.filter (fun v => accessibleCount p z a v < mst+2)
def bad (p : SlabParams) (mst a : ℕ) (z : Marked p) : Finset (Cell p) :=
  Finset.univ.filter (fun v => accessibleCount p z a v < mst)
def separated (p : SlabParams) (E : Exposed p) : Prop :=
  (∀ i ∈ rows p E, ∀ k, k ≠ i → s0 p < torusDistance (side p) (E.1.1 i) (E.1.1 k)) ∧
  (∀ j ∈ slots p E, ∀ l, l ≠ j → s0 p < torusDistance (side p) (E.1.2 j) (E.1.2 l))
def validSample (p : SlabParams) (s : SlabSample p) : Prop :=
  s.2.2 ∈ survives p.N (side p) (r p) ∧
    ∀ i, pathOf p s i zeroTime = s.1.1 i ∧ pathOf p s i oneTime = s.1.2 (s.2.1.val i)
def selected (p : SlabParams) (z : Marked p) : Prop :=
  validSample p z.1 ∧ ∀ v, z.2 v ∈ listChoices p z.1 v
def attained (p : SlabParams) (E : Exposed p) : Prop :=
  ∃ z, selected p z ∧ expose p z = E
def qu (p : SlabParams) (H : ℝ) : ℝ := 9*p.sc.ℓ/(20*H)
def mstar (p : SlabParams) (H : ℝ) : ℕ := ⌊qu p H*p.M/4⌋₊
def zminus (p : SlabParams) : ℝ :=
  0.98*(0.9 : ℝ)^2*((4*Real.pi*p.t.val)^(-3/2 : ℝ)*Real.exp (-100/p.t.val))^2
def zplus (p : SlabParams) : ℝ := (8*Real.pi*p.t.val)^(-3/2 : ℝ)

end SFLean.Full.Torus
