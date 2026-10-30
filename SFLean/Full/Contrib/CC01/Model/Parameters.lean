module

public import SFLean.Full.NCRI.SlabGain
public import SFLean.W.LNX018.Density
public import SFLean.Proofs.Skeleton.MassBounds
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal Classical
namespace SFLean.Full.Contrib.CC01.Model
open SFLean.Full.NCRI

/-- All choices and physical parameters at one application of the model bridge. -/
structure Context where
  spatial : Spatial
  choices : Choices
  container : Set R3
  point : R3
  radius : ℝ
  scale : LatticeScale
  count : ℕ
  alpha : ℝ
  temperature : Temperature

def Context.D (d : Context) : ℝ := density d.container d.count (latticeLength d.scale)
def Context.H (d : Context) : ℕ := height d.radius d.scale.val
def Context.duration (d : Context) : Duration := choiceDuration d.choices
def Context.ready (d : Context) : Prop :=
  prepared d.spatial d.choices ∧ geometric d.container ∧ 0 < d.radius ∧
  Metric.closedBall d.point (2*d.radius) ⊆ d.container ∧
  volumeConditions d.container d.radius d.duration d.choices.H0 d.scale ∧
  scaledConditions d.spatial d.container d.count d.scale d.alpha d.temperature
    d.duration d.choices.Dmin

def Context.parameters (d : Context) : Local.Parameters where
  Ω := d.container
  N := d.count
  K := d.scale
  alpha := d.alpha
  temperature := d.temperature
  t := d.choices.t
  spatial := d.spatial
  groups := groupCount d.choices.toGroupChoice d.D
  perCell := d.choices.M

theorem group_bounds (s : Spatial) (c : GroupChoice) (hc : groupRanges s c) :
    1 ≤ c.M ∧ 4 ≤ badThreshold s c ∧ 1 ≤ lambda0 s c.toThermalChoice ∧
      (c.M : ℝ) ≤ lambda0 s c.toThermalChoice * badThreshold s c := by
  rcases hc with ⟨ht, hsize, _, _⟩
  rcases ht with ⟨_, _, _, _, _, _, _, hq, hq1⟩
  have hM : 1 ≤ c.M := by
    by_contra hn
    have hz : c.M = 0 := by omega
    simp only [hz, Nat.cast_zero, mul_zero] at hsize
    linarith
  have hfloor : 4 ≤ badThreshold s c := by
    apply Nat.le_floor
    change (4 : ℝ) ≤ usefulFraction s c.toThermalChoice * c.M / 4
    linarith
  refine ⟨hM, hfloor, (le_div_iff₀ hq).2 (by linarith), ?_⟩
  have hhalf := (Nat.div_two_lt_floor
    (show 1 ≤ usefulFraction s c.toThermalChoice * c.M / 4 by linarith)).le
  change (c.M : ℝ) ≤ 8 / usefulFraction s c.toThermalChoice *
    (⌊usefulFraction s c.toThermalChoice * c.M / 4⌋₊ : ℝ)
  rw [div_mul_eq_mul_div, le_div_iff₀ hq]
  linarith

theorem Context.standing (d : Context) (hd : d.ready) : Local.standing d.parameters := by
  rcases hd with ⟨hc, hΩ, _, _, hv, hi⟩
  rcases hi with ⟨hN, hα, hD, _, ht, _⟩
  have hg := hc.1.1
  rcases hg.1 with ⟨_, hs, _, _, ht1, _, _, _, _⟩
  have hlocal := hc.1.2.2.2.2.2.2.2 d.D hD
  exact ⟨hΩ, hs, hN, hv.1, lt_of_lt_of_le hc.1.2.2.1 hD, hα, ht1, ht,
    hlocal.2.2.2.2.2 d.alpha hα, hlocal.1, (group_bounds _ _ hg).1⟩

/-- The comparison data are fixed by the printed choices, rather than supplied as laws. -/
def comparison (d : Context) : SFLean.Surgery.ComparisonData where
  Rint := 123
  Cint := 247^3
  R := d.choices.constants.R
  Rc := d.choices.constants.Rc
  zlo := Real.toNNReal (lowerRowMass d.choices.t.val)
  zhi := Real.toNNReal ((8*Real.pi*d.choices.t.val) ^ (-(3/2) : ℝ))
  ηglob := Real.toNNReal
    ((247^3 : ℝ)*groupCount d.choices.toGroupChoice d.D*d.choices.M*
      d.choices.Ct*d.D ^ (-(1/4) : ℝ))
  η1 := Real.toNNReal (d.choices.Ct*d.D ^ (-(1/4) : ℝ))

theorem comparison_eta (d : Context) (hd : d.ready) :
    ((comparison d).ηloc : ℝ) =
      4*(247^3 : ℝ)*d.choices.Ct*d.D ^ (-(1/4) : ℝ) := by
  have hCt : 0 < d.choices.Ct := hd.1.1.1.1.2.2.2.2.2.2.1
  have hD : 0 ≤ d.D := by
    have hh := (d.standing hd).2.2.2.2.1
    change 2 < d.D at hh
    linarith
  have hnon : 0 ≤ d.choices.Ct*d.D ^ (-(1/4) : ℝ) :=
    mul_nonneg hCt.le (Real.rpow_nonneg hD _)
  simp only [SFLean.Surgery.ComparisonData.ηloc, comparison, NNReal.coe_mul,
    NNReal.coe_ofNat, NNReal.coe_natCast, Real.coe_toNNReal _ hnon]
  ring

theorem comparison_ratio (d : Context) :
    (comparison d).G = massRatio d.choices.t.val := by
  have hz := (lowerRowMass_pos d.choices.t.property).le
  have ht := d.choices.t.property
  have hu : 0 ≤ (8*Real.pi*d.choices.t.val) ^ (-(3/2) : ℝ) := Real.rpow_nonneg (by positivity) _
  simp only [SFLean.Surgery.ComparisonData.G, comparison, Real.coe_toNNReal _ hz,
    Real.coe_toNNReal _ hu, massRatio]

theorem comparison_mass (d : Context) (hd : d.ready) :
    SFLean.Surgery.MassParameters (comparison d) := by
  have hz := lowerRowMass_pos d.choices.t.property
  have ht := d.choices.t.property
  have hu : 0 ≤ (8*Real.pi*d.choices.t.val) ^ (-(3/2) : ℝ) := Real.rpow_nonneg (by positivity) _
  have he : lowerRowMass d.choices.t.val ≤
      (8*Real.pi*d.choices.t.val) ^ (-(3/2) : ℝ) := by
    convert (SFLean.Skeleton.node_mass_bounds d.choices.t.val
        ⟨ht, hd.1.1.1.1.2.2.2.2.1⟩).2 using 1 <;>
      norm_num [lowerRowMass, SFLean.Skeleton.zminus, SFLean.Skeleton.zplus,
      SFLean.Skeleton.gstar, neg_div]
  have hD := hd.2.2.2.2.2.2.2.1
  change d.choices.Dmin ≤ d.D at hD
  have heglob := (hd.1.1.2.2.2.2.2.2.2 d.D hD).2.2.1
  have hCt : 0 < d.choices.Ct := hd.1.1.1.1.2.2.2.2.2.2.1
  have hD0 : 0 < d.D := by have := hd.1.1.2.2.1; linarith
  constructor
  · exact_mod_cast (show 0 < Real.toNNReal (lowerRowMass d.choices.t.val) from
      Real.toNNReal_pos.mpr hz)
  constructor
  · exact Real.toNNReal_le_toNNReal he
  · change Real.toNNReal _ ≤ (1/2 : ℝ≥0)
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ (by positivity)]
    exact heglob

theorem surgery_numerics (d : Context) (hd : d.ready)
    (S : SFLean.SkeletonB.SurgeryModel)
    (hm : S.m = groupCount d.choices.toGroupChoice d.D)
    (hM : S.M = d.choices.M) (hst : S.mst = badThreshold d.spatial d.choices.toGroupChoice)
    (hcmp : S.cmp = comparison d) :
    0 ≤ (surgeryConstants d.choices.toRouteChoice).Cch ∧
    SFLean.SkeletonB.SurgeryNumerics S (surgeryConstants d.choices.toRouteChoice) d.H
      (groupBase d.spatial d.choices.toGroupChoice) (crossBase d.spatial d.choices.toGroupChoice)
      (lambda0 d.spatial d.choices.toThermalChoice) d.choices.epsilon d.choices.reconstruction := by
  have hc := hd.1
  have hv := hd.2.2.2.2.1
  have hD := hd.2.2.2.2.2.2.2.1
  have hn := hc.1.2.2.2.2.2.2.2 d.D hD
  have hgroup := group_bounds _ _ hc.1.1
  rcases hc.1.1 with ⟨ht, hsize, htail, _⟩
  rcases ht with ⟨hr, _, _, _, _, _, _, _, _⟩
  rcases hr with ⟨heps, hpmax, hpmaxHalf, hp1, hp1half, _, hepsκ, hch, _,
    hrec, hbase0, _, hbaseenv, hcrossenv, _, _, _⟩
  have hb : groupBase d.spatial d.choices.toGroupChoice < d.choices.pmax := by
    unfold groupBase
    linarith
  have hx : crossBase d.spatial d.choices.toGroupChoice < 2*d.choices.pmax := by
    unfold crossBase
    linarith
  refine ⟨hch, ?_⟩
  refine ⟨by have := hv.2.2.2.1; dsimp [Context.H]; omega,
    le_trans hc.1.2.2.2.2.2.2.1 hv.2.2.1,
    ⟨by unfold groupBase; positivity, by linarith⟩,
    ⟨by unfold crossBase; positivity, by linarith⟩, hgroup.2.2.1, ?_, heps, hepsκ,
    by change Real.log 4 + d.choices.constants.Cch*d.choices.epsilon ≤ _; linarith,
    le_min (hb.le.trans hbase0) (hb.le.trans hbaseenv), hx.le.trans hcrossenv, ?_, ?_⟩
  · rw [hM, hst]
    exact hgroup.2.2.2
  · rw [hst, hcmp, comparison_ratio, comparison_eta d hd]
    exact hn.2.2.2.1
  · rw [hcmp, comparison_eta d hd]
    exact hn.2.2.2.2.1

end SFLean.Full.Contrib.CC01.Model
