module

public import SFLean.Full.Thermal.Slab.SixTests
public import SFLean.Full.Thermal.Slab.MomentAssembly
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

/-! Plan S 3.2: two ordinary-slab supply propositions and their shared assembly. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths

def bulkCutoffValid (Omega : Set R3) (f : R3 → ℝ) : Prop :=
  ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧
  tsupport f ⊆ Omega ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
  Integrable (fun x => f x^2) euclideanLebesgue ∧
  Integrable (fun x => ‖fderiv ℝ f x‖^2) euclideanLebesgue ∧
  (euclideanLebesgue Omega).toReal/2 ≤ ∫ x, f x^2 ∂euclideanLebesgue ∧
  0 < ∫ x, f x^2 ∂euclideanLebesgue
def bulkEnergy (f : R3 → ℝ) : ℝ :=
  (∫ x, ‖fderiv ℝ f x‖^2 ∂euclideanLebesgue)/(∫ x, f x^2 ∂euclideanLebesgue)
/-- Infimum plus slack avoids making a nonequivariant choice of a bulk cutoff. -/
def shapeScale (Omega : Set R3) : ℝ :=
  max 1 (max ((euclideanLebesgue Omega).toReal^(-(1/3) : ℝ))
    (Real.sqrt (1+sInf {E : ℝ | ∃ f, bulkCutoffValid Omega f ∧ E = bulkEnergy f})))
def dilate (K : ℕ) (Omega : Set R3) : Set R3 := (fun x : R3 => (K:ℝ) • x) '' Omega

inductive Family where
  | torus
  | container
def familyGeometry (F : Family) (g : Geometry) : Prop :=
  match F, g with
  | .torus, .torus L => ∃ K : ℕ, 100 ≤ K ∧ L.val = K
  | .container, .container U => ∃ Omega : Set R3, ∃ K : ℕ,
      IsOpen Omega ∧ Bornology.IsBounded Omega ∧ Omega.Nonempty ∧
      shapeScale Omega ≤ K ∧ U = dilate K Omega
  | _, _ => False

/-- Only the numerical and physical guards of the Challenge application. -/
def supplyPoint (s : Spatial) (F : Family) (t D0 : ℝ) (q : Parameters) : Prop :=
  familyGeometry F q.geometry ∧ q.t = t ∧ 0 < q.N ∧ alphaWindow s q ∧
  0 < q.T ∧ temperatureWindow s q ∧ D0 ≤ density q ∧ delta q < beta q
theorem supplyPoint_mono (s : Spatial) (F : Family) (t : ℝ) {D D' : ℝ}
    (h : D ≤ D') (q : Parameters) (hq : supplyPoint s F t D' q) : supplyPoint s F t D q := by
  rcases hq with ⟨hg, ht, hN, ha, hT, hW, hD, hb⟩
  exact ⟨hg, ht, hN, ha, hT, hW, h.trans hD, hb⟩

def TorusJointAt (s : Spatial) (p H t D0 : ℝ) : Prop :=
  ∀ q : Parameters, supplyPoint s .torus t D0 q →
    jointBound s q H p 64 (oneSlabPaths q)
def ContainerJointAt (s : Spatial) (p H t D0 : ℝ) : Prop :=
  ∀ q : Parameters, supplyPoint s .container t D0 q →
    jointBound s q H p 64 (oneSlabPaths q)
def TorusJointSupply (s : Spatial) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∃ H tbar : ℝ, 0 < H ∧ tbar ∈ Ioc 0 1 ∧
    ∀ t ∈ Ioc 0 tbar, ∃ D0 : ℝ, 2 < D0 ∧ TorusJointAt s p H t D0
def ContainerJointSupply (s : Spatial) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∃ H tbar : ℝ, 0 < H ∧ tbar ∈ Ioc 0 1 ∧
    ∀ t ∈ Ioc 0 tbar, ∃ D0 : ℝ, 2 < D0 ∧ ContainerJointAt s p H t D0
def BothSupplyStatement (s : Spatial) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∃ H tbar : ℝ, 0 < H ∧ tbar ∈ Ioc 0 1 ∧
    ∀ t ∈ Ioc 0 tbar, ∃ D0 : ℝ, 2 < D0 ∧
      ∀ (F : Family) (depth : ℝ), 12 < depth → ∀ q : Parameters,
        supplyPoint s F t D0 q → jointBound s q H p depth (oneSlabPaths q)

def EndpointTestSupplyStatement (s : Spatial) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∃ D0 : ℝ, 2 < D0 ∧
    ∀ (F : Family) H t depth, 0 < t → t ≤ 1 → 12 < depth →
    ∀ q, supplyPoint s F t D0 q → ∀ j : Fin 6, j.val < 3 →
      singleTestBound s q H p depth (purifiedPaths q) j
def VisitorTestSupplyStatement (s : Spatial) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∃ H : ℝ, 0 < H ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ D0 : ℝ, 2 < D0 ∧
    ∀ (F : Family) depth, 12 < depth → ∀ q, supplyPoint s F t D0 q →
      singleTestBound s q H p depth (purifiedPaths q) 3
def DiameterTestSupplyStatement (s : Spatial) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∃ tbar : ℝ, tbar ∈ Ioc 0 1 ∧
    ∀ t ∈ Ioc 0 tbar, ∃ D0 : ℝ, 2 < D0 ∧
    ∀ (F : Family) H depth, 12 < depth → ∀ q, supplyPoint s F t D0 q →
      singleTestBound s q H p depth (purifiedPaths q) 5
def IrregularTestSupplyStatement (s : Spatial) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∃ D0 : ℝ, 2 < D0 ∧ ∀ (F : Family) H depth, 12 < depth →
    ∀ q, supplyPoint s F t D0 q →
      singleTestBound s q H p depth (purifiedPaths q) 4
def LawTransferSupplyStatement (s : Spatial) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ D0 : ℝ, 2 < D0 ∧
    ∀ (F : Family) q, supplyPoint s F t D0 q →
      PurifiedMarginalStatement q ∧ OrdinaryMarginalStatement q

theorem bothSupply_assembly (s : Spatial) (he : EndpointTestSupplyStatement s)
    (hv : VisitorTestSupplyStatement s) (hd : DiameterTestSupplyStatement s)
    (hi : IrregularTestSupplyStatement s) (hl : LawTransferSupplyStatement s) :
    BothSupplyStatement s := by
  intro p hp hp1
  have hb : 0 < testBase p := by unfold testBase; positivity
  have hb1 : testBase p < 1 := by
    unfold testBase
    exact pow_lt_one₀ (by positivity) (by linarith : p/6 < 1) (by norm_num)
  obtain ⟨De, hDe, hEnd⟩ := he (testBase p) hb hb1
  obtain ⟨H, hH, hVisit⟩ := hv (testBase p) hb hb1
  obtain ⟨tbar, htbar, hDiam⟩ := hd (testBase p) hb hb1
  refine ⟨H, tbar, hH, htbar, ?_⟩
  intro t ht
  have ht1 : t ≤ 1 := ht.2.trans htbar.2
  obtain ⟨Dv, hDv, hvq⟩ := hVisit t ht.1 ht1
  obtain ⟨Dd, hDd, hdq⟩ := hDiam t ht
  obtain ⟨Di, hDi, hiq⟩ := hi (testBase p) hb hb1 t ht.1 ht1
  obtain ⟨Dl, hDl, hlq⟩ := hl t ht.1 ht1
  let D0 := De+Dv+Dd+Di+Dl
  refine ⟨D0, by dsimp [D0]; linarith, ?_⟩
  intro F depth hdepth q hq
  have hqe := supplyPoint_mono s F t (by dsimp [D0]; linarith : De ≤ D0) q hq
  have hqv := supplyPoint_mono s F t (by dsimp [D0]; linarith : Dv ≤ D0) q hq
  have hqd := supplyPoint_mono s F t (by dsimp [D0]; linarith : Dd ≤ D0) q hq
  have hqi := supplyPoint_mono s F t (by dsimp [D0]; linarith : Di ≤ D0) q hq
  have hql := supplyPoint_mono s F t (by dsimp [D0]; linarith : Dl ≤ D0) q hq
  obtain ⟨hpur, hord⟩ := hlq F q hql
  apply transfer_jointBound s q H p depth hpur hord
  apply sixTest_assembly s q H p depth (purifiedPaths q) hp hp1
  intro j
  fin_cases j
  · exact hEnd F H t depth ht.1 ht1 hdepth q hqe 0 (by norm_num)
  · exact hEnd F H t depth ht.1 ht1 hdepth q hqe 1 (by norm_num)
  · exact hEnd F H t depth ht.1 ht1 hdepth q hqe 2 (by norm_num)
  · exact hvq F depth hdepth q hqv
  · exact hiq F H depth hdepth q hqi
  · exact hdq F H depth hdepth q hqd

theorem torusJointSupply (s : Spatial) (h : BothSupplyStatement s) : TorusJointSupply s := by
  intro p hp hp1
  obtain ⟨H, tb, hH, htb, hfamily⟩ := h p hp hp1
  refine ⟨H, tb, hH, htb, ?_⟩
  intro t ht
  obtain ⟨D0, hD0, hq⟩ := hfamily t ht
  exact ⟨D0, hD0, hq .torus 64 (by norm_num)⟩

theorem containerJointSupply (s : Spatial) (h : BothSupplyStatement s) : ContainerJointSupply s := by
  intro p hp hp1
  obtain ⟨H, tb, hH, htb, hfamily⟩ := h p hp hp1
  refine ⟨H, tb, hH, htb, ?_⟩
  intro t ht
  obtain ⟨D0, hD0, hq⟩ := hfamily t ht
  exact ⟨D0, hD0, hq .container 64 (by norm_num)⟩

end SFLean.Full.Thermal.Slab
