module

public import SFLean.Full.Thermal.Sandwich.Assembly
public import SFLean.Full.Thermal.Sandwich.Compression
public import SFLean.Full.Thermal.Sandwich.Kernels
public import SFLean.Full.Thermal.Sandwich.OperatorAdapters

@[expose] public section

/-! The colored moment bound, including its normalizing partition function. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators
namespace SFLean.Full.Thermal.Sandwich

variable {H F I J : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

structure SlabData (H F I J : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] where
  original : Hamiltonian H I
  colored : SandwichData F J
  V : H →L[ℂ] F
  U : H →ₗᵢ[ℂ] F
  beta : ℝ
  moment : ℝ

def testedOperator (D : SlabData H F I J) : H →L[ℂ] H :=
  D.V.adjoint.comp ((heat D.colored.base D.colored.time).comp D.V)

def outerOperator (D : SlabData H F I J) : H →L[ℂ] H :=
  heat D.original (D.beta - D.colored.time)

def SlabValid (D : SlabData H F I J) : Prop :=
  ValidSandwich D.colored ∧ HeatRegular D.original ∧ D.colored.time < D.beta ∧
    0 < heatTrace D.original D.beta ∧
    D.V = (multiplier D.colored.A 1).comp D.U.toContinuousLinearMap

def MomentTraceDominationStatement (D : SlabData H F I J) : Prop :=
  SlabValid D → D.moment ≤ trace D.original.basis (outerOperator D * testedOperator D) /
    heatTrace D.original D.beta

def HeatPowerTraceStatement (K : Hamiltonian H I) : Prop :=
  HeatRegular K → ∀ β δ : ℝ, 0 < δ → δ < β →
    (heat K (β - δ)).IsPositive ∧
    FinitePowerTrace K.basis (heat K (β - δ)) (β / (β - δ)) ∧
    powerTrace K.basis (heat K (β - δ)) (β / (β - δ)) = heatTrace K β

def PowerTraceNonnegativeStatement (a : HilbertBasis I ℂ H) : Prop :=
  ∀ (T : H →L[ℂ] H) (q : ℝ), T.IsPositive → 0 < q → FinitePowerTrace a T q →
    0 ≤ powerTrace a T q

def SandwichFactsStatement (S : SandwichData F J) : Prop :=
  ValidSandwich S → (sandwich S).IsPositive ∧ IsCompactOperator (sandwich S)

def NormalizedHolderAlgebraStatement : Prop :=
  ∀ β δ Z B Y R : ℝ, 0 < δ → δ < β → 0 < Z → 0 ≤ B → B ≤ Y →
    R ≤ Z ^ (1 / (β / (β - δ))) * B ^ (1 / (β / δ)) →
      R / Z ≤ (Y / Z) ^ (δ / β)

def ColoredComparisonStatement (D : SlabData H F I J) : Prop :=
  SlabValid D → D.moment ≤
    (heatTrace D.colored.tilted D.beta / heatTrace D.original D.beta) ^ (D.colored.time / D.beta)

theorem normalizedHolderAlgebra : NormalizedHolderAlgebraStatement := by
  intro β δ Z B Y R hδ hδβ hZ hB hBY hR
  have hβ : 0 < β := hδ.trans hδβ
  have hr : 0 ≤ δ / β := div_nonneg hδ.le hβ.le
  have hp : 1 / (β / (β - δ)) = 1 - δ / β := by field_simp
  have hq : 1 / (β / δ) = δ / β := by field_simp
  have hY : 0 ≤ Y := hB.trans hBY
  rw [hp, hq] at hR
  have hb := Real.rpow_le_rpow hB hBY hr
  have hR' : R ≤ Z ^ (1 - δ / β) * Y ^ (δ / β) :=
    hR.trans (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hZ.le _))
  have hzpow : Z ^ (δ / β) ≠ 0 := (Real.rpow_pos_of_pos hZ _).ne'
  calc
    R / Z ≤ (Z ^ (1 - δ / β) * Y ^ (δ / β)) / Z :=
      div_le_div_of_nonneg_right hR' hZ.le
    _ = (Y / Z) ^ (δ / β) := by
      rw [Real.div_rpow hY hZ.le, Real.rpow_sub hZ, Real.rpow_one]
      field_simp

theorem sandwichFacts (S : SandwichData F J)
    (hact : HeatActionStatement S.base) (hstrong : HeatStrongContinuityStatement S.base)
    (hheat : HeatPositiveCompactStatement S.base) (hsmooth : HeatSmoothingStatement S.base)
    (hmult : MultiplierCalculusStatement S.A) (hregular : EvolutionRegularityStatement S) :
    SandwichFactsStatement S := by
  intro hS
  have h := hregular hact hstrong hheat hsmooth hmult hS
  exact h.2.2.2.2.2

theorem coloredComparison (D : SlabData H F I J)
    (hmoment : MomentTraceDominationStatement D)
    (hheatpower : HeatPowerTraceStatement D.original)
    (hholder : PositiveTraceHolderStatement D.original.basis)
    (hpositive : CompressionPositiveCompactStatement H F)
    (hcompression : CompressionPowerTraceStatement D.original.basis D.colored.base.basis)
    (hnormalize : NormalizedCompressionIdentityStatement H F)
    (hmult : MultiplierCalculusStatement D.colored.A)
    (htracepos : PowerTraceNonnegativeStatement D.original.basis)
    (hfacts : SandwichFactsStatement D.colored)
    (hsandwich : LipschitzSandwichStatement D.colored) : ColoredComparisonStatement D := by
  intro hD
  let δ := D.colored.time
  let q := D.beta / δ
  have hδ : 0 < δ := hD.1.1
  have hpq := slabExponents D.beta δ hδ hD.2.2.1
  have hq : 0 < q := lt_trans zero_lt_one hpq.2.1
  obtain ⟨hX, hXK⟩ := hfacts hD.1
  have hnormalize := hnormalize D.colored.A (heat D.colored.base δ) D.V D.U
    ((hmult hD.1.2.2.2.1).2.1 1) hD.2.2.2.2
  have heq : testedOperator D = compression D.U (sandwich D.colored) := hnormalize
  obtain ⟨hXp, hXbound⟩ := hsandwich hD.1 q hq
  obtain ⟨hTp, hTbound⟩ := hcompression (sandwich D.colored) D.U hX hXK q hq hXp
  have hT := (hpositive (sandwich D.colored) D.U hX hXK).1
  rw [← heq] at hTp hTbound hT
  obtain ⟨houter, houterp, houtertrace⟩ := hheatpower hD.2.1 D.beta δ hδ hD.2.2.1
  have hh := hholder (outerOperator D) (testedOperator D) (D.beta / (D.beta - δ)) q
    hpq houter hT houterp hTp
  have hM := hmoment hD
  have hBT : 0 ≤ powerTrace D.original.basis (testedOperator D) q :=
    htracepos _ q hT hq hTp
  have hYY : q * δ = D.beta := by dsimp [q]; field_simp
  rw [hYY] at hXbound
  have hB := hTbound.trans hXbound
  have hR := hh.2
  change trace D.original.basis (outerOperator D * testedOperator D) ≤
    powerTrace D.original.basis (heat D.original (D.beta - δ)) (D.beta / (D.beta - δ)) ^
      (1 / (D.beta / (D.beta - δ))) * powerTrace D.original.basis (testedOperator D) q ^ (1 / q) at hR
  rw [houtertrace] at hR
  exact hM.trans (normalizedHolderAlgebra D.beta δ (heatTrace D.original D.beta)
    (powerTrace D.original.basis (testedOperator D) q) (heatTrace D.colored.tilted D.beta)
    (trace D.original.basis (outerOperator D * testedOperator D)) hδ hD.2.2.1
    hD.2.2.2.1 hBT hB hR)

theorem slabMomentTraceDomination {Y : Type*} [MeasurableSpace Y]
    (D : SlabData H F I J) (μ : Measure Y) (outer tested colored : Y → Y → ℝ)
    (houter : OuterKernelNonnegativeStatement μ outer)
    (hbound : LabelledDominationStatement μ tested colored)
    (hmoment : KernelMomentIdentityStatement μ outer tested D.moment (heatTrace D.original D.beta))
    (htrace : KernelTraceIdentityStatement μ outer colored
      (trace D.original.basis (outerOperator D * testedOperator D))) :
    MomentTraceDominationStatement D := by
  intro hD
  exact momentTraceDomination μ outer tested colored D.moment (heatTrace D.original D.beta)
    (trace D.original.basis (outerOperator D * testedOperator D)) hD.2.2.2.1 houter hbound hmoment htrace

end SFLean.Full.Thermal.Sandwich
