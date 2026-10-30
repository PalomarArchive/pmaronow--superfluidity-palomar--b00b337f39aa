module

public import SFLean.Full.Fix2.THM1.Quantum

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Fix2.THM1
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def LatticeWeightsStatementV2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ LatticeWeightsStatement C

def ShellMaskBoundsStatementV2 (g : Geometry) (A : Finset Site) (h C : ℝ)
    (O : Set Point) (m : Masks) : Prop :=
  IsOpen O ∧ masksValid g O m ∧ regionSize g O ≤ C*(h+4)^3*(A.card : ℝ) ∧
    (∀ x, distanceTo g A x ≤ h → m.inside x = 1) ∧
    (∀ x, h+1 ≤ distanceTo g A x → m.inside x = 0) ∧
    (∀ x, maskCost m x ≤ if h < distanceTo g A x ∧ distanceTo g A x < h+1 then C else 0)

def ShellPenaltyAtStatementV2 (p : Parameters) (b a B E Cmask : ℝ) : Prop :=
  ∀ A : Finset Site, A.Nonempty → sitesValid p.geometry A → ∀ J, J ≤ p.N →
    ∀ W, smallField W → ∀ σ : State p.geometry J,
    stateValid (radius p) univ σ → finiteKinetic σ →
    ∀ h : ℝ, 0 ≤ h → ∃ O : Set Point, ∃ m : Masks,
      ShellMaskBoundsStatementV2 p.geometry A h Cmask O m ∧
      a*radius p*expect σ (fun X => ∑' v : Site,
        (if distanceTo p.geometry A (sitePoint v)+1 ≤ h then 1 else 0 : ℝ)*
        (cellCount p.geometry Finset.univ v X : ℝ)*((cellCount p.geometry Finset.univ v X : ℝ)-1)) +
      a*p.alpha*b⁻¹^3*(if 8 ≤ h then expect σ (localizedClose p.geometry A (scale p b)) else 0) -
      B*p.alpha*expect σ (particleSum (fun x => m.inside x ^ 2)) -
      expect σ (particleSum (maskCost m)) - E*p.alpha*(h+4)^3*(A.card : ℝ) ≤
        functional p W σ - freeEnergy p J W

def ShellPenaltyStatementV2 (Cinc : ℝ) : Prop :=
  0 < Cinc → ∃ a B E Cmask Centropy : ℝ,
    0 < a ∧ 0 < B ∧ 0 < E ∧ 0 < Cmask ∧ 0 < Centropy ∧
    KineticEntropyStatement (1/3) Centropy ∧
    ∀ (p : Parameters) (b : ℝ), spatialRegime p b →
    EnergyTargetStatement p (lowerConstant p.geometry) Cinc →
    TwoColorStatement p → ColorCountStatement p → CellEnergyStatement → NearEnergyStatement →
      ShellPenaltyAtStatementV2 p b a B E Cmask

/-- Averaging changes the constants: in particular the close coefficient pays exp(-8). -/
def AveragedPenaltyStatementV2 : Prop :=
  ∀ a B E Cmask : ℝ, 0 < a → 0 < B → 0 < E → 0 < Cmask →
    ∃ anew Bnew Enew : ℝ, 0 < anew ∧ anew ≤ Real.exp (-8)*a ∧ B ≤ Bnew ∧ E ≤ Enew ∧
      ∀ (p : Parameters) (b : ℝ), spatialRegime p b →
        ShellPenaltyAtStatementV2 p b a B E Cmask → AveragedPenaltyStatement p b anew Bnew Enew

/-- C is chosen after a,B,E; E may have either sign. -/
def ExpectedSquareStatementV2 : Prop :=
  ∀ a B E : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
    ∀ p : Parameters, parametersValid p → 1 ≤ density p → ExpectedSquareStatement p a B E C

theorem shellPenalty_forget_v2 (p : Parameters) (b a B E Cmask : ℝ)
    (h : ShellPenaltyAtStatementV2 p b a B E Cmask) : ShellPenaltyStatement p b a B E := by
  intro A hA hv J hJ W hW σ hσ hk s hs
  obtain ⟨O, m, hm, hh⟩ := h A hA hv J hJ W hW σ hσ hk s hs
  exact ⟨O, m, hm.1, hm.2.1, hh⟩

theorem penalty_assembly_v2 (p : Parameters) (d : ThermalData p.geometry)
    (b a B E : ℝ) (hp : parametersValid p) (hD : 1 ≤ density p) (ha : 0 < a)
    (ho : SpatialObservablesStatementV2 p) (hav : AveragedPenaltyStatement p b a B E)
    (hsq : ExpectedSquareStatementV2) :
    ∃ C : ℝ, 0 < C ∧ LocalPenaltyStatement p d b a C := by
  obtain ⟨C, hC, hh⟩ := hsq a B E ha
  exact ⟨C, hC, penalty_assembly p d b a B E C (ho hp.1) hav (hh p hp hD)⟩

theorem density_from_penalty_v2 (p : Parameters) (d : ThermalData p.geometry)
    (b a C : ℝ) (hp : parametersValid p) (ha : 0 ≤ a) (hb : 0 < b)
    (hd : GibbsCertificationStatementV2 p d) (hn : NonzeroSectorsStatement p)
    (ho : SpatialObservablesStatementV2 p) (hpen : LocalPenaltyStatement p d b a C) :
    FieldDensityStatement p d (Real.exp 1*C) :=
  density_from_penalty p d b a C hp.2.2.1 ha hb hd.2.2.1 hd.2.2.2.1 hn (ho hp.1) hpen

theorem squareCompletion_v2 (a B E : ℝ) (ha : 0 < a) (D n : ℝ) (hD : 1 ≤ D) :
    a/D*n*(n-1) - B*n - E ≥
      n - (((a+|B|+1)^2/(4*a))+max E 0)*D := by
  have hDp : 0 < D := by linarith
  have hs := sq_nonneg (2*a*n-(a+(B+1)*D))
  have hB : B ≤ |B| := le_abs_self B
  have hsq : (a+(B+1)*D)^2 ≤ (a+(|B|+1)*D)^2 := by
    have hb2 : |a+(B+1)*D| ≤ a+(|B|+1)*D := by
      calc
        _ ≤ |a| + |B+1| * |D| := by
          simpa [abs_mul] using abs_add_le a ((B+1)*D)
        _ ≤ a+(|B|+1)*D := by
          rw [abs_of_pos ha, abs_of_pos hDp]
          gcongr
          simpa using abs_add_le B 1
    calc
      _ = |a+(B+1)*D|^2 := (sq_abs _).symm
      _ ≤ _ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hb2
  have hab : 0 ≤ a+|B|+1 := by positivity
  have hlin : a+(|B|+1)*D ≤ (a+|B|+1)*D := by nlinarith
  have htot : (a+(B+1)*D)^2 ≤ ((a+|B|+1)*D)^2 := by
    apply hsq.trans
    exact (sq_le_sq₀ (by positivity) (by positivity)).2 hlin
  have he : E ≤ max E 0 * D := by
    have he0 : 0 ≤ max E 0 := le_max_right E 0
    nlinarith [le_max_left E 0]
  have hden : 0 < 4*a*D := by positivity
  apply (mul_le_mul_iff_of_pos_right hden).mp
  field_simp
  nlinarith

end SFLean.Full.Fix2.THM1
