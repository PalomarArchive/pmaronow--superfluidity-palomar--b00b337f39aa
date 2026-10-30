module

public import SFLean.Statements.Normal.Nodes
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section

/-!
# A simultaneous model for the normal-phase imports

Source: manuscript edaf382, Theorem 1.5 (`thm:main-normal`), nonemptiness witness.
The sample law is concentrated at one point, all winding and cycle data vanish,
and the bridge law has exactly the prescribed heat-sector weights.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SFLean.Normal

/-- The factor multiplying the next partition function in Lemma 4.1. -/
def normalModelInsertionFactor (j : ℕ) (L a β : ℝ) : ℝ :=
  j * lam β ^ 3 / (L ^ 3 * (1 - epsJ j L a)) *
    Real.exp (152 * Real.pi / 3 * (β * ((j : ℝ) - 1) * a /
      ((1 - epsJ j L a) * L ^ 3)))

/-- Positive partition functions whose consecutive ratios realize insertion. -/
def normalModelPartition : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | n + 1, L, a, β => normalModelPartition n L a β *
      (if 0 < normalModelInsertionFactor (n + 1) L a β then
        (normalModelInsertionFactor (n + 1) L a β)⁻¹ else 1)

theorem normal_model_partition_pos (n : ℕ) (L a β : ℝ) :
    0 < normalModelPartition n L a β := by
  induction n with
  | zero => norm_num [normalModelPartition]
  | succ n ih =>
    simp only [normalModelPartition]
    apply mul_pos ih
    split_ifs with h
    · exact inv_pos.mpr h
    · norm_num

theorem normal_model_insertion_factor_pos (j : ℕ) (L a β : ℝ)
    (hj : 1 ≤ j) (hL : 0 < L) (hβ : 0 < β) (he : epsJ j L a < 1) :
    0 < normalModelInsertionFactor j L a β := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hlam : 0 < lam β := Real.sqrt_pos.2 (by positivity)
  unfold normalModelInsertionFactor
  exact mul_pos (div_pos (mul_pos hj' (pow_pos hlam 3))
    (mul_pos (pow_pos hL 3) (sub_pos.mpr he))) (Real.exp_pos _)

/-- The weighted atomic law assigns exactly the printed mass to each sector. -/
def normalModelBridge (m : ℕ) (L β : ℝ) : Measure Z3 :=
  Measure.sum (fun k : Z3 =>
    ENNReal.ofReal (L ^ 3 * heat (m * β) (L ^ 2 * zsq k)) • Measure.dirac k)

theorem normal_model_bridge_sector (m : ℕ) (L β : ℝ) (k : Z3) :
    normalModelBridge m L β {ℓ | ℓ = k} =
      ENNReal.ofReal (L ^ 3 * heat (m * β) (L ^ 2 * zsq k)) := by
  classical
  simp [normalModelBridge, Measure.sum_apply, Measure.smul_apply,
    Measure.dirac_apply', Pi.single_apply]

/-- One-point zero-winding gas with unrestricted configuration domains. -/
abbrev normalModelGas : TorusGas where
  Ω := Unit
  adm := fun _ _ _ => True
  Z := normalModelPartition
  μ := fun _ _ _ _ => Measure.dirac ()
  W := fun _ _ _ _ _ => 0
  fs := fun _ _ _ _ => 0
  Loop := fun _ _ _ => Z3
  loopWind := fun _ _ _ k => k
  bridge := normalModelBridge
  cycles := fun _ _ _ _ _ => 0

theorem normal_model_basic : BasicStatement normalModelGas := by
  constructor
  · intro N L a β _
    exact ⟨normal_model_partition_pos N L a β,
      (inferInstance : IsProbabilityMeasure (Measure.dirac ()))⟩
  · intro L a β _ _ _
    exact ⟨True.intro, rfl⟩

theorem normal_model_mgf : Thm310MGFStatement normalModelGas := by
  intro N L a β h
  refine ⟨measurable_const, fun t => ?_⟩
  have hβ : 0 < β := h.2.2.2.1
  have hs : 0 ≤ sqNorm t := Finset.sum_nonneg (fun i _ => sq_nonneg (t i))
  have he : 0 ≤ β * N * sqNorm t / L ^ 2 := by positivity
  dsimp only [normalModelGas]
  rw [lintegral_const]
  simpa [dot] using
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr he)

theorem normal_model_sym : Thm310SymStatement normalModelGas := by
  intro N L a β _ σ s
  congr 1
  funext ω i
  simp

theorem normal_model_pc : PCStatement normalModelGas := by
  intro N L a β _
  have hW : W1 normalModelGas N L a β = (0 : Unit → ℝ) := by
    funext ω
    simp [W1]
  rw [hW, ProbabilityTheory.variance_zero]
  exact (mul_zero _).symm

theorem normal_model_domain_mono : DomainMonoStatement normalModelGas := by
  intro N j L a _ _
  trivial

theorem normal_model_insertion : Lemma41Statement normalModelGas := by
  intro j L a β hj hL _ hβ _ he
  refine ⟨True.intro, ?_⟩
  have hf := normal_model_insertion_factor_pos j L a β hj hL hβ he
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  change normalModelPartition n L a β ≤
    normalModelInsertionFactor (n + 1) L a β * normalModelPartition (n + 1) L a β
  rw [normalModelPartition, ite_eq_left hf]
  exact le_of_eq (by field_simp)

theorem normal_model_cycles : Lemma42Statement normalModelGas := by
  intro N L a β _ F _
  dsimp only [normalModelGas]
  simp

theorem normal_model_sectors : Lemma43iStatement normalModelGas := by
  intro m L β _ _ _
  exact ⟨measurable_id, normal_model_bridge_sector m L β⟩

theorem normal_model_winding : Lemma43iiStatement normalModelGas := by
  intro N L a β _
  exact Filter.Eventually.of_forall (fun _ => by simp [normalModelGas])

theorem normal_model_imports : NormalImports normalModelGas where
  basic := normal_model_basic
  mgf := normal_model_mgf
  sym := normal_model_sym
  pc := normal_model_pc
  domainMono := normal_model_domain_mono
  insertion := normal_model_insertion
  cycles := normal_model_cycles
  sectors := normal_model_sectors
  winding := normal_model_winding

theorem normal_model_density (k : ℕ) :
    rhoL ((k + 1) ^ 3) ((k : ℝ) + 1) = 1 := by
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  simp [rhoL, Nat.cast_pow, Nat.cast_add, Nat.cast_one, hk]

theorem normal_model_regime :
    NormalRegime 1 (1 / 1000) 1 (fun k => (k + 1) ^ 3)
      (fun k => (k : ℝ) + 1) := by
  refine ⟨by norm_num, le_rfl, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · apply tendsto_atTop_mono (fun k => ?_) tendsto_id
    exact le_trans (Nat.le_succ k) (Nat.le_self_pow (by norm_num : 3 ≠ 0) (k + 1))
  · exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  · simpa only [normal_model_density] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))

/-- Exact N14a contract: simultaneous imports, zero winding, and the explicit regime. -/
theorem node_n14a : NodeN14aStatement := by
  refine ⟨normalModelGas, normal_model_imports, ?_, normal_model_regime, ?_⟩
  · intro N L a β _
    exact Filter.Eventually.of_forall (fun _ => rfl)
  · intro k
    trivial

end SFLean.Normal
