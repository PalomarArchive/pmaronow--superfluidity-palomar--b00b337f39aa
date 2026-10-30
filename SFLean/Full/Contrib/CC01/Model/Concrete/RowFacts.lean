module

public import SFLean.Full.Contrib.CC01.Model.Concrete.Family

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace SFLean.Full.Contrib.CC01.Model.Concrete
open SFLean.Full.NCRI

theorem endpointKernel_markov (J : Measure ((R3 × R3) × Path)) :
    IsMarkovKernel (endpointKernel J) := by
  unfold endpointKernel
  split_ifs with h
  · letI := h
    infer_instance
  · infer_instance

theorem endpointRows_markov {N : ℕ} (hN : 0 < N) (M : Measure (Move N))
    (side : Bool) (zminus : ℝ) : IsMarkovKernel (endpointRows hN M side zminus).conditional := by
  letI := endpointKernel_markov (rowIntensity M side)
  change IsMarkovKernel ((endpointKernel (rowIntensity M side)).comap
    (fun e => (rowStart e,rowEnd side e)) (measurable_rowEndpoints side))
  infer_instance

theorem endpointRows_raw_mass {N : ℕ} (hN : 0 < N) (M : Measure (Move N))
    (side : Bool) (zminus : ℝ) (e : RowEnvironment N) :
    (endpointRows hN M side zminus).raw e univ = ENNReal.ofReal (zminus/2) := by
  let R := endpointRows hN M side zminus
  letI := endpointRows_markov hN M side zminus
  change (ENNReal.ofReal (zminus/2) • R.conditional e) univ = _
  rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]

theorem endpointRows_normalize {N : ℕ} (hN : 0 < N) (M : Measure (Move N))
    (side : Bool) (zminus : ℝ) (hz : 0 < zminus) (e : RowEnvironment N) :
    (endpointRows hN M side zminus).conditional e =
      SFLean.Full.NCRI.normalize ((endpointRows hN M side zminus).raw e) := by
  rw [SFLean.Full.NCRI.normalize, endpointRows_raw_mass]
  change _ = (ENNReal.ofReal (zminus/2))⁻¹ •
    (ENNReal.ofReal (zminus/2) • (endpointRows hN M side zminus).conditional e)
  rw [smul_smul, ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (half_pos hz)).ne' ENNReal.ofReal_ne_top, one_smul]

theorem endpointRows_mass_real {N : ℕ} (hN : 0 < N) (M : Measure (Move N))
    (side : Bool) (zminus : ℝ) (hz : 0 < zminus) (e : RowEnvironment N) :
    ((endpointRows hN M side zminus).raw e univ).toReal = zminus/2 := by
  rw [endpointRows_raw_mass, ENNReal.toReal_ofReal (half_pos hz).le]

def RowFactsAt (d : Context) (B : Bundle d) : Prop :=
  ∀ side : Bool, let R := if side then B.data.targetRows else B.data.sourceRows
    IsMarkovKernel R.conditional ∧ ∀ e,
      (R.raw e univ).toReal = lowerRowMass d.choices.t.val/2 ∧ R.conditional e = SFLean.Full.NCRI.normalize (R.raw e)

theorem ready_row_facts (d : Context) (hd : d.ready) : RowFactsAt d (readyBundle d hd) := by
  have hz := lowerRowMass_pos d.choices.t.property
  intro side
  cases side <;>
    exact ⟨endpointRows_markov _ _ _ _, fun e =>
      ⟨endpointRows_mass_real _ _ _ _ hz e, endpointRows_normalize _ _ _ _ hz e⟩⟩

theorem row_facts (d : Context) (hd : d.ready) : RowFactsAt d (bundle d) :=
  (congrArg (RowFactsAt d) (bundle_ready d hd)).mpr (ready_row_facts d hd)

/-- Only finiteness, endpoint geometry, and domination remain for the fixed row data. -/
def RowBoundsStatement : Prop :=
  SFLean.Full.NCRI.Local.PackageStatement → ∀ d, d.ready → ∀ side : Bool,
    let R := if side then (F d).targetRows else (F d).sourceRows
    IsFiniteMeasure R.outer ∧ ∀ᵐ e ∂ R.outer,
      dist (rowStart e) (rowEnd side e) ≤ 40 ∧
      R.raw e ≤ bridgeMeasure d.duration (rowStart e) (rowEnd side e)

theorem row_kernel_of_bounds (h : RowBoundsStatement) : RowKernelStatement F := by
  intro hLocal d hd side
  obtain ⟨hfinite,hbound⟩ := h hLocal d hd side
  have hf := row_facts d hd side
  refine ⟨hfinite,hf.1,?_⟩
  filter_upwards [hbound] with e he
  exact ⟨he.1,he.2,(hf.2 e).1.ge,(hf.2 e).2⟩

end SFLean.Full.Contrib.CC01.Model.Concrete
