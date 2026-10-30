module

public import SFLean.Full.Contrib.AFD.Dict

@[expose] public section

noncomputable section
open Set
open scoped BigOperators

namespace SFLean.Full.W.AFD04
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Thermal.Energy

/-- Centered periodic cell membership agrees with the integer remainder. -/
theorem centered_mod_iff (K : ℕ) (hK : 1 ≤ K) (x : ℝ) (v : ℤ)
    (hv0 : 0 ≤ v) (hvK : v < (K : ℤ)) :
    toIcoMod (show (0 : ℝ) < K by exact_mod_cast hK) (-(K : ℝ)/2) (x-v) ∈
      Ico (-1/2 : ℝ) (1/2) ↔ ⌊x+1/2⌋ % (K : ℤ) = v := by
  have hpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hKreal : (1 : ℝ) ≤ K := by exact_mod_cast hK
  constructor
  · intro hy
    obtain ⟨n, hn⟩ := ((toIcoMod_eq_iff hpos).mp rfl).2
    have hn' : x - (v : ℝ) =
        toIcoMod hpos (-(K : ℝ)/2) (x-v) + (n : ℝ) * (K : ℝ) := by
      simpa only [zsmul_eq_mul] using hn
    have hf : ⌊x+1/2⌋ = v + n * (K : ℤ) := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith [hy.1, hy.2]
    rw [hf, Int.add_emod]
    simp [Int.emod_eq_of_lt hv0 hvK]
  · intro hf
    let m : ℤ := ⌊x+1/2⌋
    let y : ℝ := x - m
    have hy : y ∈ Ico (-1/2 : ℝ) (1/2) := by
      have hlo := Int.floor_le (x+1/2)
      have hhi := Int.lt_floor_add_one (x+1/2)
      dsimp [y, m]
      constructor <;> linarith
    have hm : m = v + (m / (K : ℤ)) * (K : ℤ) := by
      have he := Int.emod_add_ediv_mul m (K : ℤ)
      rw [hf] at he
      exact he.symm
    have hmod : toIcoMod hpos (-(K : ℝ)/2) (x-v) = y := by
      apply (toIcoMod_eq_iff hpos).mpr
      refine ⟨⟨?_, ?_⟩, m / (K : ℤ), ?_⟩
      · linarith [hy.1]
      · linarith [hy.2]
      · have hmr : (m : ℝ) = (v : ℝ) + ((m / (K : ℤ) : ℤ) : ℝ) * (K : ℝ) := by
          exact_mod_cast hm
        simp only [zsmul_eq_mul]
        dsimp [y]
        linarith
    rw [hmod]
    exact hy

theorem inCell_iff_cellIndex (q : SUPT.Job) (v : Site)
    (hv : siteValid (energy q).geometry v) (x : Point) :
    SFLean.Full.Thermal.Slab.inCell (SUPT.native q).geometry v (WithLp.toLp 2 x) ↔
      cellIndex (energy q).geometry x = v := by
  simp only [SFLean.Full.Thermal.Slab.inCell, SUPT.native, energy, cellIndex,
    QuotientAddGroup.equivIcoMod_coe]
  rw [funext_iff]
  apply forall_congr'
  intro c
  have hvc : 0 ≤ v c ∧ (v c : ℝ) < (q.K.val : ℝ) := hv c
  simpa only [SUPT.length, SFLean.Full.Challenge.V2.Stiffness.integerLength,
    Int.floor_natCast] using
    centered_mod_iff q.K.val q.K.property (x c) (v c) hvc.1 (by exact_mod_cast hvc.2)

/-- The two counts use identical finite particle-label filters. -/
theorem count_eq_cellCount (q : SUPT.Job) (J : ℕ) (v : Site)
    (hv : siteValid (energy q).geometry v) (X : Config J) :
    SFLean.Full.Thermal.Slab.count (SUPT.native q).geometry v (configEquiv J X) =
      cellCount (energy q).geometry Finset.univ v X := by
  classical
  unfold SFLean.Full.Thermal.Slab.count cellCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  exact inCell_iff_cellIndex q v hv (X i)

theorem CellDictionaryStatement_holds : SFLean.Full.Contrib.AFD.CellDictionaryStatement := by
  intro q _ J A hA
  refine ⟨hA, ?_⟩
  intro X
  unfold SFLean.Full.Thermal.Spatial.cellTotal
  apply Finset.sum_congr rfl
  intro v hv
  rw [count_eq_cellCount q J v (hA v hv) X]

end SFLean.Full.W.AFD04
