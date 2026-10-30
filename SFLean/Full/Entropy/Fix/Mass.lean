module

public import SFLean.Full.Entropy.Fix.TensorCutoff
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Order.Filter.AtTopBot.Prod

@[expose] public section

namespace SFLean.Full.Entropy.Fix
noncomputable section
open scoped BigOperators Topology
open Filter
variable {A B C : Type*} [Encodable A] [Encodable B] [Encodable C]

def tensorCode (x : (A × B) × C) : (ℕ × ℕ) × ℕ :=
  ((Encodable.encode x.1.1, Encodable.encode x.1.2), Encodable.encode x.2)

def tensorDecode (i : (ℕ × ℕ) × ℕ) : Option ((A × B) × C) :=
  match Encodable.decode₂ A i.1.1, Encodable.decode₂ B i.1.2, Encodable.decode₂ C i.2 with
  | some a, some b, some c => some ((a,b),c)
  | _, _, _ => none

theorem tensorCode_injective : Function.Injective (tensorCode (A := A) (B := B) (C := C)) := by
  intro x y h
  apply Prod.ext
  · apply Prod.ext
    · exact Encodable.encode_injective (congrArg (fun i => i.1.1) h)
    · exact Encodable.encode_injective (congrArg (fun i => i.1.2) h)
  · exact Encodable.encode_injective (congrArg Prod.snd h)

theorem tensorDecode_eq_some (i : (ℕ × ℕ) × ℕ) (x : (A × B) × C) :
    tensorDecode i = some x ↔ tensorCode x = i := by
  rcases x with ⟨⟨a,b⟩,c⟩
  rcases i with ⟨⟨i,j⟩,k⟩
  constructor
  · intro h
    unfold tensorDecode at h
    split at h
    · rename_i a' b' c' ha hb hc
      obtain ⟨rfl,rfl,rfl⟩ := Option.some.inj h
      exact Prod.ext (Prod.ext (Encodable.decode₂_eq_some.mp ha)
        (Encodable.decode₂_eq_some.mp hb)) (Encodable.decode₂_eq_some.mp hc)
    · contradiction
  · intro h
    have ha := congrArg (fun z => z.1.1) h
    have hb := congrArg (fun z => z.1.2) h
    have hc := congrArg Prod.snd h
    simp only [tensorCode] at ha hb hc
    simp [tensorDecode, Encodable.decode₂_eq_some.mpr ha,
      Encodable.decode₂_eq_some.mpr hb, Encodable.decode₂_eq_some.mpr hc]

def decodedDiagonal (s : Triple A B C) (i : (ℕ × ℕ) × ℕ) : ℝ :=
  match tensorDecode i with
  | some x => diagonal (coordinateBasis _) s.full x
  | none => 0

theorem decodedDiagonal_hasSum (s : Triple A B C) (hd : TripleDensity s) :
    HasSum (decodedDiagonal s) 1 := by
  have hz (i : (ℕ × ℕ) × ℕ) (hi : i ∉ Set.range (tensorCode (A := A) (B := B) (C := C))) :
      decodedDiagonal s i = 0 := by
    cases hx : tensorDecode (A := A) (B := B) (C := C) i with
    | none => simp [decodedDiagonal, hx]
    | some x => exact False.elim (hi ⟨x,(tensorDecode_eq_some i x).1 hx⟩)
  apply (tensorCode_injective.hasSum_iff hz).1
  convert hd.1.2 using 1
  funext x
  simp [decodedDiagonal, (tensorDecode_eq_some (tensorCode x) x).2 rfl]

def codeBox (n : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((Finset.range (n+1)) ×ˢ (Finset.range (n+1))) ×ˢ (Finset.range (n+1))

theorem codeBox_tendsto : Tendsto codeBox atTop atTop := by
  apply Filter.tendsto_atTop_finset_of_monotone
  · intro n m h
    exact Finset.product_subset_product
      (Finset.product_subset_product (Finset.range_mono (by omega))
        (Finset.range_mono (by omega))) (Finset.range_mono (by omega))
  · intro i
    refine ⟨max (max i.1.1 i.1.2) i.2, ?_⟩
    simp only [codeBox, Finset.mem_product, Finset.mem_range]
    omega

theorem localMass_eq_codeBox (s : Triple A B C) (n : ℕ) :
    localMassV2 s n = ∑ i ∈ codeBox n, decodedDiagonal s i := by
  simp only [localMassV2, localMatrixV2, Matrix.trace, Matrix.diag, Complex.re_sum,
    codeBox, Finset.sum_product, Fintype.sum_prod_type]
  simp only [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  simp only [decodedDiagonal, tensorDecode, finiteVector3V2]
  cases Encodable.decode₂ A a.val <;> cases Encodable.decode₂ B b.val <;>
    cases Encodable.decode₂ C c.val <;> simp [diagonal]

theorem decodedDiagonal_nonneg (s : Triple A B C) (hd : TripleDensity s)
    (i : (ℕ × ℕ) × ℕ) : 0 ≤ decodedDiagonal s i := by
  unfold decodedDiagonal
  split
  · exact hd.1.1.re_inner_nonneg_right _
  · exact le_rfl

theorem localMass_mem_Icc (s : Triple A B C) (hd : TripleDensity s) (n : ℕ) :
    localMassV2 s n ∈ Set.Icc 0 1 := by
  rw [localMass_eq_codeBox]
  refine ⟨Finset.sum_nonneg (fun i _ => decodedDiagonal_nonneg s hd i), ?_⟩
  rw [← (decodedDiagonal_hasSum s hd).tsum_eq]
  exact (decodedDiagonal_hasSum s hd).summable.sum_le_tsum _
    (fun i _ => decodedDiagonal_nonneg s hd i)

theorem local_mass_limit_v2 (A B C : Type*) [Encodable A] [Encodable B] [Encodable C] :
    LocalMassLimitStatementV2 A B C := by
  intro s hd
  simpa only [Function.comp_def, ← localMass_eq_codeBox] using (decodedDiagonal_hasSum s hd).comp codeBox_tendsto

end
end SFLean.Full.Entropy.Fix
