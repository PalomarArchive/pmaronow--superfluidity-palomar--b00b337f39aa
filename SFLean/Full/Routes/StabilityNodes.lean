module

public import SFLean.Full.Routes.RouterNodes

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Routes

def stabilityContext {K : ℕ} (P Q : List (Cell K))
    (r s : Set (Cell K) → Option (List (Cell K))) (R Rc : ℕ) : Prop :=
  validPeriod K ∧ closed P ∧ closed Q ∧ 0 < P.length ∧ 0 < Q.length ∧
    componentLocal P r ∧ componentLocal Q s ∧ R+2 ≤ Rc

def localChanges {K : ℕ} (B₀ B₁ B₂ : Finset (Cell K))
    (γ γ' : Option (List (Cell K))) : Prop :=
  (↑(symmDiff B₁ B₀) : Set (Cell K)) ⊆ near 1 (outputCells γ') ∧
    (↑(symmDiff B₂ B₀) : Set (Cell K)) ⊆ near 1 (outputCells γ)

def feasiblePairs {K : ℕ} (V B₀ : Finset (Cell K))
    (r s : Set (Cell K) → Option (List (Cell K))) :
    Finset (Option (List (Cell K)) × Option (List (Cell K))) :=
  ((V.powerset ×ˢ V.powerset).filter fun b =>
    localChanges B₀ b.1 b.2 (r b.1) (s b.2)).image fun b => (r b.1,s b.2)

def LocalizationStatement : Prop :=
  ∀ K (P Q : List (Cell K)) r s R Rc, stabilityContext P Q r s R Rc →
    ∀ (V : Finset (Cell K)) (B B' : Finset (Cell K)), B ⊆ V → B' ⊆ V →
    ∀ x, x ∈ explored B P → x ∈ V → x ∈ near 1 (outputCells (s B')) →
      x ∈ shared Rc V P Q

def ListReconstructionStatement : Prop :=
  ∀ K (P Q : List (Cell K)) r s R Rc, stabilityContext P Q r s R Rc →
    ∀ (V B₀ B₁ B₂ : Finset (Cell K)), B₀ ⊆ V → B₁ ⊆ V → B₂ ⊆ V →
    localChanges B₀ B₁ B₂ (r B₁) (s B₂) →
    r (synthetic Rc V B₀ (B₁ ∩ shared Rc V P Q) P Q) = r B₁ ∧
    s (synthetic Rc V B₀ (B₂ ∩ shared Rc V P Q) P Q) = s B₂

def RouteListCardStatement : Prop :=
  ∀ K Rc (V B₀ : Finset (Cell K)) P Q r,
    (routeList Rc V B₀ P Q r).card ≤ 2 ^ overlap Rc V P Q

theorem routeListCard : RouteListCardStatement := by
  intro K Rc V B₀ P Q r
  exact (Finset.card_image_le).trans_eq (Finset.card_powerset _)

def FeasibleListMembershipStatement : Prop :=
  ∀ K (P Q : List (Cell K)) r s R Rc, stabilityContext P Q r s R Rc →
    ∀ (V B₀ : Finset (Cell K)), B₀ ⊆ V →
    feasiblePairs V B₀ r s ⊆
      routeList Rc V B₀ P Q r ×ˢ routeList Rc V B₀ P Q s

def FeasiblePairCountStatement : Prop :=
  ∀ K (P Q : List (Cell K)) r s R Rc, stabilityContext P Q r s R Rc →
    ∀ (V B₀ : Finset (Cell K)), B₀ ⊆ V →
    (feasiblePairs V B₀ r s).card ≤ 4 ^ overlap Rc V P Q

theorem feasiblePairCount (hm : FeasibleListMembershipStatement) : FeasiblePairCountStatement := by
  intro K P Q r s R Rc h V B₀ hB
  calc
    _ ≤ (routeList Rc V B₀ P Q r ×ˢ routeList Rc V B₀ P Q s).card :=
      Finset.card_le_card (hm K P Q r s R Rc h V B₀ hB)
    _ = (routeList Rc V B₀ P Q r).card * (routeList Rc V B₀ P Q s).card := Finset.card_product _ _
    _ ≤ (2 ^ overlap Rc V P Q) * (2 ^ overlap Rc V P Q) :=
      Nat.mul_le_mul (routeListCard K Rc V B₀ P Q r) (routeListCard K Rc V B₀ P Q s)
    _ = 4 ^ overlap Rc V P Q := by rw [← mul_pow]; norm_num

def ZeroOverlapForwardStatement : Prop :=
  ∀ K (P Q : List (Cell K)) r s R Rc, stabilityContext P Q r s R Rc →
    ∀ (V B₀ B₁ B₂ : Finset (Cell K)) γ γ',
    B₀ ⊆ V → B₁ ⊆ V → B₂ ⊆ V → overlap Rc V P Q = 0 →
    localChanges B₀ B₁ B₂ γ γ' →
    r B₁ = γ ∧ s B₂ = γ' → r B₀ = γ ∧ s B₀ = γ'

def ZeroOverlapReverseStatement : Prop :=
  ∀ K (P Q : List (Cell K)) r s R Rc, stabilityContext P Q r s R Rc →
    ∀ (V B₀ B₁ B₂ : Finset (Cell K)) γ γ',
    B₀ ⊆ V → B₁ ⊆ V → B₂ ⊆ V → overlap Rc V P Q = 0 →
    localChanges B₀ B₁ B₂ γ γ' →
    r B₀ = γ ∧ s B₀ = γ' → r B₁ = γ ∧ s B₂ = γ'

def ZeroOverlapIdentityStatement : Prop :=
  ∀ K (P Q : List (Cell K)) r s R Rc, stabilityContext P Q r s R Rc →
    ∀ (V B₀ B₁ B₂ : Finset (Cell K)) γ γ',
    B₀ ⊆ V → B₁ ⊆ V → B₂ ⊆ V → overlap Rc V P Q = 0 →
    localChanges B₀ B₁ B₂ γ γ' →
    (r B₁ = γ ∧ s B₂ = γ' ↔ r B₀ = γ ∧ s B₀ = γ')

theorem zeroOverlapIdentity (hf : ZeroOverlapForwardStatement) (hr : ZeroOverlapReverseStatement) :
    ZeroOverlapIdentityStatement := by
  intro K P Q r s R Rc h V B₀ B₁ B₂ γ γ' h0 h1 h2 hA hch
  exact ⟨hf K P Q r s R Rc h V B₀ B₁ B₂ γ γ' h0 h1 h2 hA hch,
    hr K P Q r s R Rc h V B₀ B₁ B₂ γ γ' h0 h1 h2 hA hch⟩

def NominalPairInjectionStatement : Prop :=
  ∀ K R (P Q γ γ' : List (Cell K)), γ.Nodup → γ'.Nodup →
    let pairs := ((γ.toFinset ∩ P.toFinset) ×ˢ (γ'.toFinset ∩ Q.toFinset)).filter
      (fun e => dist e.1 e.2 ≤ R)
    pairs.card ≤ encounter R P Q

def NewCellLocalizationStatement : Prop :=
  ∀ K (P Q : List (Cell K)) r s R Rc, stabilityContext P Q r s R Rc →
    ∀ (V B₁ B₂ : Finset (Cell K)), B₁ ⊆ V → B₂ ⊆ V →
    ∀ x ∈ outputCells (r B₁), ∀ y ∈ outputCells (s B₂), dist x y ≤ R →
    (x ∉ cells P → x ∈ near 1 (shared Rc V P Q : Set (Cell K))) ∧
    (y ∉ cells Q → y ∈ near 1 (shared Rc V P Q : Set (Cell K)))

def NeighborhoodChargeStatement : Prop :=
  ∀ K, validPeriod K → ∀ R (U : Finset (Cell K)) (γ γ' : List (Cell K)),
    γ.Nodup → γ'.Nodup →
    let pairs := (γ.toFinset ×ˢ γ'.toFinset).filter fun e =>
      dist e.1 e.2 ≤ R ∧ (e.1 ∈ near 1 (U : Set (Cell K)) ∨ e.2 ∈ near 1 (U : Set (Cell K)))
    pairs.card ≤ 54*(2*R+1)^3*U.card

def AllFieldChargeStatement : Prop :=
  ∀ K (P Q : List (Cell K)) r s R Rc, stabilityContext P Q r s R Rc →
    ∀ (V B₁ B₂ : Finset (Cell K)), B₁ ⊆ V → B₂ ⊆ V →
    encounter R (r B₁).toList.flatten (s B₂).toList.flatten ≤
      encounter R P Q + 54*(2*R+1)^3 * overlap Rc V P Q

def StabilityStatement : Prop :=
  ListReconstructionStatement ∧ FeasiblePairCountStatement ∧
    ZeroOverlapIdentityStatement ∧ AllFieldChargeStatement

theorem stabilityAssembly (hl : ListReconstructionStatement) (hm : FeasibleListMembershipStatement)
    (hf : ZeroOverlapForwardStatement) (hr : ZeroOverlapReverseStatement)
    (hc : AllFieldChargeStatement) : StabilityStatement :=
  ⟨hl,feasiblePairCount hm,zeroOverlapIdentity hf hr,hc⟩

end SFLean.Full.Routes
