import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.Basic
import Gln.GaussianModel.SteinbergForms.ConstantLabels.Defs
import Gln.GaussianModel.SteinbergRankThree.Adic.OperatorCalculus

noncomputable section
namespace SteinbergForms.Leaf
open GaussianFoundations Maass RankTwoForms ValuedField Filter MeasureTheory
open SteinbergRankThree (Bop AdicField ordOp)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open scoped NNReal Pointwise MatrixGroups

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G]

variable (K n Γ G) in
structure Setting where
  [topGroup : IsTopologicalGroup G]
  [t2 : T2Space G]
  [locallyCompact : LocallyCompactSpace G]
  [second : SecondCountableTopology G]
  [borel : BorelSpace G]
  [haar : (volume : Measure G).IsHaarMeasure]
  [rightInvariant : (volume : Measure G).IsMulRightInvariant]
  [countableLattice : Countable Γ]
  toG : Γ →* G
  toSL : Γ →* SL(n, ℚ_[ℓ])
  injective : Function.Injective toG
  proper {C D} : IsCompact C → IsCompact D → (toG ⁻¹' C ∩ toSL ⁻¹' D).Finite
  cocompact {Z : Set G} : IsOpen Z → Z.Nonempty → ∃ C, IsCompact C ∧ ∀ g b, ∃ γ, toG γ * g ∈ Z ∧ toSL γ * b ∈ C
  window : Set G
  isOpen_window : IsOpen window
  nonempty_window : window.Nonempty
  isCompact_window : IsCompact (closure window)
  Idx : σ → Type
  [fintype : ∀ i, Fintype (Idx i)]
  [decEq : ∀ i, DecidableEq (Idx i)]
  card_idx (i : σ) : Fintype.card (Idx i) = σ.N i ^ (2 * n - 1)
  chart : Chart Idx
  chart_one : ordOp K chart (fun _ => 1) = 1
  level : ℕ
  Aff : Type
  [group : Group Aff]
  [countableAff : Countable Aff]
  proj : Aff →* Γ
  surjective : Function.Surjective proj
  expo : Aff → Matrix (Fin n) (Fin n) ℚ_[ℓ]
  exponentMatrixMul (a b) : expo (a * b) = expo a + expo b * (toSL (proj a)⁻¹).1
  dense : Dense (expo '' {a | proj a = 1})
  Space : Type
  [measure : MeasureSpace Space]
  [action : MulAction Aff Space]
  [measurable : MeasurableConstSMul Aff Space]
  [invariant : SMulInvariantMeasure Aff Space volume]
  leaf : Space → G
  measurable_leaf : Measurable leaf
  leaf_smul (a : Aff) (x) : leaf (a • x) = toG (proj a) * leaf x
  exists_domain (Λ : AddSubgroup (Matrix (Fin n) (Fin n) ℚ_[ℓ])) : IsCompact Λ.carrier → IsOpen Λ.carrier →
    ∃ F : Set Space, MeasurableSet F ∧ ∀ x, ∃! a, (proj a = 1 ∧ expo a ∈ Λ) ∧ a • x ∈ F
  base : AddSubgroup (Matrix (Fin n) (Fin n) ℚ_[ℓ])
  base_le : ∀ c ∈ base, ∀ i j, ‖c i j‖ ≤ ℓ ^ level
  isOpen_base : IsOpen (base : Set (Matrix (Fin n) (Fin n) ℚ_[ℓ]))
  domain : Set Space
  measurable_domain : MeasurableSet domain
  leaf_mem : ∀ x ∈ domain, leaf x ∈ window
  unique (x) : leaf x ∈ window → ∃! a, (proj a = 1 ∧ expo a ∈ base) ∧ a • x ∈ domain
  volume_leaf {Z} : MeasurableSet Z → ProbabilityTheory.cond volume domain (leaf ⁻¹' Z) = ProbabilityTheory.cond volume window Z
  finite (γ) {C} : IsCompact C → {a | proj a = γ ∧ expo a ∈ C ∧ ∃ x ∈ domain, a • x ∈ domain}.Finite
  label : ConstLabel K Aff domain
  disjoint : Disjoint label.sites chart.sites

attribute [instance] Setting.fintype Setting.decEq Setting.group Setting.countableAff Setting.measure Setting.action Setting.measurable Setting.invariant

namespace Setting
variable (L : Setting K n Γ G)

def sites : Set Site := L.label.sites ∪ L.chart.sites

theorem countable : L.sites.Countable := L.label.countable.union L.chart.sites.countable_toSet

theorem eventually_level : ∀ᶠ s : Stage in atTop, L.level ≤ s.2 := (eventually_ge_atTop ((⊥, L.level) : Stage)).mono fun _ h => h.2

theorem measurable_window : MeasurableSet L.window := have := L.borel; L.isOpen_window.measurableSet

include L in
theorem measurable_smul {Z : Set G} (m : MeasurableSet Z) (g : G) : MeasurableSet (g • Z) := have := L.borel; have := L.topGroup; m.const_smul g

end Setting

def below (𝕜 : Coef) (Y : Set (Pt n)) (ρ : Pt n → ℝ≥0) : Submodule 𝕜.int (Pt n → Cl) where
  carrier := {f | ∀ z ∈ Y, ‖f z‖₊ ≤ ρ z}
  zero_mem' := by simp
  add_mem' a b z m := (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (a z m) (b z m))
  smul_mem' c f h z m := (nnnorm_mul c.1 (f z)).trans_le ((mul_le_of_le_one_left zero_le c.2.2).trans (h z m))

@[simp] theorem mem_below {𝕜 : Coef} {Y ρ} {f : Pt n → Cl} : f ∈ below 𝕜 Y ρ ↔ ∀ z ∈ Y, ‖f z‖₊ ≤ ρ z := .rfl

variable (n) in
def Stage.bdd (s : Stage) : Subalgebra s.1.field (Pt n → Cl) where
  carrier := {f | f ∈ s.fns n ∧ ∃ C, ∀ z, ‖f z‖₊ ≤ C}
  mul_mem' := fun ⟨a, _, h⟩ ⟨b, _, k⟩ => ⟨mul_mem a b, _, fun z => (nnnorm_mul ..).trans_le (mul_le_mul' (h z) (k z))⟩
  add_mem' := fun ⟨a, _, h⟩ ⟨b, _, k⟩ => ⟨add_mem a b, _, fun z => (nnnorm_add_le ..).trans (add_le_add (h z) (k z))⟩
  algebraMap_mem' c := ⟨algebraMap_mem _ c, ‖c.1‖₊, fun _ => le_rfl⟩

structure IsRow (s : Stage) {ι : σ → Type} (f : ∀ i, ι i → Pt n → Cl) : Prop where
  mem : ∀ᶠ i in σ.𝒰, ∀ u, f i u ∈ s.fns n
  bdd : ∃ C : ℝ≥0, ∀ᶠ i in σ.𝒰, ∀ u z, ‖f i u z‖₊ ≤ C ^ σ.N i

structure IsTest (s : Stage) {ι : σ → Type} (q : ∀ i, (Pt n → Cl) → ι i → Cl) : Prop where
  add : ∀ᶠ i in σ.𝒰, ∀ f ∈ s.bdd n, ∀ g ∈ s.bdd n, q i (f + g) = q i f + q i g
  smul : ∀ᶠ i in σ.𝒰, ∀ c ∈ s.1, ∀ f ∈ s.bdd n, q i (c • f) = c • q i f
  mem : ∀ᶠ i in σ.𝒰, ∀ f ∈ s.bdd n, ∀ u, q i f u ∈ s.1
  bdd : ∃ C : ℝ≥0, ∀ᶠ i in σ.𝒰, ∀ f ∈ s.fns n, (∀ z, ‖f z‖₊ ≤ 1) → ∀ u, ‖q i f u‖₊ ≤ C ^ σ.N i

def Setting.IsWide (s : Stage) (Λ : σ → Set (Pt n → Cl)) : Prop := ∃ c > (0 : ℝ≥0), ∀ᶠ i in σ.𝒰, ∀ f ∈ s.fns n, (∀ z, ‖f z‖₊ ≤ c ^ σ.N i) → f ∈ Λ i

end SteinbergForms.Leaf
