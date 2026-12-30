import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.Koszul
import Gln.GaussianModel.AllRanks.LefschetzLift.ThickAmbientSpaces
import Gln.GaussianModel.AllRanks.Complexes.NullityRules
import Gln.GaussianModel.AllRanks.Variety.Defs

noncomputable section
namespace FormsAsCovers.Near.Lift
open RamanujanBound RamanujanBound.Axes Grand Grand.Variety GaussianFoundations.Laurent QuaternionForms Set Function
open Grand.Lift (Across Seen)
open GaussianFoundations.TestsBoundedBy (even odd)
variable {G B 𝕊 A : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝕊 B] [AddSubgroupClass 𝕊 B] {𝒜 : G → 𝕊} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring A] {K : Type} [OpField K]

variable (𝔸 A) in
structure Frame where
  val : B →+* A
  nef : AddSubmonoid G
  mem : 𝔸.h ∈ nef
  absorbs (g : G) : ∃ n : ℕ, g + n • 𝔸.h ∈ nef
  central (i b) : Commute (val (𝔸.x i)) b
  span : ∃ b : _ → A, ∑ i, b i * val (𝔸.x i) = 1

abbrev Frame.h (𝔽 : Frame A 𝔸) : 𝔽.nef := ⟨𝔸.h, 𝔽.mem⟩

variable (𝔽 : Frame A 𝔸)

structure Ambient (K : Type) [OpField K] where
  σ : A →+* K
  S : Set Site
  countable : S.Countable
  subset : S ⊆ range odd
  lies (a) : Lies (S ∪ (range odd)ᶜ) (σ a)
  across (a b) : Across (range odd) (σ a) (σ b)
  scalar (i) : Lies S (σ (𝔽.val (𝔸.x i)))

structure Source (σ : A →+* K) (S : Set Site) where
  sec : 𝔽.nef → Submodule Kᵐᵒᵖ (ℕ → K)
  act_mem {g g' : 𝔽.nef} {a ξ} : a ∈ 𝒜 (g' - g) → ξ ∈ sec g → σ (𝔽.val a) • ξ ∈ sec g'
  exact (g) : Acyclic 𝔸 (σ.comp 𝔽.val) fun k => (sec (g + k • 𝔽.h) : Set (ℕ → K))
  chi : PolyFun G
  generators (g) : ∃ s : Finset (ℕ → K), .span Kᵐᵒᵖ s = sec g ∧ ∀ ξ ∈ s, ∀ i, Lies S (ξ i)
  rank (g) : (Rk (sec g) ⊥).toReal = chi g
  seen (g) : ∃ F, Seen (sec g) F

def point : PolyFun G := .mk 1 fun _ => ⟨1, by ext; simp [fwdDiff]⟩

@[simp] theorem point_apply (g : G) : point g = 1 := rfl

def Interpolates (K : Type) {F K' : Type} [OpField K] [OpField F] [OpField K'] [Consts K F] (ρ : F →+* K') (S : Set Site) : Prop :=
  ∀ {κ : Type} [Fintype κ] (V : κ → F) {n : ℕ}, 0 < n → ∃ q : κ → K, (∀ Λ > 0, excess K Λ (range V) ∅ ≤ ((n : ℝ)⁻¹ + Λ⁻¹) * ∑ a, ‖q a‖) ∧
    ∀ g : Fin n → 𝔖, (∀ k t, g k (even t) = even t) → Pairwise (Disjoint on fun k => g k '' S) → ∀ x : κ → K',
      (∀ k, ∑ a, g k • ρ (V a * emb K F (q a)) * x a = 0) → ∀ a, ρ (emb K F (q a)) * x a = 0

end FormsAsCovers.Near.Lift
