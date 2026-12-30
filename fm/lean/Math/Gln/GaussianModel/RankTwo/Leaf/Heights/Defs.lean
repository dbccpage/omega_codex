import Gln.GaussianModel.RankTwo.Leaf.Heights.Basic
import Gln.GaussianModel.RankTwo.Leaf.Statements

noncomputable section
namespace RankTwoForms.Leaf
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F : Lin} [Tensor F] {ι : Type} [Finite ι] {𝒜 : Line τ F} {𝓕 : Functions 𝒜}

def arc (d : ℕ) (s : ℝ) : Pt := (Angle.spot d s, 0)

def around (d : ℕ) (θ : Angle) : Finset ℕ := {i ∈ range d | ‖θ - Angle.spot d (i : ℕ)‖ ≤ 3 * Angle.mesh d}

irreducible_def overlap : ℕ := (Angle.card_near 3).choose + 2

theorem two_le_overlap : 2 ≤ overlap := by simp [overlap_def]
theorem card_around (d θ) : #(around d θ) ≤ overlap := overlap_def ▸ le_add_right ((Angle.card_near 3).choose_spec d θ)

variable (𝓕) in
structure IsLabel (d : ℕ) (δ : ℝ) (T : Pt → F.Sub Unit) : Prop where
  pos : 0 < d
  size : 𝓕.Size δ T
  rk_near : ∀ᶠ z in generic, |1 - rk (T z) - 1 / d| ≤ δ
  exhausts : ∀ᶠ z in generic, rk ((range d).inf fun i => T (z + arc d i)) ≤ δ
  covers : ∀ᶠ z in generic, ∀ I ⊆ range d, ∀ θ, exc (I.inf fun i => T (z + arc d i)) (T (z + (θ, 0))) ≤
    MeasureTheory.volume.real {φ | Angle.index d (φ - θ) = 0 ∧ Angle.index d φ ∉ I} + δ

def direct (d : ℕ) (T : Pt → F.Sub Unit) (A : Pt → F.Sub ι) (z : Pt) : F.Sub ι := (range d).inf fun i => A (z + arc d i) ⊔ (T (z + arc d i)).pow ι

def Line.relations (𝒜 : Line τ F) (v : ℕ) (ε : ℝ) (s : Finset Qbar) (X : Qbar → F.Sub Unit) : F.Sub (Fin v) := s.inf fun x => 𝒜.zeros v x ε ⊔ (X x).pow _

def Heights.Counts (H : Heights 𝓕) : Prop := ∀ ⦃A : Pt → F.Sub Unit⦄, 𝓕.Fn A → ∀ (v : ℕ) (M : ℝ), ∀ η > 0, ∀ᶠ d in atTop, ∃ δ > 0,
  ∀ T, IsLabel 𝓕 d δ T → 𝒜.Factors A T → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Z : Finset Qbar, ∀ s, Disjoint Z s → #s * ε ≤ M →
    exc ⊤ (𝒜.relations v ε s fun x => direct d T A (0, x)) ≤ v * corank A + H.ht A + η

variable (𝓕) in
structure Stock extends Graded F where
  size {ι : Type} [Finite ι] {b} {A : Pt → F.Sub ι} : Size b A → 𝓕.Size b A
  mono {ι : Type} [Finite ι] {b b'} {A : Pt → F.Sub ι} : Size b A → b ≤ b' → Size b' A
  perm {ι : Type} [Finite ι] {b} {A : Pt → F.Sub ι} (g) : Size b A → Size b fun z => GaussianFoundations.perm g (A z)
  rotate {ι : Type} [Finite ι] {b} {A : Pt → F.Sub ι} (φ) : Size b A → Size b fun z => A (z + (φ, 0))
  tiny {θ : Angle} : θ ≠ 0 → ∃ S : ℕ → Pt → F.Sub Unit, (∀ k : ℕ, Size (k + 1 : ℝ)⁻¹ (S k)) ∧
    (∀ η > 0, ∃ δ > 0, ∀ k, ∀ᶠ z in generic, ∀ θ, ‖θ‖ ≤ δ → dist (S k (z + (θ, 0))) (S k z) ≤ η) ∧
    ∃ δ > 0, ∀ k, ∀ᶠ z in generic, δ ≤ dist (S k (z + (θ, 0))) (S k z)

abbrev Functions.gradedSizeData (𝓕 : Functions 𝒜) : Stock 𝓕 := ⟨𝓕.graded, id, 𝓕.mono, 𝓕.perm, fun _ h => Size.add h _, 𝓕.tiny⟩

class LabelClaim : Prop where
  out {τ : Scale} {F : Lin} [Tensor F] [Complete F] [IsRich F] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} (G : Stock 𝓕) {d δ} : 0 < d → 0 < δ →
    ∃ T, G.Size δ T ∧ IsLabel 𝓕 d δ T

class BaseClaim : Prop extends LabelClaim where
  heights {τ : Scale} {F : Lin} [Tensor F] [Complete F] [IsRich F] {𝒜 : Line τ F} (𝓕 : Functions 𝒜) : ∃ H : Heights 𝓕, H.Counts

end RankTwoForms.Leaf
