import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.IteratedExchange

noncomputable section

namespace FormsAsCovers.Blur.Dense
open GaussianFoundations.Laurent QuaternionForms Filter Topology Grand.Variety
open Set hiding mul_union
open Submodule (span)
open scoped Pointwise

variable {K K' F Φ I : Type} [OpField K] [OpField K'] [OpField F] [OpField Φ] [Consts K F] [Consts K' Φ] [Countable I]

variable (F) in
abbrev Contacts : Type 1 := ∀ (E : Type) [VField E], (F →ₒ E) → (F →ₒ E) → Prop

variable (K F) in
structure Equation where
  (ι J H : Type)
  [finι : Fintype ι]
  [finJ : Fintype J]
  [finH : Fintype H]
  a : ι → F
  a' : J → F
  b : H → F
  c : ι → J → H → K
  apart : a' ⫫ b

attribute [instance] Equation.finι Equation.finJ Equation.finH

def Equation.row {E : Type} [Ring E] (e : Equation K F) (y x : F → E) (i : e.ι) : E := y (e.a i) - ∑ j, ∑ h, y (e.a' j) * x (e.b h) * y (emb K F (e.c i j h))

def Equation.Holds (e : Equation K F) (𝒞 : Contacts F) (ε : ℝ) : Prop := ∀ E [VField E] y x, 𝒞 E y x → Thin (3 / 4) ε (range (e.row y x))

theorem Inside.map {l : Filter I} {κ} {A B : I → Set F} (h : Inside K l κ A B) (φ : F →ₒ Φ) {ψ : K →ₒ K'} (e : ∀ a, φ (emb K F a) = emb K' Φ (ψ a)) :
    Inside K' l κ (φ '' A ·) (φ '' B ·) := fun Λ z ε p => (h Λ z ε p).mono fun _ => (excess_image_le ψ.toRingHom φ.toRingHom e _ _).trans

namespace Graded
variable (X : Graded K F I)

def map (φ : F →ₒ Φ) {ψ : K →ₒ K'} (e : ∀ a, φ (emb K F a) = emb K' Φ (ψ a)) : Graded K' Φ I where
  l := X.l
  κ := X.κ
  Γ t q := φ '' X.Γ t q
  finite _ _ := (X.finite ..).image _
  sites := X.sites
  countable := X.countable
  stays t q := forall_mem_image.2 fun a m => by simpa using X.stays t q a m
  sec a := (fun s q => φ (s q)) '' X.sec a
  mono _ _ l := image_mono (X.mono l)
  one_mem := ⟨1, X.one_mem, funext fun _ => map_one φ⟩
  mul_mem := by rintro a b _ _ ⟨s, m, rfl⟩ ⟨t, n, rfl⟩; exact ⟨_, X.mul_mem m n, funext fun _ => map_mul φ ..⟩
  copy_mem := by rintro g a _ ⟨s, m, rfl⟩; exact ⟨_, X.copy_mem g m, funext fun _ => map_smul φ ..⟩
  smul := by
    rintro a t _ p ⟨s, m, rfl⟩ o
    have := (X.smul p m (lies_pi.2 fun q => by simpa using o.apply q)).map φ e
    simp only [Pi.mul_apply, image_mul, only, image_singleton] at this; exact this
  ι := X.ι
  u j q := φ (X.u j q)
  u_mem j := ⟨_, X.u_mem j, rfl⟩
  fixed j g := funext fun q => (map_smul φ g _).symm.trans (congrArg φ (congrFun (X.fixed j g) q))
  generate p := by simpa only [Pi.mul_apply, image_mul, only, image_singleton, image_iUnion, Pi.pow_apply, map_pow] using (X.generate p).map φ e

structure Tame (𝒞 : Contacts F) where
  τ : I → F
  σ : X.ι → I → F
  a : X.ι → F
  unit : IsUnit τ
  τ_mem : τ ∈ X.sec (1 / 8)
  σ_mem (j) : σ j ∈ X.sec (1 / 8)
  near (j) : ∀ᶠ q in X.l, ‖X.u j q * τ q - a j * σ j q‖ ≤ tolerance / 3
  θ : ℝ
  pos : 0 < θ
  congruent (E) [VField E] (y x) : 𝒞 E y x → ∀ j, rks θ (y (a j) - x (a j)) ≤ tolerance / 3

end Graded

structure Pairs.IsCell {X : Graded K F I} (𝓩 : Pairs X) (A : Set F) (m : ℕ) (c γ D : ℝ) (W : Set F) (M : ℝ) : Prop where
  finite : W.Finite
  integral : 𝓩.Faint 0 0 fun _ => W
  pos : 0 < M
  growth {B} : 𝓩.Size (m + 8 * m) B → excess K (D * M) (tens W B) ∅ ≤ γ
  estimate {T σ : I → F} {Z} : T ∈ X.sec m → IsUnit T → Lies X.sitesᶜ T → (∀ w ∈ W, T ⫫ w) → (∀ q, σ q ∈ span Kᵐᵒᵖ A) → (∀ᶠ q in X.l, 1 - c ≤ ‖σ q‖) → 𝓩.Faint (1 / 4) c Z →
    ∃ᶠ q in X.l, c < excess K (X.κ q * M) ({σ q} * W * ({T q} * X.Γ (4 * m) q)) (Z q)

structure Stage (X : Graded K F I) {ι : Type} (a : ι → F) (θ ε : ℝ) (e : Equation K F) (m : ℕ) (c γ D : ℝ) where
  K' : Type
  [ground : OpField K']
  ψ : K →ₒ K'
  Φ : Type
  [field : OpField Φ]
  [consts : Consts K' Φ]
  [serves : Serves K' Φ]
  y : F →ₒ Φ
  const (k) : y (emb K F k) = emb K' Φ (ψ k)
  dense {Λ : ℝ} : 0 < Λ → 1 - γ / 2 ≤ excess K Λ (range e.a) ∅ → 1 - γ ≤ excess K' (Λ / D) (range fun i => y (e.a i)) ∅
  x : F → Φ
  lies : Lies X.sitesᶜ e.b → Lies X.sitesᶜ fun h => x (e.b h)
  apart : e.a' ⫫ fun h => x (e.b h)
  x' : ι → Φ
  pairs : Pairs (X.map y const)
  late : Tendsto pairs.term pairs.likely X.l
  poles : pairs.h * m ≤ 1 / 32
  generic : pairs.Faint (-1 / 8) γ fun _ => span K'ᵐᵒᵖ (range fun i => y (e.a i))
  size_a : pairs.Size 1 (insert 1 (range x'))
  size_b : pairs.Size m (range fun h => x (e.b h))
  low (j) : pairs.Low (θ / 2) (2 * ε) fun _ => y (a j) - x' j
  faint : pairs.Faint (1 / 2) (2 * γ) fun _ => range (e.row y x)
  cell {S : Set Site} : S.Countable → ∃ W M, (∀ w ∈ W, Lies Sᶜ w) ∧ pairs.IsCell (range fun i => y (e.a i)) m c γ D W M

attribute [instance] Stage.ground Stage.field Stage.consts Stage.serves

def HasPairs (X : Graded K F I) (𝒞 : Contacts F) : Prop := ∃ c > 0, ∀ (a : X.ι → F), ∀ θ > 0, ∀ ε > 0,
  (∀ E [VField E] y x, 𝒞 E y x → ∀ j, rks θ (y (a j) - x (a j)) ≤ ε) → ∀ γ > 0, ∃ D > 0, ∀ e : Equation K F, e.Holds 𝒞 γ → ∀ᶠ m in atTop, Nonempty (Stage X a θ ε e m c γ D)

end FormsAsCovers.Blur.Dense
