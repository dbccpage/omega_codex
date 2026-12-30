import Gln.GaussianModel.RankTwo.Leaf.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Tiles

noncomputable section
namespace RankTwoForms.Integers.Orbits
open GaussianFoundations GaussianFoundations.Galois Maass Planes Leaf Lin.Sub Filter Topology Finset
open GaussianFoundations.Motives (Qbar)
open Angle (node tile)

variable {τ : Scale} {F : Lin} [Tensor F] (𝒜 : Polys τ F) (𝔸 : Type) [Zero 𝔸] {ι κ : Type} [Finite ι] [Finite κ]

def Pure (R : Set (F.Map κ κ)) (X : F.Sub (κ × ι)) : Prop := ∀ T ∈ R, ∀ x ∈ X, T.left ι x ∈ X

structure Cover where
  arc (v : ℕ) (a : 𝔸) (d r : ℕ) (m : ℝ) : F.Sub (Fin v)
  on_arc (v a d r m) : On 𝒜.sites (arc v a d r m)
  arc_le {v d r : ℕ} {m : ℝ} : r < d → 0 ≤ m → m ≤ v → arc v 0 d r v ≤ arc v 0 d r m
  excessInfHermite {v d : ℕ} (s : Finset (𝔸 × ℕ)) (m : 𝔸 → ℝ) : (∀ x ∈ s, x.2 < d) → 0 ≤ m → ∑ x ∈ s, m x.1 / d ≤ v →
    exc ⊤ (s.inf fun x => arc v x.1 d x.2 (m x.1)) = ∑ x ∈ s, m x.1 / d
  ring (v : ℕ) : Set (F.Map (Fin v) (Fin v))
  on_ring {v T} : T ∈ ring v → On 𝒜.sites T.graph
  split {ι : Type} [Finite ι] {v d r : ℕ} {m : ℝ} {X : F.Sub (Fin v × ι)} : Pure (ring v) X → r < d → 0 ≤ m → m ≤ v →
    exc ⊤ ((arc v 0 d r m).left ι ⊔ X) = exc ⊤ (X ⊔ (𝒜.kernel (Fin v) v 0 m).left ι) / d

variable {𝒜 𝔸}

namespace Cover

structure Standard (Z : Cover 𝒜 Qbar) : Prop where
  zeros_le {v d r : ℕ} {m : ℝ} (α) : r < d → 0 ≤ m → m ≤ v → 𝒜.kernel (Fin v) v α m ≤ Z.arc v α d r m
  affine (v : ℕ) {k : FldInt} (φ : Angle) (β : Qbar) : k ≠ 0 → ∃ T : F.Map (Fin v) (Fin v), On 𝒜.sites T.graph ∧ Function.Injective T ∧
    ∀ (α : Qbar) {d r e n : ℕ} {m : ℝ}, r < d → n < e → 0 ≤ m → m ≤ v → Set.MapsTo (k • · + φ) (tile d r) (tile e n) →
      T.image (Z.arc v (intEmb k * α + β) e n m) ≤ Z.arc v α d r m

variable (Z : Cover 𝒜 𝔸)

def Bezout (A : Adele → 𝔸 → F.Sub Unit) {v : ℕ} (J : Adele → F.Sub (Fin v)) (M c : ℝ) : Prop :=
  ∀ k : FldInt, ∀ η > 0, ∀ᶠ d : ℕ in atTop, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s : Finset 𝔸, 0 ∉ s → #s * ε ≤ M → exc ⊤ ((range d).inf fun r =>
    (Z.arc v 0 d r v ⊔ J (node d r)) ⊓ s.inf fun a => Z.arc v a d r ε ⊔ (A (node d r) a ⊓ A (node d r + k) a).pow (Fin v)) ≤ c + η

structure IsSystem (A : Adele → 𝔸 → F.Sub Unit) (J : ∀ m : ℕ, Adele → F.Sub (Fin m)) (σ b : ℝ) : Prop where
  nonneg : 0 ≤ b
  sites : ∃ S : Set Site, S.Countable ∧ Disjoint 𝒜.sites S ∧ ∀ θ a, On S (A θ a)
  tendsto_rk (θ) : Tendsto (fun a => rk (A θ a)) cofinite (𝓝 (1 - σ))
  near : ∀ η > 0, ∃ δ > 0, ∀ θ θ', ‖θ - θ'‖ ≤ δ → ∀ a, dist (A θ a) (A θ' a) ≤ η
  bezout (v : ℕ) (M φ) : Z.Bezout (fun θ => A (θ + φ)) (fun θ => J v (θ + φ)) M (σ * v + b)
  pure (m θ) : ∀ T ∈ Z.ring m, ∀ x ∈ J m θ, T x ∈ J m θ
  ideal {f} : IsPoly Adm f → ∀ m θ, ∀ x ∈ J m θ, 𝒜.mul (Fin m) f x ∈ J m θ
  continuous (m) : Continuous (J m)
  periodic (m) (k : FldInt) : (J m).Periodic k
  free (m : ℕ) (θ) : ∀ a ∈ Set.Icc (0 : ℝ) m, exc ⊤ (J m θ ⊔ 𝒜.kernel (Fin m) m 0 a) = a * σ
  cut {m m' : ℕ} (θ) : m ≤ m' → (𝒜.oper (Fin m') (Fin m) fun _ p => p).image (J m' θ) ≤ J m θ

end Cover
end RankTwoForms.Integers.Orbits
