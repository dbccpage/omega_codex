import Gln.GaussianModel.LanglandsGroup.Lattice.Defs
import Gln.GaussianModel.LanglandsGroup.Profiles.Defs

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Integers

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow}

structure Low.Frame (M : Cover Θ Z) (𝓔 : Zeros.Energy Z) (J : (Z → ℝ) → L.Div) (k : ℕ) where
  sites : Set Site
  countable : sites.Countable
  T : ℝ → L.Sub Unit
  K : (Z → ℝ) → L.Sub Unit
  N : (Z → ℝ) → L.Sub Unit
  neutral_T (w) : Neutral (T w)
  neutral_N (ψ) : Neutral (N ψ)
  mem_K (ψ) : M.field (K ψ)
  act_K {ψ} : IsProfile ψ → ∀ u, M.act u (K ψ) = K (Z.shift u ψ)
  on_T (w) : On sites (T w)
  on_K (ψ) : On sites (K ψ)
  on_N (ψ) : On sites (N ψ)
  T_mono : Monotone T
  T_width : T k = ⊤
  rk_T {w : ℝ} : 0 ≤ w → w ≤ k → k * rk (T w) = w
  rk_K {ψ} {w : ℝ} : IsProfile ψ → mass ψ ≤ w → w ≤ k → k * rk (K ψ ⊓ T w) = w - mass ψ
  rk_N {ψ} {w : ℝ} : IsProfile ψ → mass ψ ≤ w → w ≤ k → k * rk (N ψ ⊓ T w) = w - mass ψ
  N_sup {φ ψ} : IsProfile φ → IsProfile ψ → N (φ ⊔ ψ) = N φ ⊓ N ψ
  ht_K {β} {w : ℝ} : 𝓔.Fin β → mass β < w → w ≤ k → Bdl (K β ⊓ T w) ∧ k * ht (K β ⊓ T w) = (w - mass β) * comass β + 𝓔.E β
  inf_eq {Ψ β} {w : ℝ} : IsProfile Ψ → IsProfile β → w ≤ mass Ψ + mass β → w ≤ k → N Ψ ⊓ K β ⊓ T w = ⊥
  vanishes {β χ Ψ} : IsBump β → IsBump χ → IsBump Ψ → Composes β χ Ψ → mass Ψ < k → ∀ w, excessLength (J χ) (N Ψ ⊓ T w) (K β ⊓ T w) = 0
  excessLength_T {χ} : IsBump χ → ∀ b β w, excessLength (J χ) (T b) (K β ⊓ T w) = mass χ * exc (T b) (K β ⊓ T w)

structure Low (M : Cover Θ Z) where
  𝓔 : Zeros.Energy Z
  moderate : Moderate 𝓔
  J : (Z → ℝ) → L.Div
  J_add {φ ψ} : IsBump φ → IsBump ψ → J (φ + ψ) = J φ + J ψ
  J_smul {ψ} {c : ℝ} : IsBump ψ → 0 ≤ c → J (c • ψ) = c • J ψ
  J_sup {φ ψ} : IsBump φ → IsBump ψ → J (φ ⊔ ψ) = J φ ⊔ J ψ
  degree_eq_mass {ψ} : IsBump ψ → ddeg (J ψ) = mass ψ
  frames {k k' : ℕ} : 0 < k → 0 < k' → ∃ (F : Low.Frame M 𝓔 J k) (G : Low.Frame M 𝓔 J k'), Disjoint F.sites G.sites ∧
    ∀ {Ψ} {w : ℝ}, 𝓔.Fin Ψ → mass Ψ < w → w ≤ k → ∃ Γ, Neutral Γ ∧ rk (F.K Ψ ⊓ F.T w) - ht (F.K Ψ ⊓ F.T w) / k' ≤ rk Γ ∧
      ∀ {φ α}, IsProfile φ → IsProfile α → Composes φ (Z.adj α) Ψ → ∀ u, Γ ≤ G.N (Z.shift u α) ⊔ F.N (Z.shift u φ) ⊓ F.T w

end LanglandsGroupTheory
