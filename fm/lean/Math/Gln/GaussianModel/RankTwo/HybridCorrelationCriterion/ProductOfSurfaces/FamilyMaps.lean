import Gln.GaussianModel.MaassForms.Classes.Invariance.EffectiveClasses

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {ι ι' κ : Type} [Fintype ι] [Fintype ι'] (𝓕 : Varieties (fun _ : ℕ => Ω) ι) (𝓖 : Varieties (fun _ : ℕ => Ω') ι')

export Maass.Varieties (Num num num_surjective)

alias num_eq := num_eq_iff
alias inter_congr := inter_congr_num

open Classical in
def rest (l : κ → ι) : 𝓕.Chow := ∏ i with ∀ a, l a ≠ i, (𝓕.ruling i : 𝓕.Chow)

theorem rest_eq {l : κ → ι} (s : Finset ι) (h : ∀ i, i ∈ s ↔ ∀ a, l a ≠ i) : rest 𝓕 l = ∏ i ∈ s, (𝓕.ruling i : 𝓕.Chow) := Finset.prod_congr (by ext; simp [h]) fun _ _ => rfl

@[simp] theorem rest_id : rest 𝓕 id = 1 := rest_eq 𝓕 ∅ (by simp)

structure Arrow (φ : Sys Ω → Sys Ω') (l : κ → ι) (r : κ → ι') where
  chow : 𝓕.Chow →ₐ[ℝ] Num 𝓖
  left : l.Injective
  right : r.Injective
  rational {X : _} : 𝓕.Rational X → 𝓖.Rational fun n => φ (X n)
  deg {X : _} : 𝓕.Rational X → ∀ a, 𝓖.deg (fun n => φ (X n)) (r a) = 𝓕.deg X (l a)
  other {X : _} : 𝓕.Rational X → ∀ {i}, (∀ a, r a ≠ i) → 𝓖.deg (fun n => φ (X n)) i = 0
  chow_cls {X : _} : 𝓕.Rational X → chow (𝓕.cls X) = num 𝓖 (𝓖.cls fun n => φ (X n))
  chow_ruling (a) : chow (𝓕.ruling (l a)) = num 𝓖 (𝓖.ruling (r a))
  chow_other {i} : (∀ a, l a ≠ i) → chow (𝓕.ruling i) = 0
  precedes {X Y : _} : 𝓕.Precedes X Y → 𝓕.Rational X → 𝓕.Rational Y → 𝓖.Precedes (fun n => φ (X n)) fun n => φ (Y n)
  nonneg {ξ : 𝓕.Cl} {c m} : 0 ≤ ξ → chow ξ = num 𝓖 c → Moving m → 0 ≤ 𝓖.inter (c * m)
  inter {c c'} : chow c = num 𝓖 c' → 𝓖.inter (c' * rest 𝓖 r) = 𝓕.inter (c * rest 𝓕 l)

attribute [simp] Arrow.chow_cls

variable {𝓕 𝓖} in
theorem Arrow.mono {φ} {l : κ → ι} {r} {ξ η : 𝓕.Cl} (h : Arrow 𝓕 𝓖 φ l r) (le : ξ ≤ η) : h.chow ξ ≤ h.chow η := by
  obtain ⟨c, e⟩ := num_surjective 𝓖 (h.chow ↑(η - ξ))
  simpa [e] using num_nonneg_iff.2 fun _ => h.nonneg (sub_nonneg.2 le) e.symm

end RankTwoForms.Hybrid
