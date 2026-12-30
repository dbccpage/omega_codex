import Gln.GaussianModel.TensorProducts.LocalCalculus.Rules

noncomputable section
namespace GaussianTensorProducts
open Grand.Limit Finset

section
variable {P : Type} [Divisors P]

def complexFunctionClass : (P → ℂ) →ₗ[ℂ] Cls P where
  toFun w := cl (fun p => (w p).re) + Complex.I • cl fun p => (w p).im
  map_add' _ _ := by simp only [Pi.add_apply, Complex.add_re, Complex.add_im, cl_add]; module
  map_smul' c w := by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, cl_add, cl_sub, cl_mul, RingHom.id_apply]
    match_scalars <;> simp [Complex.ext_iff]

theorem complexClass_apply (w : P → ℂ) : complexFunctionClass w = cl (fun p => (w p).re) + Complex.I • cl fun p => (w p).im := rfl
@[simp] theorem complexClass_ofReal (u : P → ℝ) : complexFunctionClass (fun p => (u p : ℂ)) = cl u := by simp [complexClass_apply]

def eval (W : P → ℝ) : Loc P →ₗ[ℂ] Cls P := (Poly.lift complexFunctionClass).toLinearMap ∘ₗ Loc.total ∘ₗ LinearMap.mulLeft ℂ (cut W)

end

namespace Theory
variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P]

inductive Solid : ∀ {ι : Type} {R : ι → ℝ}, Theory R P → (ι → Loc P) → Prop
  | const {ι} {R : ι → ℝ} {𝒯 : Theory R P} {c : ι → ℂ} : Bounded R c → Solid 𝒯 fun i => algebraMap ℂ _ (c i)
  | dv {ι} {R : ι → ℝ} {𝒯 : Theory R P} {u} : 𝒯.Actual u → Solid 𝒯 fun i => dv (u i)
  | cut {ι} {R : ι → ℝ} {𝒯 : Theory R P} {U} : 𝒯.Actual U → 𝒯.Vertical U → (∀ i p, 0 ≤ U i p) → Solid 𝒯 fun i => cut (U i)
  | add {ι} {R : ι → ℝ} {𝒯 : Theory R P} {X Y} : Solid 𝒯 X → Solid 𝒯 Y → Solid 𝒯 fun i => X i + Y i
  | mul {ι} {R : ι → ℝ} {𝒯 : Theory R P} {X Y} : Solid 𝒯 X → Solid 𝒯 Y → Solid 𝒯 fun i => X i * Y i
  | sum_finset {ι} {R : ι → ℝ} {𝒯 : Theory R P} {A : ι → Type} {s : ∀ i, Finset (A i)} {X : ∀ i, A i → Loc P} :
    Bounded R (fun i => (#(s i) : ℝ)) → Solid (𝒯.terms s) (fun x => X x.1 x.2) → Solid 𝒯 fun i => ∑ a ∈ s i, X i a

inductive Formula : ∀ {ι : Type} {R : ι → ℝ}, Theory R P → (ι → P → ℝ → ℝ → ℝ) → Prop
  | left {ι} {R : ι → ℝ} {𝒯 : Theory R P} : Formula 𝒯 fun _ _ s _ => s
  | right {ι} {R : ι → ℝ} {𝒯 : Theory R P} : Formula 𝒯 fun _ _ _ s => s
  | min_left {ι} {R : ι → ℝ} {𝒯 : Theory R P} {U} : 𝒯.Actual U → 𝒯.Vertical U → (∀ i p, 0 ≤ U i p) → Formula 𝒯 fun i p s _ => min s (U i p)
  | min_right {ι} {R : ι → ℝ} {𝒯 : Theory R P} {U} : 𝒯.Actual U → 𝒯.Vertical U → (∀ i p, 0 ≤ U i p) → Formula 𝒯 fun i p _ s => min s (U i p)
  | add {ι} {R : ι → ℝ} {𝒯 : Theory R P} {φ ψ} : Formula 𝒯 φ → Formula 𝒯 ψ → Formula 𝒯 fun i p s s' => φ i p s s' + ψ i p s s'
  | const_mul {ι} {R c : ι → ℝ} {𝒯 : Theory R P} {φ} : Formula 𝒯 φ → Bounded R c → Formula 𝒯 fun i p s s' => c i * φ i p s s'
  | sum_finset {ι} {R : ι → ℝ} {𝒯 : Theory R P} {A : ι → Type} {t : ∀ i, Finset (A i)} {φ : ∀ i, A i → P → ℝ → ℝ → ℝ} :
    Bounded R (fun i => (#(t i) : ℝ)) → Formula (𝒯.terms t) (fun x => φ x.1 x.2) → Formula 𝒯 fun i p s s' => ∑ a ∈ t i, φ i a p s s'

def Kills {ι : Type} {R : ι → ℝ} (𝒯 : Theory R P) (A : ι → P → ℝ) (e : ι → Cls P) : Prop :=
  A = 0 ∧ e = 1 ∨ ∃ Y, 𝒯.IsFlat A Y ∧ e = fun i => cl (Y i)

inductive Cert : ∀ {ι : Type} {R : ι → ℝ}, Theory R P → (ι → Set P) → (ι → P → ℝ) → (ι → (P → ℝ) → (P → ℝ) → Cls P) → Prop
  | term {ι} {R Q δ : ι → ℝ} {𝒯 : Theory R P} {S : ι → Set P} {ϑ A : ι → P → ℝ} {e} {k l : ℕ} {φ : Fin (k + 1) → ι → P → ℝ → ℝ → ℝ} {u : Fin l → ι → P → ℝ} :
    (∀ j, 𝒯.Formula (φ j)) → (∀ j, 𝒯.Actual (u j)) → (∀ j i p, 0 ≤ u j i p) → 𝒯.Kills A e → Bounded R Q → Negligible R δ →
    (∀ i, ∀ p ∈ 𝒯.good i, p ∉ S i → ∀ s ∈ Set.Icc 0 (ϑ i p), ∀ s' ∈ Set.Icc 0 (ϑ i p),
      (∃ j, |φ j i p s s'| ≤ Q i * |A i p| + δ i * majorant p) ∨ ∃ j, u j i p ≤ Q i * |A i p| + δ i * majorant p) →
    Cert 𝒯 S ϑ fun i W W' => (∏ j, cl fun p => φ j i p (W p) (W' p)) * (∏ j, cl (u j i)) * e i
  | smul {ι} {R : ι → ℝ} {𝒯 : Theory R P} {S ϑ F} {c : ι → ℂ} : Cert 𝒯 S ϑ F → Bounded R c → Cert 𝒯 S ϑ fun i W W' => c i • F i W W'
  | mul {ι} {R : ι → ℝ} {𝒯 : Theory R P} {S ϑ F u} : Cert 𝒯 S ϑ F → 𝒯.Actual u → Cert 𝒯 S ϑ fun i W W' => F i W W' * cl (u i)
  | add {ι} {R : ι → ℝ} {𝒯 : Theory R P} {S ϑ F F'} : Cert 𝒯 S ϑ F → Cert 𝒯 S ϑ F' → Cert 𝒯 S ϑ fun i W W' => F i W W' + F' i W W'
  | sum_finset {ι} {R : ι → ℝ} {𝒯 : Theory R P} {S : ι → Set P} {ϑ : ι → P → ℝ} {A : ι → Type} {s : ∀ i, Finset (A i)} {F : ∀ i, A i → (P → ℝ) → (P → ℝ) → Cls P} :
    Bounded R (fun i => (#(s i) : ℝ)) → Cert (𝒯.terms s) (fun x => S x.1) (fun x => ϑ x.1) (fun x => F x.1 x.2) → Cert 𝒯 S ϑ fun i W W' => ∑ a ∈ s i, F i a W W'
  | congr {ι} {R : ι → ℝ} {𝒯 : Theory R P} {S ϑ} {F F' : ι → (P → ℝ) → (P → ℝ) → Cls P} :
    Cert 𝒯 S ϑ F → (∀ i W W', 0 ≤ W → 0 ≤ W' → F i W W' = F' i W W') → Cert 𝒯 S ϑ F'

end Theory
end GaussianTensorProducts
