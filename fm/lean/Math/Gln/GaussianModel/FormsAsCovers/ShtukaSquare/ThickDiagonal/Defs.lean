import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Contact.Operators
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Ultrapower.DiagonalLimits

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology 𝔸
open QuaternionForms hiding red ulim
open Grand.Variety (late ev od)
open scoped ENNReal

variable (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [NeZero n]

def Label : Subgroup (GL (Fin n) 𝔸) where
  carrier := {g | g ∈ linearGL n ∧ absDet g = 1}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, by simp [a.2, b.2]⟩
  inv_mem' a := ⟨inv_mem a.1, by simp [a.2]⟩

structure Pair where
  F₁ : Type
  [field₁ : OpField F₁]
  emb : SitedFieldEmbedding (Sht (matrices L) n) (lin F₁)
  F : Type
  [field : OpField F]
  y : F₁ →ₒ F
  x : F₁ →ₒ F

attribute [instance] Pair.field₁ Pair.field

variable {L n}

namespace Pair
variable (P : Pair L n)

abbrev R₁ : Type := UltraPower P.F₁ late

abbrev R : Type := UltraPower P.F late

abbrev fst : P.R₁ →ₒ P.R := UltraPower.map late P.y

abbrev snd : P.R₁ →ₒ P.R := UltraPower.map late P.x

def fixed : Op (Sht (matrices L) n) →+* P.F₁ := (ofOp P.F₁).toRingHom.comp (Op.mapHom P.emb.toHom)

def poly : Subring P.R :=
  (⨅ i : ℕ, (Subring.closure (.range P.y ∪ .range P.x)).comap (Pi.evalRingHom _ i)).map (UltraPower.mk late)

structure IsContact {E : Type} [VField E] (z : P.F →ₒ E) (h : Label n) : Prop where
  left (a : P.F₁) : 0 ≤ v (z (P.y a))
  right (a : P.F₁) : 0 ≤ v (z (P.x a))
  near : Contact.IsContact ((linEmb (z.comp P.y)).comp (P.emb.comp (Sht.act _ h.1))) ((linEmb (z.comp P.x)).comp P.emb)

def Vanishes (A : Set (Label n)) (θ ε : ℝ) (a : P.F) : Prop := ∀ ⦃E : Type⦄ [VField E] ⦃z : P.F →ₒ E⦄, ∀ h ∈ A, P.IsContact z h → rks θ (z a) ≤ ε

def Nearly (A : Set (Label n)) (θ ε : ℝ) (f : P.R) : Prop :=
  ∀ a : ℕ → P.F, UltraPower.mk late a = f → ∀ θ' < θ, ∀ ε' > ε, ∀ᶠ i in late, P.Vanishes A θ' ε' (a i)

structure Lifts (φ : P.F →ₒ P.F) (σ σ' : SitedFieldEmbedding (Sht (matrices L) n) (Sht (matrices L) n)) : Prop where
  left : ∃ ψ : P.F₁ →ₒ P.F₁, φ.comp P.y = P.y.comp ψ ∧ (linEmb ψ).comp P.emb = P.emb.comp σ
  right : ∃ ψ : P.F₁ →ₒ P.F₁, φ.comp P.x = P.x.comp ψ ∧ (linEmb ψ).comp P.emb = P.emb.comp σ'

end Pair

variable (L n) in
structure Square extends Pair L n where
  sec : ℝ × ℝ → AddSubgroup toPair.R
  one_mem : 1 ∈ sec 0
  mul_mem {D D' : ℝ × ℝ} {s s' : toPair.R} : s ∈ sec D → s' ∈ sec D' → s * s' ∈ sec (D + D')
  copy_mem (g : 𝔖) {D : ℝ × ℝ} {s : toPair.R} : s ∈ sec D → g • s ∈ sec D
  lim_mem {D : ℝ × ℝ} {s : ℕ → toPair.R} : (∀ i, s i ∈ sec D) → ∀ᶠ k in Model.slow, Model.along k s ∈ sec D
  poly_mem {D : ℝ × ℝ} {s : toPair.R} : s ∈ sec D → s ∈ toPair.poly
  root : ℕ → F →ₒ F
  lifts_root {k : ℕ} : k ≠ 0 → toPair.Lifts (root k) (Sht.flow _ n (-Real.log k)) (Sht.flow _ n (-Real.log k))
  root_mem {k : ℕ} {D : ℝ × ℝ} {s : toPair.R} : k ≠ 0 → s ∈ sec D → UltraPower.map late (root k) s ∈ sec ((k : ℝ)⁻¹ • D)
  Θ : AddChar ℝ toPair.R₁
  Θ_scalar (g : 𝔖) (t : ℝ) : g • Θ t = Θ t
  Θ_mem {t : ℝ} : 0 ≤ t → toPair.fst (Θ t) ∈ sec (t, 0) ∧ toPair.snd (Θ t) ∈ sec (0, t)
  Λ : Type
  [ring : Ring Λ]
  G : Gauge Λ
  Amb : Type
  [group : AddCommGroup Amb]
  [left : Module toPair.R Amb]
  [right : Module Λ Amb]
  [comm : SMulCommClass toPair.R Λ Amb]
  Γ : ℝ × ℝ → Submodule Λ Amb
  smul_mem {D D' : ℝ × ℝ} {s : toPair.R} {ξ : Amb} : s ∈ sec D → ξ ∈ Γ D' → s • ξ ∈ Γ (D + D')
  finite (D : ℝ × ℝ) : G (Γ D) ⊥ ≠ ∞
  d : ℕ
  vol : ℝ
  vol_pos : 0 < vol
  len_eq {a b : ℝ} : 0 < a → 0 < b → G (Γ (a, b)) ⊥ = .ofReal (vol * (a * b) ^ d)

attribute [instance] Square.ring Square.group Square.left Square.right Square.comm

namespace Square
variable (S : Square L n)

def sec₁ (t : ℝ) : Set S.R₁ := {s | S.fst s ∈ S.sec (t, 0) ∧ S.snd s ∈ S.sec (0, t)}

def theta (D : ℝ × ℝ) : S.R := S.fst (S.Θ D.1) * S.snd (S.Θ D.2)

def eqns (A : Set (Label n)) (θ : ℝ) (D : ℝ × ℝ) : Set S.R := {f | f ∈ S.sec D ∧ S.Nearly A θ 0 f}

def term (fr : Frame) (a : S.R) (t : ℝ) (k : ℕ) : S.R := standardTensorPower fr ⌊t * k⌋₊ (UltraPower.map late (S.root k) a)

def im (s : S.R) (D : ℝ × ℝ) : Submodule S.Λ S.Amb := (S.Γ D).map (DistribSMul.toLinearMap S.Λ S.Amb s)

def span (A : Set (Label n)) (θ : ℝ) (D₀ D : ℝ × ℝ) : Submodule S.Λ S.Amb := ⨆ f ∈ S.eqns A θ D₀, S.im f (D - D₀)

def ideal (A : Set (Label n)) (θ : ℝ) (D : ℝ × ℝ) : Submodule S.Λ S.Amb := ⨆ D₀, S.span A θ D₀ D

structure IsDenom (D : ℝ × ℝ) (σ : S.R) : Prop where
  mem : σ ∈ S.sec D
  inv : ∃ τ ∈ S.poly, τ * σ = 1

def null (A : Set (Label n)) (θ : ℝ) : Submodule S.Λ S.Amb := ⨆ (f : S.R) (_ : S.Nearly A θ 0 f) (D : ℝ × ℝ), S.im f D

def rel (A : Set (Label n)) (θ : ℝ) (D : ℝ × ℝ) : Submodule S.Λ S.Amb := S.Γ D ⊓ S.null A θ

def length (A : Set (Label n)) (θ : ℝ) (D : ℝ × ℝ) : ℝ := (S.G (S.Γ D) (S.rel A θ D)).toReal

def HasRatios : Prop := ∀ (a : Op (Sht (matrices L) n)), ∀ ε > 0, ∃ t ≥ 0, ∃ σ ∈ S.sec₁ t, ∃ q ∈ S.sec₁ t, IsUnit σ ∧
  ‖ev (UltraPower.diag late (S.fixed a)) * od σ - q‖ ≤ ε

def IsTame (s : S.R₁) : Prop := ∀ w > 0, ∀ ε > 0, ∃ a : Op (Sht (matrices L) n), ∃ σ ∈ S.sec₁ w, ∃ τ ∈ S.sec₁ w, IsUnit σ ∧ IsUnit τ ∧
  ‖S.Θ 1 * ev (UltraPower.diag late (S.fixed a)) * od σ - s * τ‖ ≤ ε

def IsThick (A : Set (Label n)) : Prop := ∃ t > 0, ∃ μ > 0, ∀ᶠ t' in atTop, μ * t' ^ S.d ≤ S.length A 1 (t, t')

def IsRigid (β β' : Set (Label n)) : Prop := ∃ C > (0 : ℝ), ∃ σ ∈ S.sec₁ C, IsUnit σ ∧ ∀ D, ∀ f ∈ S.eqns β' C D, ∀ t > 0,
  Tendsto (fun t' => (S.G (S.im (S.fst σ * f) (t, t')) (S.span β 1 (C, C) ((C, 0) + D + (t, t')))).toReal / t' ^ S.d) atTop (𝓝 0)

end Square
end FormsAsCovers.Blur.Diagonal
