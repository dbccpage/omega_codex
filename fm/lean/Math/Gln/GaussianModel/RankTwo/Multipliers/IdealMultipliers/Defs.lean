import Gln.GaussianModel.RankTwo.Algebraicity.LabelsAndBlindings
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.NefClasses

noncomputable section
namespace RankTwoForms.Label
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Surf Algebraicity₂
open scoped RealInnerProductSpace

variable {K F N : Ground} {e : K.Hom F} {ι β Y : Type} [Fintype ι]

structure Multiplied (i : K.Hom N) (A : Ideals K Y) (y₀ : Y) (η Λ : ℝ) (χ : Y → N.S.SystemClass₂) where
  φ : Y → (Op (Fun N.k))ˣ
  subsheaf (y) : N.S.V.Subsheaf (φ y).1.graph
  sites : Set Site
  on_φ (y) : On sites (φ y).1.graph
  off : On sitesᶜ A.kernel ∧ On sitesᶜ A.whole ∧ On sitesᶜ A.least ∧ ∀ y, On sitesᶜ (A.source y)
  poles (y) : letI b := Fun.map i.emb
    N.S.poles ((b (A.source y₀)).prod (b (A.source y)) ⊓ ((φ y).1.graph ⊔ Lin.Sub.prod ⊥ (b A.kernel))) ≼ exc A.whole A.kernel • χ y
  smooth : ∃ (M B : (Fun N.k).Sub Unit) (μ : ℝ), letI V := N.S.V
    (sys M B).Over V.const V.field ∧ On sitesᶜ M ∧ On sitesᶜ B ∧ 1 ≤ μ ∧ μ ≤ Λ ∧ μ ≤ (sys M B).hull V.const μ ∧
    ∀ y, rawHull V.const (2 * μ) (M.pow _) (B.pow _ ⊔ (φ y).1.graph) ≤ (1 + η) * μ * exc M B

def Multiplied.mono {i : K.Hom N} {A : Ideals K Y} {y₀ η Λ χ χ'} (m : Multiplied i A y₀ η Λ χ) (h : ∀ y, χ y ≼ χ' y) : Multiplied i A y₀ η Λ χ' :=
  { m with poles y := (m.poles y).trans ((h y).smul (exc_nonneg ..)) }

def comb (f : ι → K.S.Prim) (w : ι → ℝ) : K.S.SystemClass₂ := (0, ∑ i, w i • f i)

theorem norm_cl (e : K.Hom F) (α) : ‖e.cl α‖ = ‖α‖ := by simp [Prod.norm_def]

theorem cl_rulings (e : K.Hom F) : e.cl (1, 0) = (1, 0) := by ext <;> simp

theorem cl_comb (e : K.Hom F) (f : ι → K.S.Prim) (w) : e.cl (comb f w) = comb (e.prim ∘ f) w := by ext <;> simp [comb]

theorem fst_le_norm (α : K.S.SystemClass₂) (i) : α.1 i ≤ ‖α‖ := (Real.le_norm_self _).trans ((norm_le_pi_norm α.1 i).trans (norm_fst_le α))

structure Leaves (ξ : K.S.SystemClass₂) (f : ι → K.S.Prim) (W θ : ℝ) : Prop where
  nef : Nef ξ
  orth (i) : ⟪ξ.2, f i⟫ = 0
  out {w : ι → ℝ} {ρ : ℝ} : (∀ i, w i ∈ Set.Icc 0 W) → 0 ≤ ρ → 2 * ∑ i, w i ^ 2 ≤ dot ξ ξ + 2 * ρ * (ξ.1 0 + ξ.1 1) →
    Nef (ξ + (ρ + θ) • (1, 0) - comb f w)

def selects (y : β → Bool) (i : β × Bool) : ℕ := if y i.1 = i.2 then 1 else 0

def used (b : ℝ) : ℝ := b * ((b ^ 4) ^ 2 + (b ^ 4 + 1) ^ 2)

structure Term (Q : Residue e) (b : ℕ) (Λ : ℝ) (ξ : F.S.SystemClass₂) where
  A : Ideals K (Fin b → Bool)
  y₀ : Fin b → Bool
  f : Fin b × Bool → K.S.Prim
  d : Fin b × Bool → K.S.SystemClass₂
  ξ' : Q.N.S.SystemClass₂
  (ν θ D D' : ℝ)
  orthonormal : Orthonormal ℝ f
  unit_pos : 0 < ν
  nonneg : 0 ≤ θ
  large : b ^ 6 ≤ D
  le : D ≤ D'
  small : θ * D ≤ 1
  norm_le : ‖ξ‖ ≤ D
  whole_le : ‖K.S.cls (sys A.whole A.kernel)‖ ≤ ν * D'
  close : ‖Q.far.cl ξ - Q.near.cl ξ'‖ * D' ≤ 1
  near_le (i) : b * ‖d i - (0, f i)‖ ≤ θ
  source (y) : K.S.cls (sys (A.source y) A.kernel) = K.S.cls (sys A.whole A.kernel) - ν • ∑ p, d (p, y p)
  least : K.S.cls (sys A.least A.kernel) = K.S.cls (sys A.whole A.kernel) - ν • ∑ i, d i
  square : |dot ξ ξ - 2 * used b| ≤ 1
  square' : 2 * used b - 1 ≤ dot ξ' ξ'
  far : Leaves ξ (e.prim ∘ f) D θ
  near : Leaves ξ' (Q.base.prim ∘ f) D θ
  multiplied : Multiplied Q.base A y₀ (b : ℝ)⁻¹ Λ fun y =>
    A.cls Q.base A.whole + ν • (ξ' + θ • (1, 0) - comb (Q.base.prim ∘ f) fun i => b ^ 4 + selects y₀ i + selects y i)

end RankTwoForms.Label
