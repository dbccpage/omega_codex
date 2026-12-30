import Gln.GaussianModel.SteinbergRankThree.Frobenius.Pushforward
import Gln.GaussianModel.SteinbergRankThree.Frames.Model
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.VarietyTheory
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.SteinbergForm
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Extension

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge Frobenius Matrix
open GaussianFoundations.Ideles (Place)
open scoped MatrixGroups
noncomputable section

def Frobenius.Enters {F : Lin} [Tensor F] (k : SubField F) (δ : ℝ) (X Y : Sys F) : Prop :=
  ∃ (P : Sys F) (κ : ℝ) (N A D N' A' : _) (f : F.Map Unit Unit), P.Over k ⊤ ∧ 0 < κ ∧ (1 - δ) * κ ≤ P.hull k κ ∧ sys N A = P * X ∧ sys N' A' = Y ∧
    k D ∧ D ≤ N ∧ exc N D ≤ δ * κ * Y.rank ∧ k f.graph ∧ f.image D ≤ N' ∧ exc N A = Y.rank ∧ dist (D ⊓ A) (D ⊓ f.preimage A') ≤ δ * Y.rank

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} (𝓕 : Functions W σ)

namespace Functions

abbrev move (φ : W.pairs) : Sys 𝓕.Fn →* Sys 𝓕.Fn := push (𝓕.act φ)

def AtLevel (N : ℕ) (X : Sys 𝓕.Fn) : Prop := ∀ g ∈ G.level N, ∀ φ : W.pairs, φ.1 = (1, g.1) → 𝓕.act φ X.kernel = X.kernel

def HasLevel (X : Sys 𝓕.Fn) : Prop := ∃ N ≠ 0, 𝓕.AtLevel N X

structure Classes where
  V : Hodge.Variety 𝓕.Fn
  const_eq : V.const = 𝓕.const.range
  field_eq : V.field = ⊤
  act : W.pairs → V.Cl →L[ℝ] V.Cl
  dot_act (φ a b) : act φ a ⬝ act φ b = Z.exp φ.1.1 ^ 2 * (a ⬝ b)
  finite {X} (φ) : V.Finite X → V.Finite (𝓕.move φ X)
  act_cls {X} (φ) : V.Finite X → act φ (V.cls X) = V.cls (𝓕.move φ X)
  H : V.Cl
  timelike : Timelike H
  act_H (φ) : act φ H = Z.exp φ.1.1 • H
  Good : Sys 𝓕.Fn → Prop
  good_move {X} (φ) : Good X → Good (𝓕.move φ X)
  nef : H ∈ closure {ξ | ∃ X, Good X ∧ ∃ t ≥ (0 : ℝ), t • V.cls X = ξ}
  stage {ι : Type} [Finite ι] {X : ι → _} : (∀ i, Good (X i)) → ∃ (V' : Hodge.Variety 𝓕.Fn) (f : V'.Cl →L[ℝ] V.Cl), V'.const = V.const ∧
    (∀ a b, f a ⬝ f b = a ⬝ b) ∧ (∀ i, V'.Finite (X i)) ∧ ∃ N ≠ 0, ∀ Y, V'.Finite Y → Good Y ∧ V.Finite Y ∧ f (V'.cls Y) = V.cls Y ∧ 𝓕.AtLevel N Y

namespace Classes
variable {𝓕} {𝒞 : 𝓕.Classes} {X Y : Sys 𝓕.Fn}

theorem Good.finite (x : 𝒞.Good X) : 𝒞.V.Finite X := let ⟨_, _, _, _, f, _, _, h⟩ := 𝒞.stage fun _ : Unit => x; (h _ (f ())).2.1

theorem Good.level (x : 𝒞.Good X) : 𝓕.HasLevel X := let ⟨_, _, _, _, f, N, n, h⟩ := 𝒞.stage fun _ : Unit => x; ⟨N, n, (h _ (f ())).2.2.2⟩

theorem Good.one : 𝒞.Good 1 := let ⟨_, _, _, _, _, _, _, h⟩ := 𝒞.stage (X := Empty.elim) nofun; (h _ .one).1

theorem Good.mul (x : 𝒞.Good X) (y : 𝒞.Good Y) : 𝒞.Good (X * Y) :=
  let ⟨_, _, _, _, f, _, _, h⟩ := 𝒞.stage (X := ![X, Y]) (Fin.forall_fin_two.2 ⟨x, y⟩); (h _ ((f 0).mul (f 1))).1

theorem Good.move (x : 𝒞.Good X) (φ) : 𝒞.Good (𝓕.move φ X) := 𝒞.good_move φ x

variable (𝒞)

def good : Submonoid (Sys 𝓕.Fn) := ⟨⟨{X | 𝒞.Good X}, Good.mul⟩, Good.one⟩

def Bounded (y : 𝒞.V.Cl) : Prop := 𝒞.H ⬝ y = 0 ∧ y ∈ closure {ξ | ∃ X, 𝒞.Good X ∧ ∃ t ≥ (0 : ℝ), ∃ c : ℝ, t • 𝒞.V.cls X - c • 𝒞.H = ξ}

end Classes
end Functions

namespace Frobenius
variable {𝓕} (𝒞 : 𝓕.Classes)

structure Algebraic (f : SteinbergForm) where
  d : ℕ
  pos : 0 < d
  τ : (W.artin embE).group →ₜ* unitaryGroup (Fin d) ℂ
  Y : Addrˣ → (Fin d → ℂ) →ₗ[ℝ] 𝒞.V.Cl
  faithful (u) : (∀ h (c : ℂ), Y h (c • u) = 0) → u = 0
  bounded (h u) : 𝒞.Bounded (Y h u)
  act (φ : W.pairs) (z) (h u) : φ.1.1 = z.1 → 𝒞.act φ (Y (φ.1.2 * h) ((τ z).1 *ᵥ u)) = Z.exp z.1 • Y h u
  relation {ι : Type} [Fintype ι] (c : ι → ℂ) (h : ι → Addrˣ) (u) : (∀ x s, ∑ i, c i * f.φ (x * h i) s = 0) → ∑ i, Y (h i) (c i • u) = 0

variable (W) in
structure Prime where
  p : ℕ
  [prime : Fact p.Prime]
  v : Place E
  s : Split ℚ_[p]
  isAt : s.IsAt v
  integral : s.Integral
  θ : Z
  ϖ : ℚ_[p]ˣ
  exp_θ : Z.exp θ = p
  norm_ϖ : ‖ϖ.1‖ = (p : ℝ)⁻¹
  mem : (θ, s.gl (firstGL ϖ)) ∈ W.pairs

attribute [instance] Prime.prime

def Prime.S (x : Prime W) : W.pairs := ⟨_, x.mem⟩

def Prime.Unipotent (x : Prime W) (φ : W.pairs) : Prop :=
  ∃ (a b : ℤ_[x.p]) (g : GL (Fin 3) ℚ_[x.p]), g.1 = !![1, 0, 0; a.1, 1, 0; b.1, 0, 1] ∧ φ.1 = (1, x.s.gl g)

structure Valuation (x : Prime W) where
  L : Lin
  [tensorL : Tensor L]
  [valuedL : ValuedField L]
  Ω : Lin
  [tensor : Tensor Ω]
  [valued : ValuedField Ω]
  old : SitedFieldEmbedding K L
  incl : SitedFieldEmbedding L Ω
  scales : IsScalingEmbedding incl 1
  emb : SitedFieldEmbedding 𝓕.Fn Ω
  emb_const {ι : Type} [Finite ι] (X : K.Sub ι) : emb (𝓕.const X) = incl (old X)
  frob : ℤ → SitedFieldEmbedding L L
  frob_add {ι : Type} [Finite ι] (i j) (X : L.Sub ι) : frob (i + j) X = frob i (frob j X)
  frob_scales (j) : IsScalingEmbedding (frob j) (x.p ^ (-j))
  frob_compat_base {ι : Type} [Finite ι] (j) (X : K.Sub ι) : frob j (old X) = old (σ (x.θ ^ j) X)
  parabolic {φ : W.pairs} {j : ℤ} {g : GL (Fin 3) ℚ_[x.p]} : φ.1 = (x.θ ^ j, x.s.gl g) → g.det = x.ϖ ^ j → g 0 1 = 0 → g 0 2 = 0 →
    ∀ t > 0, ∀ {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] (f : Mat (ι ⊕ κ) μ) (Y A),
      test (x.p ^ j * t) f ((incl (frob j Y)).prod (emb (𝓕.act φ A))) = test t f ((incl Y).prod (emb A))
  moved : ∃ (φ : W.pairs) (g : SL(3, ℚ_[x.p])) (N A Y : _), φ.1 = (1, x.s.gl g) ∧ 𝒞.Good (sys (𝓕.const N) A) ∧ A ≤ 𝓕.const N ∧ Y ≤ old N ∧
    exc (red (incl Y)) (red (emb (𝓕.act φ A))) ≠ exc (red (incl Y)) (red (emb A))
  hull {N A Λ r} : 𝒞.Good (sys (𝓕.const N) A) → 0 ≤ Λ → r < rawHull 𝓕.const.range Λ (𝓕.const N) A → ∀ᶠ T in atTop,
    ∀ Y ∈ Set.Icc (twist T (lat (old N))) (lat (old N)), T * r ≤ len (lat (old N)) Y + Λ * len (scales.mod Y) (twist T (lat (incl (old N))) ⊔ sub (emb A))

attribute [instance] Valuation.tensorL Valuation.valuedL Valuation.tensor Valuation.valued

end Frobenius
end
end SteinbergRankThree
