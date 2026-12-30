import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.MeanLength
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Multiplication

noncomputable section

namespace RankTwoForms.Lift

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable (K : Lin) [Tensor K] [ValuedField K] (P : Type)

@[ext] structure Amb where
  sites : Set Site
  source : K.Mod Unit
  kernel : P → K.Sub Unit
  rank : ℝ
  deg : Bool → ℝ
  gen : ℕ
  count : ℕ

variable {K P}

structure IsGeneral (𝒥 : K.Mod Unit → K.Mod Unit → ℝ → Prop) (S T : Set Site) (X Γ : K.Mod Unit) : Prop where
  countable : T.Countable
  disjoint : Disjoint S T
  le : Γ ≤ X
  lies : Lies (S ∪ T) Γ
  hall {Y J : K.Mod Unit} {c e : ℝ} : 𝒥 Y J e → Lies (S ∪ T)ᶜ Y → Lies Tᶜ J → Y ≲ ball 0 → Y * X ≲ J →
    (∀ Y' ≤ Y, Lies (S ∪ T)ᶜ Y' → Y ≲ Y' → c ≤ rk (span Γ) * len Y Y' + len (Y' * X) J) → c ≤ len (Y * Γ) J + e

namespace Amb

@[simps] instance instMul : Mul (Amb K P) :=
  ⟨fun N M => ⟨N.sites ∪ M.sites, N.source * M.source, fun z => N.kernel z ⊔ M.kernel z, N.rank * M.rank, fun i => N.deg i + M.deg i,
    max N.gen M.gen, N.count + M.count⟩⟩

@[simps] instance inst : One (Amb K P) := ⟨⟨∅, 1, fun _ => ⊥, 1, fun _ => 0, 0, 0⟩⟩

@[simps] def const (S : Set Site) (Γ : K.Mod Unit) : Amb K P := ⟨S, Γ, fun _ => ⊥, rk (span Γ), fun _ => 0, 0, 0⟩

variable (N : Amb K P)

structure Valid : Prop where
  countable : N.sites.Countable
  lies : Lies N.sites N.source
  kernel_on (z) : On N.sites (N.kernel z)
  integral : N.source ≤ ball 0
  rank_eq (z) : exc (span N.source) (N.kernel z) = N.rank
  rank_pos : 0 < N.rank
  deg_nonneg (i) : 0 ≤ N.deg i

def IsConst : Prop := N.Valid ∧ N = const N.sites N.source

def vol : ℝ := N.deg true * N.deg false

def tot : ℝ := N.deg true + N.deg false

def share (w : Weight P) (θ : ℝ) (X : K.Mod Unit) : ℝ := w.lenShare (vanish N.source N.kernel fun _ => θ) X / N.rank

end Amb

inductive Amb.Prod (p : Amb K P → Prop) : Amb K P → Prop
  | one : Prod p 1
  | of {N} : p N → Prod p N
  | mul {N M} : Prod p N → Prod p M → Disjoint N.sites M.sites → Prod p (N * M)

variable (K P) in
structure Kit.Data where
  (w γ : Weight P)
  [mean : w.IsMean]
  [mean' : γ.IsMean]
  side : P → Bool
  (H η : ℝ)
  unit : ℕ → ℝ
  Basic : Amb K P → Prop
  rel : Amb K P → K.Sub Unit
  jet : Amb K P → ℝ → K.Mod Unit

attribute [instance] Kit.Data.mean Kit.Data.mean'

namespace Kit.Data

variable (𝒦 : Kit.Data K P)

section

variable (N : Amb K P) (θ : ℝ) (X : K.Mod Unit)

def page (i : Bool) : Weight P := 𝒦.w.restrict {z | 𝒦.side z = i}

abbrev Plain : Amb K P → Prop := Amb.Prod fun N => 𝒦.Basic N ∨ N.IsConst

def Late : Prop := ∃ T M, 𝒦.Basic T ∧ 𝒦.Plain M ∧ M.gen < T.gen ∧ Disjoint T.sites M.sites ∧ T * M = N

structure Frame : Prop where
  late : 𝒦.Late N
  size : N.tot + N.count ≤ 𝒦.H

def zero : K.Mod Unit := twist θ N.source ⊔ N.source ⊓ sub (𝒦.rel N)

def length (J : K.Mod Unit) : ℝ := len X J / (𝒦.unit N.gen * N.rank)

def dim : ℝ := 𝒦.length N X (𝒦.zero N θ)

def gauss : ℝ := 𝒦.length N X (𝒦.jet N θ)

end

structure Stock : Prop where
  one_le : 1 ≤ 𝒦.H
  η_pos : 0 < 𝒦.η
  one_le_unit (g) : 1 ≤ 𝒦.unit g
  valid {N} : 𝒦.Basic N → N.Valid
  count {N} : 𝒦.Basic N → N.count = 1
  thin {N} : 𝒦.Basic N → N.vol = 0
  base {N} : 𝒦.Basic N → 0 < N.gen → N.tot = 0
  exists_rod (i) {a} {S : Set Site} : a ∈ Set.Icc 0 𝒦.H → S.Countable →
    ∃ F, 𝒦.Basic F ∧ Disjoint S F.sites ∧ F.gen = 0 ∧ F.deg i = a ∧ F.deg (!i) = 0
  exists_base {g} {S : Set Site} : g ∈ Set.Icc 1 9 → S.Countable → ∃ T, 𝒦.Basic T ∧ Disjoint S T.sites ∧ T.gen = g

structure AtPoints : Prop where
  rel_on {N} : 𝒦.Frame N → On N.sites (𝒦.rel N)
  share_rel {N} : 𝒦.Frame N → N.share 𝒦.w 𝒦.H (N.source ⊓ sub (𝒦.rel N)) ≤ 𝒦.η
  balanced {N θ X} : 𝒦.Frame N → θ ∈ Set.Icc 0 𝒦.H → X ≤ N.source → 𝒦.dim N θ X ≤ N.vol * N.share 𝒦.w θ X + 𝒦.η
  le_dim {N θ} : 𝒦.Frame N → θ ∈ Set.Icc 0 𝒦.H → θ * N.vol ≤ 𝒦.dim N θ N.source + 𝒦.η
  cut {N F i θ X} {S : Set Site} : 𝒦.Late N → 𝒦.Plain F → F.gen < N.gen → F.deg (!i) = 0 → Disjoint N.sites F.sites → 𝒦.Frame (N * F) →
    θ ∈ Set.Icc 0 𝒦.H → X ≤ (N * F).source → S.Countable → ∃ u ≤ F.source, Lies (F.sites ∪ (S ∪ N.sites)ᶜ) u ∧ rk (span u) = F.rank ∧
      θ ≤ F.share 𝒦.w θ u + 𝒦.η ∧
      𝒦.dim (N * F) θ (X ⊔ N.source * u) ≤ θ * N.vol + F.deg i * N.deg (!i) * (N * F).share 𝒦.w θ X + 𝒦.η

structure AtGauss : Prop where
  share_rel' {N} : 𝒦.Frame N → N.share 𝒦.γ 𝒦.H (N.source ⊓ sub (𝒦.rel N)) ≤ 𝒦.η
  jet_lies {N θ} : 𝒦.Frame N → 1 ≤ θ → Lies N.sites (𝒦.jet N θ)
  jet_mem {N θ} : 𝒦.Frame N → 1 ≤ θ → 𝒦.jet N θ ∈ Set.Icc (twist θ N.source) N.source
  share_jet {N θ} : 𝒦.Frame N → 1 ≤ θ → (∀ i, 2 * θ ≤ N.deg i) → N.share 𝒦.γ θ (𝒦.jet N θ) ≤ 𝒦.η
  gauss_le {N θ X} : 𝒦.Frame N → 1 ≤ θ → (∀ i, 2 * θ ≤ N.deg i) → X ≤ N.source → 𝒦.gauss N θ X ≤ 2 * θ * N.tot * N.share 𝒦.γ θ X + 𝒦.η
  gauss_source {N θ} : 𝒦.Frame N → 1 ≤ θ → (∀ i, 2 * θ ≤ N.deg i) → |𝒦.gauss N θ N.source - θ ^ 2 * N.tot / 2| ≤ θ ^ 3
  matching {N V θ X} : 𝒦.Late N → 𝒦.Plain V → V.gen = 0 → V.deg false = 0 → Disjoint N.sites V.sites → 𝒦.Frame (N * V) → 1 ≤ θ →
    (∀ i, 2 * θ ≤ N.deg i) → X ≤ N.source → Lies V.sitesᶜ X →
    V.deg true * 𝒦.gauss N θ X ≤ (N.tot + θ) * 𝒦.gauss (N * V) θ (X * V.source) + 𝒦.η
  cut' {N F θ X} {S : Set Site} : 𝒦.Late N → 𝒦.Plain F → F.gen = 0 → F.deg false = 0 → Disjoint N.sites F.sites → 𝒦.Frame (N * F) →
    1 ≤ θ → (∀ i, 2 * θ ≤ N.deg i) → X ≤ (N * F).source → S.Countable → ∃ u ≤ F.source, Lies (F.sites ∪ (S ∪ N.sites)ᶜ) u ∧
      rk (span u) = F.rank ∧ θ ≤ F.share 𝒦.γ θ u + 𝒦.η ∧
      𝒦.gauss (N * F) θ (X ⊔ N.source * u) + F.deg true * (θ - (N * F).share 𝒦.γ θ X) ^ 2 / 4 ≤ 𝒦.gauss (N * F) θ (N * F).source + θ ^ 3
  maximum {N i θ t X} : 𝒦.Frame N → t ∈ Set.Icc 0 𝒦.H → θ ∈ Set.Icc 0 ((𝒦.page i).mass * t / 2) → X ≤ N.source →
    N.share 𝒦.γ θ X ≤ 𝒦.H * N.share (𝒦.page i) t X + 𝒦.η
  jet_generates {N θ X} : 𝒦.Frame N → 1 ≤ θ → (∀ i, 2 * θ ≤ N.deg i) → X ≤ N.source →
    𝒦.H ≤ N.share 𝒦.w 𝒦.H X + 𝒦.H * 𝒦.length N (𝒦.jet N θ) (X ⊔ 𝒦.zero N 𝒦.H) + 𝒦.η
  glue {N θ} : 𝒦.Frame N → 1 ≤ θ → (∀ i, 4 * θ ≤ N.deg i) → ∃ I : Bool → K.Mod Unit, (∀ i, I i ≤ N.source ∧ N.share (𝒦.page i) θ (I i) ≤ 𝒦.η) ∧
    𝒦.length N (𝒦.jet N (2 * θ)) (I true ⊔ I false ⊔ 𝒦.zero N θ) ≤ 𝒦.η
  exists_separator {θ} {S : Set Site} : θ ∈ Set.Icc 𝒦.H⁻¹ 𝒦.H → S.Countable → ∃ (D : _) (E : Bool → K.Mod Unit), 𝒦.Plain D ∧ Disjoint S D.sites ∧
    D.gen = 0 ∧ D.count ≤ 9 ∧ (∀ i, D.deg i = θ ∧ E i ≤ D.source ∧ Lies D.sites (E i) ∧ D.share (𝒦.page !i) θ (E i) ≤ 𝒦.η) ∧
    D.share 𝒦.γ θ (E true ⊔ E false) ≤ 𝒦.η ∧ 𝒦.H ≤ D.share 𝒦.w 𝒦.H (E true ⊔ E false) + 𝒦.η ∧
    ∃ δ ≤ E true ⊔ E false, Lies D.sites δ ∧ rk (span δ) = D.rank ∧ 𝒦.H ≤ D.share 𝒦.w 𝒦.H δ + 𝒦.η

end Kit.Data

variable (K P) in
structure Kit extends Kit.Data K P, toData.Stock, toData.AtPoints, toData.AtGauss

end RankTwoForms.Lift
