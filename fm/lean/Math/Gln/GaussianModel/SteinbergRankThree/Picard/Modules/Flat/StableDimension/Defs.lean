import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.GrowthBounds

namespace SteinbergRankThree.Hodge

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

noncomputable section

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {ι : Type} [Finite ι]

def rawWith (k : SubField Ω) (Λ : ℝ) (N A : Ω.Sub ι) (M : Sys Ω) : ℝ :=
  letI p := Classical.epsilon fun p : Ω.Sub Unit × Ω.Sub Unit => sys p.1 p.2 = M ∧ ∃ S, On S N ∧ On S A ∧ On Sᶜ p.1 ∧ On Sᶜ p.2
  rawHull k Λ (N ⊓ p.1.pow ι) (A ⊔ p.2.pow ι) / M.rank

namespace Family

variable (𝓕 : Family V) (κ ω : ℕ → ℝ) (N A M : ℕ → Ω.Sub ι)

def hullOf (Y : ℕ → Sys Ω) (Λ : ℝ) : ℝ := limUnder 𝓕.late fun i =>
  rawWith V.const (i.2.2 * 𝓕.unit i.1 ^ 2 * Λ) (N i.1) (A i.1) (i.2.1 * Y i.1) / (i.2.2 * 𝓕.unit i.1 ^ 2 * κ i.1)

def dimOf (Y : ℕ → Sys Ω := 1) : ℝ := ⨆ Λ : ℕ, 𝓕.hullOf κ N A Y Λ

def Little (μ f : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, f n ≤ ε * μ n

structure Sized : Prop where
  pos (n) : 0 < κ n
  source (n) : V.const (N n)
  kernel (n) : V.field (A n)
  size : ∃ C, ∀ᶠ n in 𝓕.𝒰, exc (N n) (A n) ≤ C * κ n

structure Tempered : Prop extends 𝓕.Sized κ N A where
  le : ∃ c : ℝ, ∀ (Y : ℕ → Sys Ω) (w : ℝ), (∀ᶠ n in 𝓕.𝒰, V.Width (Y n) (w * 𝓕.unit n)) → ∀ Λ ≥ 0, 𝓕.hullOf κ N A Y Λ ≤ c * (1 + w) ^ 2

def Filled (N A : ℕ → Ω.Sub Unit) : Prop := 𝓕.Little κ (fun n => exc (N n) (A n)) ∨ ∃ p Y, 𝓕.IsBase p ∧ 𝓕.Over Y ∧ 𝓕.Late p Y ∧
  ∀ᶠ n in 𝓕.𝒰, sys (N n) (A n) = (p n).1 * Y n ∧ ω n = (p n).2 * 𝓕.unit n ^ 2

structure Relations : Prop where
  const (n) : V.const (M n)
  null : 𝓕.Little κ fun n => exc (N n ⊓ M n) (A n)
  corank : 𝓕.Little (ω * κ) fun n => exc (N n) (M n) - 𝓕.dimOf κ N A * (ω n * κ n)

def Tight : Prop := 𝓕.Little (ω * κ) fun n => 𝓕.dimOf κ N A * (ω n * κ n) - exc (N n) (M n)

end Family

variable (V) in
@[ext] structure Copy where
  (source kernel : ℕ → Ω.Sub Unit)
  sites : ℕ → Set Site
  countable (n) : (sites n).Countable
  const (n) : V.const (source n)
  field (n) : V.field (kernel n)
  on_source (n) : On (sites n) (source n)
  on_kernel (n) : On (sites n) (kernel n)

variable (V) in
@[ext] structure Sheaf extends Copy V where
  (top bot : ℕ → Ω.Sub Unit)
  le (n) : top n ≤ source n
  const_top (n) : V.const (top n)
  const_bot (n) : V.const (bot n)
  on_top (n) : On (sites n) (top n)
  on_bot (n) : On (sites n) (bot n)

namespace Copy

variable (f g : Copy V)

protected abbrev sys (n : ℕ) : Sys Ω := sys (f.source n) (f.kernel n)

abbrev rank (n : ℕ) : ℝ := exc (f.source n) (f.kernel n)

structure Off (R : ℕ → Set Site) : Prop where
  pos (n) : 0 < f.rank n
  disjoint (n) : Disjoint (R n) (f.sites n)

@[simps] def mul : Copy V where
  source n := f.source n ⊓ g.source n
  kernel n := f.kernel n ⊔ g.kernel n
  sites n := f.sites n ∪ g.sites n
  countable n := (f.countable n).union (g.countable n)
  const n := Class.inf _ (f.const n) (g.const n)
  field n := Class.sup _ (f.field n) (g.field n)
  on_source n := Class.inf _ (On.mono (f.on_source n) Set.subset_union_left) (On.mono (g.on_source n) Set.subset_union_right)
  on_kernel n := Class.sup _ (On.mono (f.on_kernel n) Set.subset_union_left) (On.mono (g.on_kernel n) Set.subset_union_right)

end Copy

namespace Sheaf

variable (X X' : Sheaf V)

@[simps toCopy top bot] def mul (f : Copy V) : Sheaf V where
  toCopy := X.toCopy.mul f
  top n := X.top n ⊓ f.source n
  bot := X.bot
  le n := inf_le_inf_right _ (X.le n)
  const_top n := Class.inf _ (X.const_top n) (f.const n)
  const_bot := X.const_bot
  on_top n := Class.inf _ (On.mono (X.on_top n) Set.subset_union_left) (On.mono (f.on_source n) Set.subset_union_right)
  on_bot n := On.mono (X.on_bot n) Set.subset_union_left

abbrev low (n : ℕ) : Ω.Sub Unit := X.source n ⊓ X.bot n

structure Maps (R : ℕ → Set Site) (f : ℕ → Ω.Map Unit Unit) : Prop where
  const (n) : V.const (f n).graph
  on (n) : On (R n) (f n).graph
  source (n) : (f n).image (X.source n) ≤ X'.source n
  kernel (n) : (f n).image (X.kernel n) ≤ X'.kernel n
  top (n) : (f n).image (X.top n) ≤ X'.top n
  bot (n) : (f n).image (X.bot n) ≤ X'.bot n

structure Realised (𝓕 : Family V) (κ ω : ℕ → ℝ) (M : ℕ → Ω.Sub Unit) : Prop where
  pos : ∀ᶠ n in 𝓕.𝒰, 0 < ω n
  tempered : 𝓕.Tempered κ X.source X.kernel
  filled : 𝓕.Filled κ ω X.source X.kernel
  relations : 𝓕.Relations κ ω X.source X.kernel M
  top : 𝓕.Tight κ ω X.top X.kernel M
  bot : 𝓕.Tight κ ω X.low X.kernel M

end Sheaf

variable (V) in
structure Spot (α ι β : Type) where
  X₀ : α → Sheaf V
  X : ι → Sheaf V
  X₁ : β → Sheaf V
  p : ℕ → ι → α → Ω.Map Unit Unit
  g : ℕ → β → ι → Ω.Map Unit Unit
  sites : ℕ → Set Site
  sites₀ (a n) : (X₀ a).sites n ⊆ sites n
  sites_le (i n) : (X i).sites n ⊆ sites n
  sites₁ (b n) : (X₁ b).sites n ⊆ sites n
  maps₀ (i a) : (X₀ a).Maps (X i) sites (p · i a)
  maps₁ (b i) : (X i).Maps (X₁ b) sites (g · b i)

theorem Dims.image_pow_le {β : Type} [Finite β] {S : Set Site} {f : Ω.Map ι β} {P : Ω.Sub Unit} (o : On S f.graph) (p : On Sᶜ P) :
    f.image (P.pow ι) ≤ P.pow β := Lin.Map.image_le_iff.2 fun x m => by
  obtain ⟨z, ⟨g, p⟩, rfl⟩ := (map_inf_pow ⟨S, o, p⟩ .fst).ge ⟨⟨Sum.elim x (f x), Lin.Map.mem_graph.2 rfl, by simp⟩, m⟩
  have := fun b => mem_pow.1 p (.inr b)
  have g := Lin.Map.mem_graph.1 g
  simp_all [Function.comp_def]

theorem Sheaf.Maps.mul {X X' : Sheaf V} {R t} (m : X.Maps X' R t) {f : Copy V} (o : f.Off R) :
    (X.mul f).Maps (X'.mul f) (fun n => R n ∪ f.sites n) t := by
  have h {n} {P : Ω.Sub Unit} (p : On (f.sites n) P) : (t n).image P ≤ P := by
    simpa using Dims.image_pow_le (m.on n) (On.mono p (o.disjoint n).subset_compl_left)
  have k {n Y Y'} (l : (t n).image Y ≤ Y') : (t n).image (Y ⊓ f.source n) ≤ Y' ⊓ f.source n :=
    le_inf (((t n).image_mono inf_le_left).trans l) (((t n).image_mono inf_le_right).trans (h (f.on_source n)))
  exact ⟨m.const, fun n => On.mono (m.on n) Set.subset_union_left, fun n => k (m.source n),
    fun n => ((t n).image_sup ..).le.trans (sup_le_sup (m.kernel n) (h (f.on_kernel n))), fun n => k (m.top n), m.bot⟩

namespace Spot

variable {α β : Type} [Fintype α] [Fintype ι] [Fintype β] (s : Spot V α ι β)

@[simps] def mul (f : Copy V) (o : f.Off s.sites) : Spot V α ι β where
  X₀ a := (s.X₀ a).mul f
  X i := (s.X i).mul f
  X₁ b := (s.X₁ b).mul f
  p := s.p
  g := s.g
  sites n := s.sites n ∪ f.sites n
  sites₀ a n := Set.union_subset_union_left _ (s.sites₀ a n)
  sites_le a n := Set.union_subset_union_left _ (s.sites_le a n)
  sites₁ a n := Set.union_subset_union_left _ (s.sites₁ a n)
  maps₀ i a := (s.maps₀ i a).mul o
  maps₁ b i := (s.maps₁ b i).mul o

def all : α ⊕ ι ⊕ β → Sheaf V := Sum.elim s.X₀ (Sum.elim s.X s.X₁)

def boundaries (n : ℕ) : Ω.Sub (ι × Unit) := (Lin.Map.matrix (s.p n)).image (.pi fun a => (s.X₀ a).top n) ⊔ .pi fun i => (s.X i).low n

def graph (n : ℕ) : Ω.Sub (ι × Unit ⊕ β × Unit) :=
  (Lin.Map.matrix (s.g n)).graph ⊓ (Lin.Sub.pi fun i => (s.X i).top n).prod ⊤ ⊔ (s.boundaries n).prod (.pi fun b => (s.X₁ b).low n)

def Acyclic (𝓕 : Family V) (κ : ℕ → ℝ) (Y : ℕ → Sys Ω := 1) : Prop :=
  letI A n := Lin.Sub.pi fun i => (s.X i).kernel n
  letI A₁ n := Lin.Sub.pi fun b => (s.X₁ b).kernel n
  𝓕.dimOf κ s.graph (fun n => (A n).prod (A₁ n)) Y ≤ 𝓕.dimOf κ s.boundaries A Y + 𝓕.dimOf κ (fun n => (s.graph n).map .snd) A₁ Y

structure Real (𝓕 : Family V) (κ ω : ℕ → ℝ) where
  M : ι → ℕ → Ω.Sub Unit
  M₁ : β → ℕ → Ω.Sub Unit
  realised₀ (a) : ∃ M, (s.X₀ a).Realised 𝓕 κ ω M
  realised (i) : (s.X i).Realised 𝓕 κ ω (M i)
  realised₁ (b) : (s.X₁ b).Realised 𝓕 κ ω (M₁ b)

end Spot

end

end SteinbergRankThree.Hodge
