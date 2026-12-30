import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.HomologyRank
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.SingleFactor

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {ι κ Λ : Type}
  (W : Windows v ι Λ)

structure Choice where
  window : Finset Λ
  scale : ℝ
  root : ι → Root Ω G P
  sites : ι → Set Site
  one_le : 1 ≤ scale
  apart : (W.sheaves window scale).Apart sites
  lies (i) : (root i).Lies v (sites i)
  width_eq (i) : (root i).frame.width = scale

structure IsGraph (T T' : Frame Ω G P) (s : ℝ) (U : Set G) (θ : ℝ) (X : Ω.Sub Unit) : Prop where
  «on» : On (T.sites ∪ T'.sites) X
  le {ψ : Profile G} : (∀ g, ψ g ≤ U.indicator (fun _ => θ) g) → X ≤ T.D T' (s • ψ)
  ge {ψ : Profile G} : (∀ g ∈ closure U, θ < ψ g) → T.D T' (s • ψ) ≤ X

def Windows.IsMatching (e : κ ⊕ κ ≃ ι) (U : κ → Set G) (θ : κ → ℝ) (a : Λ) : Prop := ∀ᶠ D in atTop, ∀ᶠ s in atTop, ∃ X : κ → Ω.Sub Unit,
  letI M := W.sheaves D s
  M.space a = ⨅ j, X j ∧ ∀ j, IsGraph (M.frame a (e (.inl j))) (M.frame a (e (.inr j))) s (U j) (θ j) (X j)

open Function in
structure Windows.HasExactLeafNets [DecidableEq ι] (𝓛 : LeafFamily v) : Prop where
  whole : ∀ a ∈ W.good, ∃ b ∈ W.good, ∀ᶠ D in atTop, ∀ᶠ s in atTop, letI M := W.sheaves D s
    M.frame b = M.frame a ∧ M.space b = ⨅ i, (M.frame a i).space
  exact : ∀ᶠ β in thin G, ∀ a ∈ W.good, ∀ᶠ D in atTop, ∀ J : ι → ℕ, ∃ C, ∃ N ∈ thin G, ∀ᶠ s in atTop, ∀ b : ∀ i, Branch 𝓛 (J i), (W.sheaves D s).Suits b s C N →
    ∀ k : ∀ i, Fin (J i) → ℕ, (∀ i j, k i j + 𝓛.h ≤ ((b i).leaf j).length) → ∀ i j, Exact (fun e => ((b i).leaf j).op (k i j + e))
      (fun e => (W.sheaves D s).forest b (update k i (k i + Pi.single j e)) a) (fun e => (W.sheaves D s).sheafRelations (s • β) b (update k i (k i + Pi.single j e)) a) 0

variable [Fintype ι]

namespace Choice

variable {W} (c : Choice W) (β : Profile G) (a : Λ)

abbrev sheaves : Sheaves v ι Λ := W.sheaves c.window c.scale

def source : Ω.Sub Unit := univ.inf fun i => (c.root i).source

def termRelations : Ω.Sub Unit := univ.sup fun i => (c.root i).rootRelations (c.sheaves.frame a i) (c.scale • β)

def unit : ℝ := ∏ i, β.area * (c.sheaves.unit i * c.scale ^ 2 * (c.root i).unit)

def rank : ℝ := exc (c.sheaves.space a ⊓ c.source) (c.termRelations β a) / c.unit β

end Choice

variable [DecidableEq ι]

structure IsLimit (𝓛 : LeafFamily v) (β : Profile G) (𝒰 : Ultrafilter (Choice W)) (R : Λ → ℝ) : Prop where
  cell : IsCell S β
  large : Tendsto (fun c : Choice W => (c.window, c.scale)) 𝒰 (atTop.curry atTop)
  size : ∃ C, ∀ᶠ c : Choice W in 𝒰, ∀ i, exc (c.root i).source (c.root i).null ≤ C * (c.root i).unit
  rank (a) : Tendsto (fun c : Choice W => c.rank β a) 𝒰 (𝓝 (R a))
  exact {h d} {t : Finset Λ → ℝ → ℕ → Fin h → Ω.Map Unit Unit} : (∀ᶠ D in atTop, IsRegular 𝓛 β (W.sheaves D) d (t D)) → ∀ ε > 0, ∀ᶠ c : Choice W in 𝒰,
    defect (t c.window c.scale) (fun a => c.sheaves.space (d a) ⊓ c.source) (fun a => c.termRelations β (d a)) ≤ ε * c.unit β

open Hodge MeasureTheory in
def Windows.HasNumbers [IsRich Ω] [v.Pointed] (y : ι → v.variety.Cl) (R : (ι → ℤˣ) → Λ → ℝ) : Prop :=
  ∃ c ≠ (0 : ℝ), ∃ N : G → Set G, (∀ g, N g ∈ 𝓝 g) ∧
  ∀ (κ : Type) [Fintype κ] (e : κ ⊕ κ ≃ ι) (U : κ → Set G) (θ : κ → ℝ) (w : ι → ℝ) (a : ℝ → Λ) (l : Filter ℝ), l ≤ 𝓝[>] 0 →
    (∀ j, 0 ≤ θ j ∧ IsOpen (U j) ∧ volume (frontier (U j)) = 0 ∧ ∃ g, U j ⊆ N g) →
    (∀ᶠ t in l, W.IsMatching e U (t • θ) (a t) ∧ W.width (a t) = 1 + t • w ∧ a t ∈ W.good) →
      Tendsto (fun t => (∑ σ : ι → ℤˣ, (∏ i, (σ i : ℝ)) * R σ (a t)) / t ^ Fintype.card ι) l
        (𝓝 (∏ j, c * θ j ^ 2 * ∫ g in U j, y (e (.inl j)) ⬝ (Surface.Var.Map.act v g).towerHom.cl (y (e (.inr j)))))

variable {W} {𝓛 : LeafFamily v} {β : Profile G} {𝒰 : Ultrafilter (Choice W)} {R : Λ → ℝ}

namespace Choice

omit [DecidableEq ι]

variable (c : Choice W)

theorem unit_pos (z : β ≠ 0) (a : Λ) : 0 < c.unit β := prod_pos fun i _ => by
  have := Divisor.area_pos.2 z; have := c.sheaves.unit_eq a i ▸ Frame.unit_pos _; have := c.one_le; have := (c.lies i).unit_pos
  positivity

theorem on_source : On (⋃ i, c.sites i) c.source := Class.finsetInf _ fun i _ => On.mono (c.lies i).on_source (Set.subset_iUnion _ i)

theorem disjoint : Disjoint c.sheaves.sites (⋃ i, c.sites i) := Set.disjoint_iUnion_right.2 c.apart.apart

theorem excess_module_le {X Y : Ω.Sub Unit} (x : On c.sheaves.sites X) (y : On c.sheaves.sites Y) (β a) :
    exc (X ⊓ c.source) (c.termRelations β a) ≤ exc (Y ⊓ c.source) (c.termRelations β a) + exc X Y * ∏ i, exc (c.root i).source (c.root i).null := by
  have z : On (⋃ i, c.sites i) (univ.sup fun i => (c.root i).null) := Class.finsetSup _ fun i _ => On.mono (c.lies i).on_null (Set.subset_iUnion _ i)
  have l : (univ.sup fun i => (c.root i).null) ≤ c.termRelations β a := sup_mono_fun fun _ _ => le_sup_right
  rw [← excess_finsetInf c.apart.disjoint fun i _ => ⟨(c.lies i).on_source, (c.lies i).on_null⟩, ← source]
  generalize (univ.sup fun i => (c.root i).null) = Z at z l
  have e {X : Ω.Sub Unit} (x : On c.sheaves.sites X) : exc (X ⊓ c.source) Z = rk X * exc c.source Z := by
    simpa using excess_inf_sup_of_on_compl₂ (A := ⊥) x (Class.bot _) (On.mono c.on_source c.disjoint.subset_compl_left) (On.mono z c.disjoint.subset_compl_left)
  have k : exc (X ⊓ c.source) (Y ⊓ c.source ⊔ Z) ≤ exc X Y * exc c.source Z := by
    have p := e (Class.sup _ x y); have q := e y
    refine (excess_mono₃ (le_sup_of_le_left (inf_le_inf_right _ le_sup_left) : _ ≤ (X ⊔ Y) ⊓ c.source ⊔ Z) le_rfl).trans_eq ?_
    generalize exc c.source Z = t at p q
    rw [excess_of_ge₂ (by gcongr; exact le_sup_right)]; unfold exc at p q ⊢; linarith
  linarith [excess_triangle₄ (X ⊓ c.source) (Y ⊓ c.source ⊔ Z) (c.termRelations β a), excess_sup_le₂ (Y ⊓ c.source) Z (c.termRelations β a), excess_eq_zero₂.2 l]

end Choice

namespace IsLimit

variable (x : IsLimit W 𝓛 β 𝒰 R)

include x

theorem eventually {p : Finset Λ → ℝ → Prop} (k : ∀ᶠ D in atTop, ∀ᶠ s in atTop, p D s) : ∀ᶠ c : Choice W in 𝒰, p c.window c.scale :=
  x.large.eventually (p := Function.uncurry p) (eventually_curry_iff.2 k)

theorem mem (a) : ∀ᶠ c : Choice W in 𝒰, a ∈ c.window :=
  x.eventually (p := fun D _ => a ∈ D) ((eventually_ge_atTop {a}).mono fun _ m => .of_forall fun _ => singleton_subset_iff.1 m)

theorem nonneg (a) : 0 ≤ R a := ge_of_tendsto' (x.rank a) fun c => div_nonneg (exc_nonneg ..) (c.unit_pos x.cell.ne_zero a).le

theorem exists_le : ∃ C, ∀ᶠ c : Choice W in 𝒰, ∀ (a Y) (δ : ℝ), On c.sheaves.sites Y → a ∈ c.window →
    exc (c.sheaves.space a) Y ≤ δ * ∏ i, rk (c.sheaves.frame a i).space →
      c.rank β a ≤ exc (Y ⊓ c.source) (c.termRelations β a) / c.unit β + C * δ * ∏ i, W.width a i ^ 2 := by
  obtain ⟨C, l⟩ := x.size
  refine ⟨∏ _ : ι, C / β.area, l.mono fun c l a Y δ o m d => ?_⟩
  have p := c.unit_pos x.cell.ne_zero a; have := Divisor.area_pos.2 x.cell.ne_zero
  rw [Choice.rank, div_add' _ _ _ p.ne', div_le_div_iff_of_pos_right p]
  refine (c.excess_module_le (c.sheaves.on a) o β a).trans (add_le_add le_rfl ((mul_le_mul d (Finset.prod_le_prod₀ (fun _ _ => exc_nonneg ..) fun i _ => l i)
    (prod_nonneg fun _ _ => exc_nonneg ..) ((exc_nonneg ..).trans d)).trans_eq ?_))
  rw [mul_comm _ δ]; simp only [Choice.unit, mul_assoc δ, ← prod_mul_distrib, Frame.rk_space, Sheaves.unit_eq, W.width_eq _ c.one_le m]
  congr 2; ext i; field_simp

theorem le_prod : ∃ C, ∀ a, R a ≤ C * ∏ i, W.width a i ^ 2 := x.exists_le.imp fun C l a => le_of_tendsto (x.rank a) <| by
  filter_upwards [l, x.mem a] with c l m
  have e := excess_finsetInf (s := univ) (Y := fun _ => ⊥) (c.sheaves.disjoint a) fun i _ => ⟨Frame.on_space _, Class.bot _⟩
  simpa [excess_eq_zero₂.2 bot_le] using l a ⊥ 1 (Class.bot _) m (by simpa using (excess_mono₃ (Finset.le_inf fun i _ => c.sheaves.le a i) le_rfl).trans_eq e)

theorem le_add : ∃ C, ∀ (a b) (δ : ℝ), (∀ᶠ D in atTop, ∀ᶠ s in atTop, letI M := W.sheaves D s
      M.frame a = M.frame b ∧ exc (M.space a) (M.space b) ≤ δ * ∏ i, rk (M.frame a i).space) → R a ≤ R b + C * δ * ∏ i, W.width a i ^ 2 :=
  x.exists_le.imp fun C l a b δ k => le_of_tendsto_of_tendsto (x.rank a) ((x.rank b).add_const _) <| by
    filter_upwards [l, x.mem a, x.eventually k] with c l m k
    simpa only [Choice.rank, Choice.termRelations, Choice.sheaves, k.1] using l a _ δ (c.sheaves.on b) m k.2

end IsLimit

end

end SteinbergRankThree.Picard.Modules
