import Gln.GaussianModel.RankTwo.Descent.Module
import Gln.GaussianModel.RankTwo.Descent.FatDiagonals
import Gln.GaussianModel.RankTwo.BaseChange.Existence

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] (S : GenericSurface Ω) (f : SitedFieldEmbedding S.const.lin k) {ι : Type} [Finite ι]

abbrev fn (A : Ω.Sub ι) : (Fun k).Sub ι := Fun.map f (S.toFun A)

abbrev family := (S.surf.map f).V.family

variable {S}

structure Lowers {k' : Lin} [Tensor k'] (f' : SitedFieldEmbedding S.const.lin k') (D : Set Site) (x : k.Sub Unit → k'.Sub Unit) : Prop where
  rk_eq {X} : On D X → rk (x X) = rk X
  mono {X Y} : On D X → On D Y → X ≤ Y → x X ≤ x Y
  on {U X} : U ⊆ D → On U X → On (U ∪ Dᶜ) (x X)
  comm {C} : On D C → x (f C) = f' C

namespace Lowers
omit [Complete k] [IsRich k]
variable {f} {k' k'' : Lin} [Tensor k'] [Tensor k''] {f' : SitedFieldEmbedding S.const.lin k'} {f'' : SitedFieldEmbedding S.const.lin k''} {D D' U : Set Site} {x : k.Sub Unit → k'.Sub Unit}

theorem point {x : Galois.Point k k'} (c : x.comp f.toPoint = f'.toPoint) : Lowers f f' D (x ·) :=
  ⟨fun _ => x.rk_eq _, fun _ _ l => x.mono l, fun _ o => On.inl (x.on o), fun {C} _ => congr($c C)⟩

theorem comp {y} (h' : Lowers f' f'' D' y) (h : Lowers f f' D x) (l : D ⊆ D') (o : ∀ {X}, On D X → On D' (x X)) : Lowers f f'' D (y <| x ·) where
  rk_eq a := (h'.rk_eq (o a)).trans (h.rk_eq a)
  mono a b l := h'.mono (o a) (o b) (h.mono a b l)
  on s a := On.mono (h'.on Set.inter_subset_right (On.inter (h.on s a) (o (On.mono a s)))) (by grind)
  comm a := by rw [h.comm a, h'.comm (On.mono a l)]

theorem move {g : Equiv.Perm Site} (h : Lowers f f' (g '' D) x) : Lowers f f' D fun X => perm g⁻¹ (x (perm g X)) where
  rk_eq a := by simp [h.rk_eq (On.image a g)]
  mono a b l := (perm g⁻¹).mono (h.mono (On.image a g) (On.image b g) ((perm g).mono l))
  on s a := by
    rw [← on_image_perm (g := g), perm_perm_inv, Set.image_union, Set.image_compl_eq g.bijective]
    exact h.on (Set.image_mono s) (On.image a g)
  comm a := by rw [← f.map_perm, h.comm (On.image a g), f'.map_perm, perm_inv_perm]

theorem map_inf {X C} (h : Lowers f f' D x) (s : U ⊆ D) (a : On U X) (c : On (D \ U) C) : x (X ⊓ f C) = x X ⊓ f' C := by
  have a' := On.mono a s; have c' := On.mono c Set.sdiff_subset; have i := Class.inf _ a' (f.on c')
  refine eq_of_le_of_rk_le (le_inf (h.mono i a' inf_le_left) (h.comm c' ▸ h.mono i (f.on c') inf_le_right)) ?_
  rw [h.rk_eq i, (On.indep a (f.on c) Set.disjoint_sdiff_right).rk_inf, (On.indep (h.on s a) (f'.on c) (by grind)).rk_inf, h.rk_eq a', f.rk_eq, f'.rk_eq]

end Lowers

namespace Presented
variable (Y : Presented k S) (f : SitedFieldEmbedding S.const.lin k) (P : k.Sub Unit → Ω.Sub Unit → ℝ → Prop) {T₀ : Set Site} {X : Sys (Fun k)} {t : Finset (Sys Ω)} {a e : ℝ}

structure Copy (X : Sys (Fun k)) (T₀ : Set Site) where
  T : Set Site
  countable : T.Countable
  off : Disjoint T₀ T
  G : k.Sub Unit
  on_G : On T G
  𝒜 : (Fun k).Sub Unit
  on_𝒜 : On (Y.sites ∪ T) 𝒜
  sys : Maass.sys (Fun.const k (Y.source ⊓ G)) 𝒜 = X

variable {Y} in
structure Copy.Side (C : Y.Copy X T₀) (t : Finset (Sys Ω)) (a e : ℝ) extends Base S (T₀ ∪ C.T) t a e where
  B : Ω.Sub Unit
  on_B : On (C.T ∪ T) B
  ρ : ℝ
  rank : exc (Fun.const k C.G ⊓ fn S f N) (fn S f B) = ρ
  unit : Y.unit * ρ / (κ * exc N A * X.rank) ∈ Set.Icc (1 - e) (1 + e)
  firm {k' : Lin} [Tensor k'] [Complete k'] [IsRich k'] (f' : SitedFieldEmbedding S.const.lin k') (x) : Lowers f f' (C.T ∪ T) x →
    1 - e ≤ Y.unit * exc (Fun.const k' (x C.G) ⊓ fn S f' N) (fn S f' B) / (κ * exc N A * X.rank)

variable {Y f} in
structure Copy.Side.Common {C : Y.Copy X T₀} (O : C.Side f t a e) (N A : Ω.Sub Unit) (h ε : ℝ) (J : k.Sub Unit) : Prop where
  le : Fun.const k J ≤ Fun.const k (Y.source ⊓ C.G) ⊓ fn S f (O.N ⊓ N)
  right : P J (A ⊔ O.B) (ε * O.ρ * exc N A)
  left : exc (Fun.const k J) (C.𝒜 ⊔ fn S f (O.A ⊔ A)) ≤ ε * exc O.N O.A * X.rank * exc N A
  corank : exc (Fun.const k (Y.source ⊓ C.G) ⊓ fn S f (O.N ⊓ N)) (Fun.const k J) ≤ O.κ * exc O.N O.A * X.rank * exc N A * h

def Shares (X : Sys (Fun k)) (a e : ℝ) (𝒱 : Finset (Sys Ω × ℝ × ℝ)) : Prop :=
  ∀ T₀ : Set Site, T₀.Countable → Y.sites ⊆ T₀ → ∃ C : Y.Copy X T₀, ∀ t, ∃ O : C.Side f t a e, ∀ p ∈ 𝒱,
    ∀ N A, On (T₀ \ Y.sites) N → On (T₀ \ Y.sites) A → Maass.sys N A = p.1 → ∃ J, O.Common P N A p.2.1 p.2.2 J

variable {Y} in
def Copy.Shares (C₀ : Y.Copy X Y.sites) (a e : ℝ) (𝒱 : Finset (Sys Ω × ℝ × ℝ)) : Prop := ∀ T₀ : Set Site, T₀.Countable → Y.sites ⊆ T₀ →
  ∃ C : Y.Copy X T₀, (∃ g : Equiv.Perm Site, (∀ s ∈ Y.sites, g s = s) ∧ perm g C₀.G = C.G ∧ perm g C₀.𝒜 = C.𝒜) ∧ ∀ t, ∃ O : C.Side f t a e, ∀ p ∈ 𝒱,
    ∀ N A, On (T₀ \ Y.sites) N → On (T₀ \ Y.sites) A → Maass.sys N A = p.1 → ∃ J, O.Common (fun J A δ => ∀ δ' ≥ δ, P J A δ') N A p.2.1 p.2.2 J

variable {Y f P} in
theorem Copy.Shares.shares {C : Y.Copy X Y.sites} {𝒱} (h : C.Shares f P a e 𝒱) : Y.Shares f P X a e 𝒱 := fun T c l =>
  (h T c l).imp fun _ h t => (h.2 t).imp fun _ h p m N A n a e => (h p m N A n a e).imp fun _ h => ⟨h.le, h.right _ le_rfl, h.left, h.corank⟩

structure IsModel (d : ℝ) (X : ℕ → Sys (Fun k)) : Prop where
  rational : (family S f).Rational X
  deg : ∑ i, (family S f).deg X i ≤ 2 * d
  le (n) : (X n).kernel ≤ (X n).source
  copies : ∃ (C : ∀ n, Y.Copy (X n) Y.sites) (η : ℝ → ℝ), (∀ ε > 0, 0 < η ε) ∧ ∀ a : ℚ, 0 < a → a ≤ 1 → ∀ e > 0, ∀ 𝒱 : Finset (Sys Ω × ℝ × ℝ),
    (∀ p ∈ 𝒱, 0 < p.2.2 ∧ ∃ z ≥ 1, (z + a + d) ^ 2 + p.2.2 * z ^ 2 ≤ p.2.1 ∧ ∃ B, Height.IsBox S.height B (fun _ => z) (η p.2.2 * z) (η p.2.2) ∧ ∏ i, B i = p.1) →
      ∀ᶠ n in hyperfilter ℕ, (C n).Shares f P a e 𝒱

variable {Y f P} in
theorem IsModel.shares {d X} (h : Y.IsModel f P d X) : ∃ η : ℝ → ℝ, (∀ ε > 0, 0 < η ε) ∧ ∀ a : ℚ, 0 < a → a ≤ 1 → ∀ e > 0, ∀ 𝒱 : Finset (Sys Ω × ℝ × ℝ),
    (∀ p ∈ 𝒱, 0 < p.2.2 ∧ ∃ z ≥ 1, (z + a + d) ^ 2 + p.2.2 * z ^ 2 ≤ p.2.1 ∧ ∃ B, Height.IsBox S.height B (fun _ => z) (η p.2.2 * z) (η p.2.2) ∧ ∏ i, B i = p.1) →
      ∀ᶠ n in hyperfilter ℕ, Y.Shares f P (X n) a e 𝒱 :=
  let ⟨_, η, p, h⟩ := h.copies
  ⟨η, p, fun a p l e q 𝒱 v => (h a p l e q 𝒱 v).mono fun _ h => h.shares⟩

variable {Y f} in
abbrev Meaning.IsModel (M : Y.Meaning f) : ℝ → (ℕ → Sys (Fun k)) → Prop := Y.IsModel f M.Takes

end Presented

variable (S) in
def HasImages : Prop := ∀ (k : Lin) [Tensor k] [Complete k] [IsRich k] (f : SitedFieldEmbedding S.const.lin k) (Y : Presented k S) (d : ℝ), 0 ≤ d →
  Y.HasDegree f d → Y.Sound f → ∃ X, ∀ M : Y.Meaning f, M.IsModel d X

end RankTwoForms.Descent
