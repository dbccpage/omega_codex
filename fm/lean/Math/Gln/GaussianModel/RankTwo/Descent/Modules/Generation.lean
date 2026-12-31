import Gln.GaussianModel.RankTwo.Descent.Modules.Presentation

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin k} {I : Type} {l : Filter I} {L : I → Lin}
  [∀ i, Sited (L i)] {P : I → Type} {w : ∀ i, Weight (P i)} {T R R' : Set Site} {δ Λ m m' : ℝ}
set_option linter.unusedSectionVars false

namespace Target
variable (τ : Target L P T) (a : ∀ x : Σ i, P i, (L x.1).Sub Unit) (i : I) (X Z : (L i).Sub Unit)

theorem mul_share (Λ : ℝ) : Λ / τ.r i * (w i).share (fun z => τ.ker i z ⊔ a ⟨i, z⟩) Z = Λ * τ.share w a i Z := by
  simp only [share, Weight.share, pow_unit]; ring

theorem hull_le (Λ : ℝ) : τ.hull w Λ a i X ≤ exc X Z + Λ * τ.share w a i Z := τ.mul_share (w := w) a i Z Λ ▸ (w i).hull_le ..

end Target

theorem exists_section [Complete k] [IsRich k] (f : SitedFieldEmbedding S.const.lin k) {G : k.Sub Unit} {B : Ω.Sub Unit} (c : R.Countable) (g : On Rᶜ G) (b : On Rᶜ B) :
    ∃ H ≤ G, On Rᶜ H ∧ rk H = exc (Fun.const k G) (Fun.map f (S.toFun B)) ∧ exc (Fun.const k H) (Fun.map f (S.toFun B)) = rk H := by
  have o : old (Fun.const k).range (Fun.map f (S.toFun B)) :=
    S.rich.compatible_with_map (((Fun.map f).comp S.toFun).toPartialFieldEmb ⊤) le_top (fun _ _ X x => ⟨f (S.const.toLin X), trivial, by simp [S.toFun_const x]⟩) trivial
      (le_baseConstants_of_swaps S.swaps trivial)
  obtain ⟨_, ⟨H, -, rfl⟩, le, r, e⟩ := (Fun.const k).rich_range.exists_general (fun _ : Unit => o) ((Fun.const k).range_self G) (exc_nonneg ..)
    (excess_le_rk₂ _ (Fun.map f (S.toFun B)))
  obtain ⟨⟨T₁, l₁, c₁, g⟩, ⟨T₂, l₂, c₂, b⟩, T₃, c₃, h⟩ := And.intro (On.exists_countable g) (And.intro (On.exists_countable b) (exists_on H))
  obtain ⟨p, x, d⟩ := exists_perm_disjoint (c₁.union c₂) c₃ c (by sites)
  rw [Emb.rk_eq] at r
  refine ⟨perm p H, ?_, On.compl (On.image h p) d, by simpa, ?_⟩
  · rw [← On.fixed (On.inl g) x]; simpa using le
  · rw [← On.fixed (On.inr b) x]; simpa [r] using e ()

namespace Stages.Holds
variable [∀ i, (w i).IsMean] {𝒮 : Stages S f l L w} {τ : Target L P T} {X G J : k.Sub Unit} {A B : Ω.Sub Unit} {x : ∀ i, (L i).Sub Unit}

theorem intro {a} (p : 0 ≤ Λ) (r : 𝒮.const.Rep X x) (v : 𝒮.value.Rep A a) (o : ∀ x, On Tᶜ (a x)) (h : AtMost l (fun i => m - τ.hull w Λ a i (x i)) 0) :
    𝒮.Holds τ X A Λ m := fun y b r' le v' o' => ((h.add (𝒮.const.exc r r').atMost).add ((𝒮.value.tendsto_mean_excess v' v).const_mul Λ).atMost).mono fun i => by
  have : τ.hull w Λ a i (y i) ≤ τ.hull w Λ b i (y i) + Λ * w i fun z => exc (b ⟨i, z⟩) (a ⟨i, z⟩) :=
    (w i).hull_le_hull_add (fun J j => by grw [τ.mul_share, τ.mul_share, τ.share_le_share_add_rankModulo (by simpa using j.trans (le i)) o' o, mul_add]) (div_nonneg p (τ.pos i).le)
  have : τ.hull w Λ a i (x i) ≤ τ.hull w Λ a i (y i) + _ := (w i).hull_le_add_excess ..
  linarith

theorem mono (h : 𝒮.Holds τ X A Λ m) (le : m' ≤ m) : 𝒮.Holds τ X A Λ m' := fun x a r n v o => (h x a r n v o).mono fun _ => by linarith

variable [l.NeBot] [Complete k] [IsRich k]

theorem mul (h : 𝒮.Holds τ X A Λ m) (gen : 𝒮.Generic) (p : 0 ≤ Λ) (r₀ : 𝒮.const.Rep X x) (n : ∀ i, x i ≤ τ.N i) (c : R.Countable) (sub : T ⊆ R)
    (ox : On R X) (oa : On (R \ T) A) (og : On Rᶜ G) (ob : On Rᶜ B) (t : 𝒮.Takes τ J (A ⊔ B) δ) :
    m * exc (Fun.const k G) (Fun.map f (S.toFun B)) - Λ * δ ≤ exc (X ⊓ G) J := by
  obtain ⟨H, le, oh, e, e'⟩ := exists_section f c og ob
  obtain ⟨H', -, oh', i⟩ := (rich_top (Ω := k)).exists_isCompl_off auxiliaryOperator_top c oh
  grw [← e, ← le]
  obtain ⟨⟨T₁, l₁, c₁, oh⟩, ⟨T₂, l₂, c₂, oh'⟩, T₃, l₃, c₃, ob⟩ :=
    And.intro (On.exists_countable oh) (And.intro (On.exists_countable oh') (On.exists_countable ob))
  have c' := c₁.union (c₂.union c₃)
  obtain ⟨y, R₁, r, c₁, d₁, o₁⟩ := 𝒮.const.exists_off (X := X) c' (by sites)
  obtain ⟨a, R₂, v, q, c₂, d₂, o₂⟩ := 𝒮.value.exists_flat_off (X := A) (τ.countable.union c') (by sites)
  replace c' := τ.countable.union (c₁.union c₂)
  obtain ⟨g, R₃, rg, -, d₃, o₃⟩ := 𝒮.const.exists_off (X := H) c' (by sites)
  obtain ⟨g', R₄, rg', q', -, d₄, o₄⟩ := 𝒮.const.exists_flat_off (X := H') c' (by sites)
  obtain ⟨b, R₅, v', -, d₅, o₅⟩ := 𝒮.value.exists_off (X := B) c' (by sites)
  obtain ⟨Z, z, nz, s⟩ := t.out
  replace r := 𝒮.const.inf_of_le r r₀ n
  have rx := 𝒮.const.inf r rg
  have rk' := (𝒮.const.rk rg').const_sub 1
  have loss := tendsto_mean (((𝒮.const.rk rg).comp tendsto_fst_inMean).sub (gen rg v')) (((bdd_rk g).comp _).sub (bdd_excess_family _ b))
  have all := (((h _ a r (fun _ => inf_le_right) v fun x => by sites [o₂ x]).mul rk' fun _ => sub_nonneg.2 (rk_le_one _)).add
    (((s _ (𝒮.value.sup v v') fun x => by sites [o₂ x, o₅ x]).add loss.atMost).mul_const p)).add
    (((𝒮.const.exc rx z).add (𝒮.const.exc r (𝒮.const.sup rx (𝒮.const.inf r rg')))).sub (rk'.const_mul m)).atMost
  have sum := rk_add_of_isCompl i
  rw [← Indep.inf_sup (by sites) (by sites), i.sup_eq_top, inf_top_eq, excess_self₃, e', show 1 - rk H' = rk H by simp at sum; linarith] at all
  suffices _ by linarith [all.le (δ' := 0) this]
  intro i
  have h₁ : _ * τ.hull w Λ a i _ ≤ τ.hull w Λ a i _ + _ := mul_hull_le (w i) (X := y i ⊓ τ.N i) c' (by sites [o₁ i, τ.on i])
    (fun z => by sites [o₂ ⟨i, z⟩, τ.on_ker i z]) (On.compl (o₄ i) d₄) (q' i) (div_nonneg p (τ.pos i).le) (g i)
  have h₂ := τ.hull_le (w := w) a i (y i ⊓ τ.N i ⊓ g i) (Z i ⊓ g i) Λ
  have h₃ : τ.share w a i (Z i ⊓ g i) ≤ τ.share w (fun x => a x ⊔ b x) i (Z i ⊓ g i) * 1 + w i fun z => rk (g i) - exc (g i) (b ⟨i, z⟩) := by
    refine τ.share_le_of (.sub (.const _) (Bdd.exc (L := L i) _ _)) fun z => ?_
    have := o₂ ⟨i, z⟩; have := o₅ ⟨i, z⟩; have := o₃ i; have := τ.pos i
    have := rk_nonneg (b ⟨i, z⟩ ⊓ g i); have := sub_nonneg.2 (rk_le_one (a ⟨i, z⟩))
    grw [pow_unit, (τ.flat_ker i z).excess_sup_le_of_le (B := b ⟨i, z⟩) (G := g i) (τ.flat i) (τ.le i z) (τ.on_ker i z) (τ.on i) (q ⟨i, z⟩) (by sites) (by sites)
      (by sites) (by sites) (by sites) (inf_le_inf_right _ (by simpa using nz i)), τ.rank, ← rk_nonneg (a _), excess_eq_rank_sub_rank_inf₂ (g i), inf_comm (g i)]
    simp
  grw [h₃, τ.share_mono (inf_le_left (b := g i)), excess_inf_le₂, excess_eq_zero₂.2 inf_le_right] at h₂
  simp only [Function.comp]; linarith

end Stages.Holds

namespace Stages.Presents
variable [∀ i, (w i).IsMean] [l.NeBot] [Complete k] [IsRich k] {𝒮 : Stages S f l L w} {τ : Target L P T} {Y : Presented k S} (p : 𝒮.Presents τ Y)
  (gen : 𝒮.Generic) {A : Ω.Sub Unit} {U : k.Sub Unit}
include gen

theorem spansAt (h : 𝒮.Holds τ (Y.source ⊓ U) A (Y.unit * Λ) (Y.unit * m * (1 - rk A))) (pos : 0 ≤ Λ) (c : R.Countable) (d : Disjoint T R) (a : On R A)
    (u : On R U) : p.meaning.SpansAt R A U Λ m := by
  intro R' B G J δ d' b g t
  obtain ⟨⟨x, r, n⟩, y, -, r'⟩ := And.intro p.source (𝒮.const.exists_rep U)
  have o := Y.on_source
  rw [p.sites] at d' o
  linarith [h.mul (G := G) gen (mul_nonneg Y.pos.le pos) (𝒮.const.inf r r') (fun i => inf_le_of_left_le (n i)) (τ.countable.union c) (by sites) (by sites)
    (by sites) (by sites) (by sites) t.2]

theorem generates (h : ∀ ε > 0, ∃ᶠ z in atTop, ∃ s A, IsBox S z ε (S.prod s) ∧ On Tᶜ A ∧ sys ⊤ A = S.prod s ∧
    𝒮.Holds τ Y.source A (Y.unit * z ^ 2) (Y.unit * ((1 - ε) * z ^ 2) * (1 - rk A))) : p.meaning.Generates := by
  refine fun ε e => (h ε e).mono fun z ⟨s, A, b, o, e, h⟩ => ?_
  obtain ⟨R, d, c, o⟩ := On.exists_countable o
  have r : 0 < 1 - rk A := by simpa [← e, excess_of_ge₂] using (S.over_prod s).pos
  exact ⟨s, (1 - rk A)⁻¹, b, R, A, ⊤, c, by rw [p.sites]; sites, o, Class.top _, e, by simp [r.ne'],
    p.spansAt gen (by simpa) (sq_nonneg z) c (by sites) o (Class.top _)⟩

end Stages.Presents
end RankTwoForms.Descent
