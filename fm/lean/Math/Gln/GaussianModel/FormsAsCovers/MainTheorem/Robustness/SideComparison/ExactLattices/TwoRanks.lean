import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.TranslatedRank

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost)
open scoped ENNReal
open GaussianFoundations.Galois
open Middle (Legs)
open Diagonal (flatGroundFieldEmbedding)
open Robustness.Inner (Slight)
open scoped Grand.Volume NNReal
variable {P : Type} [Divisors P] {d : ℕ} {X X₁ : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n}
  [Consts (Legs 𝔠) X.self.Fn] {N k K : ℕ} {far : Bool} {E : Middle.Scene 𝔠 X N far} {H : (convex P).Convex} {c : Numbers} {T : ℚ} {𝓣 : Finset ℚ} {ε : ℝ}

section
variable {ι : Type} {𝒰 : Ultrafilter ι}

theorem deep_neg_iff {H : ι → (convex P).Convex} {t : ∀ i, Transport.Test (H i)} {D h a} : Transport.Deep X 𝒰 (-t) D h a ↔ Transport.Deep X 𝒰 t D h a := by
  simp only [Transport.Deep, Transport.HasNormBoundUpToThinness, Transport.Bounded, Transport.value, Pi.neg_apply, LinearMap.neg_apply, abs_neg]

theorem feeds_neg {C : ι → Inner.Cover X} {𝒵 δ x t t' h u u'} (f : Robustness.Whole.Data.Feeds 𝒰 C 𝒵 N K δ x t t' h u u') : Robustness.Whole.Data.Feeds 𝒰 C 𝒵 N K δ x (-t) (-t') h u u' :=
  ⟨f.1, ⟨fun _ l => deep_neg_iff.2 (f.own.1 l), f.own.2⟩, by simpa only [Fine.Ignores, deep_neg_iff] using f.ignores, ⟨fun _ l => deep_neg_iff.2 (f.moved.1 l), f.moved.2⟩,
    fun _ l => neg_sub' t t' ▸ deep_neg_iff.2 (f.steady l)⟩

theorem hasNorm_neg {t : Transport.Test H} {h b} (k : Diagonal.SheafComparison.HasNorm X t h b) : Diagonal.SheafComparison.HasNorm X (-t) h b := ⟨k.1, fun _ _ _ _ Q l => (abs_neg _).trans_le (k.2 Q l)⟩

theorem governs_neg {𝕋 : ι → Summit.Near.EvenSiteBaseChange X.self} {h : ι → Deg H} {am D t b σ τ} (g : Values.Governs (H := fun _ => H) (𝕋 := 𝕋) (h := h) N 𝒰 am D t b σ τ) :
    Values.Governs (H := fun _ => H) (𝕋 := 𝕋) N 𝒰 am D (-t) (N + b) τ σ := ⟨g.2, g.1, fun _ _ _ z f => by rw [add_comm]; exact g.cancel z f,
  fun M _ _ z f => (g.shape z f).mono fun i k p s => by
    rw [add_mul, show τ M - (-t) i p = σ M + τ M - (σ M - t i p) by simp only [Pi.neg_apply, LinearMap.neg_apply]; ring]
    exact (abs_sub ..).trans (add_le_add (g.cancel z f) (k s))⟩

variable (𝒰) in
structure IsShown (𝕋 : ι → Summit.Near.EvenSiteBaseChange X₁.self) {p : ι → Deg H} (am : ∀ i, IsAmple (X₁.self.all.rich H) (p i)) (𝒟 : ι → Set (P → ℝ))
    (σ : Bool → Values.Ground (fun _ => H) 𝕋 → ℝ) (k R r : ℕ) (θ ξ b s v : ℝ) (δ η : ℝ≥0) (bound : ℝ → ℝ≥0) (B : ∀ i, Join.Side X₁ H (𝕋 i).base.Cᵐᵒᵖ) : Prop where
  finite (i : ι) : (B i).G.IsFinite ∧ (B i).N ≤ (B i).G
  tame : ∀ᶠ i in 𝒰, (B i).IsTame (𝕋 i) (p i) (𝒟 i) k R r θ b δ η
  bounded (t : ℝ) : ∀ᶠ i in 𝒰, Rk ((B i).G.row (t • p i)) ⊥ ≤ bound t
  regular : ∀ᶠ i in 𝒰, (B i).IsRegular (𝕋 i) (am i) r ξ s η
  rank (o : Bool) : |σ o (fun i => (B i).G.sp (B i).N) - cond o v (-v)| ≤ η

theorem Turning.rank_eq {ρ} {C : Robustness.Whole.Charts X} (e : Turning X C.model H ρ) {𝕋 : ι → Summit.Near.EvenSiteBaseChange X.self} {V : ι → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module (𝕋 i).base.Cᵐᵒᵖ (V i)] {y : ∀ i, X.self.Fn →+* Module.End (𝕋 i).base.Cᵐᵒᵖ (V i)} {A R : ∀ i, Join.Lattice H (y i)} {p : ι → Deg H}
    {am : ∀ i, IsAmple (C.model.self.all.rich H) (p i)} {σ s} (rank : Ranks.IsRank 𝒰 (L := fun i => Values.stage (Values.slowCopier (𝕋 i) C) (am i) (Values.kind _ H ∅)) N σ)
    (fin : ∀ i, (A i).IsFinite) (size : ∀ᶠ i in 𝒰, ∀ t ∈ Finset.Icc 1 N, len (((A i).sp (R i)).obj (t • e.deg (p i))) ≤ s) :
    σ (fun i => (e.side (A i) (R i)).G.sp (e.side (A i) (R i)).N) = σ fun i => e.map.res ((A i).sp (R i)) := by
  choose f z using fun i => e.exists_same (R i) (fin i)
  exact eq_of_abs_sub_nonpos ((Fine.rank_close rank (fun _ => rfl) f (size.mono fun i k t m => ⟨z i _, (map_nsmul e.deg t (p i) ▸ k t m :)⟩)).trans_eq (by simp))
end

namespace Setting
variable (X) [NeZero d]

set_option maxHeartbeats 1600000 in
theorem exists_shown (N₁ r : ℕ) {R : ℕ} (R0 : 0 < R) : ∃ N₀ > 0, ∀ᶠ K : ℕ in atTop, ∃ (Λ' L : ℝ) (s : ℝ≥0), ∀ᶠ Λ : ℝ≥0 in atTop, ∀ {N far k c T 𝓣 ε H} {E : Middle.Scene 𝔠 X N far}
    {A : Setting E H c T k 𝓣 ε} {W j a x y u z b b' b'' ρ ξ v} {δ : ℝ≥0} {C : Robustness.Whole.Charts X} (e : Turning X C.model H ρ) {p : E.I × ℕ → Deg H} {am}
    {t : E.I × ℕ → Transport.Test H} {Y : E.I × ℕ → X.Over} {F : ∀ q, (Y q).Cx H}, letI 𝕋 q := Values.slowCopier (flatGroundFieldEmbedding (A.Y' q)) C; ∀ {σ : Bool → Values.Ground (fun _ => H) 𝕋 → ℝ},
    Values.IsTurn e.shift → (∃ x ≥ (1 : ℝ), H.1 ∘ ρ ≤ x • H.1) → A.IsReady W j K δ a x (e.deg <| p ·) u z → y ∈ Set.Icc 0 (δ / 6 : ℝ) →
    (∀ ξ, ∃ u', Robustness.Whole.Data.Feeds E.T.𝒰 (A.covers W j ξ) (fun q => {(z q).1}) N₀ K δ x t (ExactTestTheory.moved ρ <| t ·) (e.deg <| p ·) u u') →
    (∀ᶠ q in E.T.𝒰, Diagonal.SheafComparison.HasNorm X (t q) (A.g q).p b ∧ Diagonal.SheafComparison.HasNorm X (ExactTestTheory.moved ρ (t q)) (e.deg (p q)) b') →
    Values.Governs (H := fun _ => H) (𝕋 := 𝕋) (h := p) N₁ E.T.𝒰 am (fun q => {(z q).1}) t b'' (σ true) (σ false) →
    (∀ q g, In (c.range d) (A.g q).p g → Summit.Model.dim (A.M q j) g = (F q).obj.chi g) → Tendsto (fun q => t q (F q).obj.chi) E.T.𝒰 (𝓝 v) →
    (∀ᶠ q in E.T.𝒰, 0 ≤ (p q).1 ∧ (z q).1 ∘ ρ = z q) → Λ' * (1 + b) * c.η ≤ δ → ξ ∈ Set.Ioc 0 (δ : ℝ) → deepModuleThinness d (c.range d) c.ω c.s ξ ≤ δ →
    Slight E.T.𝒰 (A.covers W j A.still) (fun q => ξ • ((e.deg (p q)).1 - (W q).q.1) - x • (W q).e.1) →
    ∀ l ⦃θ⦄ ⦃δ' : ℝ≥0⦄, θ ∈ Set.Icc 0 16⁻¹ → ((1 + 64 * θ) ^ d - 1) * bound c d L (2 * (r + R : ℕ) + 2) ≤ δ' →
      IsShown E.T.𝒰 𝕋 am (fun q => {(z q).1}) σ l R r θ ξ (bound c d L (d + 2)) s v δ' (Λ * δ) (bound c d L · |>.toNNReal)
        fun q => (e.side (A.top (A.aim W u a y) q) (A.bot W j a (A.aim W u a y) q) :) := by
  obtain ⟨m, l₁, l₂⟩ := ((eventually_ge_atTop (N₁ + ((d + 2) * (d + 1 + 2) + (d + 1)))).and (eventually_ge_atTop (N₁ * (Hodge.flawCostConstant d (d + 1) + 1)))).exists
  refine (exists_rank (𝔠 := 𝔠) X m).imp fun N₀ => .imp_right fun rank => (rank.and (eventually_tame (𝔠 := 𝔠) X (r + R))).mono fun K ⟨⟨Λ₁, Λ', rank⟩, Λ₂, _, s, L, tame⟩ => ⟨Λ', L, s.toNNReal, ?_⟩
  filter_upwards [eventually_ge_atTop Λ₂, eventually_ge_atTop (Λ₁ + 1).toNNReal] with Λ le le'
  intro _ _ _ c _ _ _ H E A W j a x y u z b b' b'' ρ ξ v δ C e p am t Y F σ turn top h my feeds norm g same lim fixed tiny mξ thin under l θ δ' mθ jump
  replace tame := tame e am turn top (h.aimed my) mξ thin under
  replace le := mul_le_mul_left le δ
  have long : (r : ℝ) ≤ (r + R : ℕ) := Nat.cast_le.2 le_self_add
  have key {t b'' σ τ v} (feeds : ∀ ξ, ∃ u', Robustness.Whole.Data.Feeds E.T.𝒰 (A.covers W j ξ) (fun q => {(z q).1}) N₀ K δ x t (ExactTestTheory.moved ρ <| t ·) (e.deg <| p ·) u u')
      (norm : ∀ᶠ q in E.T.𝒰, Diagonal.SheafComparison.HasNorm X (t q) (A.g q).p b ∧ Diagonal.SheafComparison.HasNorm X (ExactTestTheory.moved ρ (t q)) (e.deg (p q)) b')
      (g : Values.Governs (H := fun _ => H) (𝕋 := fun q => Values.slowCopier (flatGroundFieldEmbedding (A.Y' q)) C) N₁ E.T.𝒰 am (fun q => {(z q).1}) t b'' σ τ)
      (lim : Tendsto (fun q => t q (F q).obj.chi) E.T.𝒰 (𝓝 v)) : letI B q := e.side (A.top (A.aim W u a y) q) (A.bot W j a (A.aim W u a y) q)
      |σ (fun q => (B q).G.sp (B q).N) - v| ≤ (Λ * δ : ℝ≥0) := by
    obtain ⟨near, s, size⟩ := rank (t := t) (t' := (ExactTestTheory.moved ρ <| t ·)) (b := b) (b' := b') h my feeds norm (g.res (𝕋 := (flatGroundFieldEmbedding <| A.Y' ·)) turn (fun _ => e.same)
      (fixed.mono fun q k => ⟨k.1, top, forall_eq.2 ⟨(h.mem q).2, k.2⟩⟩) l₁ l₂) same
    refine le_of_eq_of_le (congrArg (|· - v|) (e.rank_eq (𝕋 := (flatGroundFieldEmbedding <| A.Y' ·)) g.1 (fun _ => Part.isFinite _)
      (size.mono fun _ k t i => k t (Finset.Icc_subset_Icc_right (le_self_add.trans l₁) i)))) ((le_of_tendsto (lim.const_sub _).abs near).trans ?_)
    exact (add_le_add le_rfl tiny).trans ((add_one_mul ..).ge.trans (mul_le_mul_of_nonneg_right (Real.toNNReal_le_iff_le_coe.1 le') δ.2))
  refine ⟨fun q => ⟨fun _ => Part.isFinite (J := sectionSites) ((A.S q).frame.part.twist _) _, inf_le_left⟩,
    (tame.and (fixed.and h.eventually_small_translation)).mono fun q ⟨k, fix, slim⟩ => ?_, fun t => tame.mono fun _ k => k.1 t,
    tame.mono fun _ ⟨_, k, _⟩ => ⟨fun t i => (k.regularDefectLe t ⟨i.1, i.2.trans long⟩).trans le, fun t i => (k.len t ⟨i.1, le_add_right i.2⟩).trans (Real.le_coe_toNNReal s),
      fun _ _ lo i hi => (k.dense lo i (hi.trans (add_le_add long le_rfl))).imp (·.trans (ENNReal.coe_le_coe.2 le)) (·.trans (ENNReal.coe_le_coe.2 le))⟩,
    Bool.rec (key (t := -t) (fun ξ => (feeds ξ).imp fun _ => feeds_neg) (norm.mono fun _ k => ⟨hasNorm_neg k.1, hasNorm_neg k.2⟩) (governs_neg g) lim.neg) (key feeds norm g lim)⟩
  have k := k.2.2 (𝒟 := {(z q).1}) (l := l) ⟨R0, le_add_self⟩ mθ jump fun w i => Subtype.ext i ▸
    ⟨Subtype.ext fix.2, (h.mem q).1, (h.mem q).2, slim.1.mono (A.g q).cp (h.small.2.trans (by norm_num))⟩
  exact ⟨k.1, k.2, fun t i => k.jump t ⟨i.1, by linarith only [i.2, long]⟩, k.bed, k.dies.imp fun _ => .imp_right (.imp_right (·.trans (ENNReal.coe_le_coe.2 le)))⟩

end Setting
end FormsAsCovers.Summit.Robustness.Covers
