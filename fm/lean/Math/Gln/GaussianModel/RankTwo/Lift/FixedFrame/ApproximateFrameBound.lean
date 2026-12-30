import Gln.GaussianModel.RankTwo.Lift.FixedFrame.ApproximateSolutionBound
import Gln.GaussianModel.RankTwo.Lift.FixedFrame.RelationsAndHulls

set_option maxHeartbeats 1000000
noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass ValuedField Set Heights

section
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝒦 : Kit K P} {N M B Q : Amb K P} {N' M' : Space K P} {X : K.Mod Unit} {R : Set Site}
  {a : Bool → ℝ} {I : Finset Bool} {θ θ₀ Θ c e e₀ Λ : ℝ}

structure Amb.Is (N : Amb K P) (N' : Space K P) : Prop where
  valid : N'.Valid
  sites : N.sites = N'.sites
  source : N.source = N'.lat
  kernel : N.kernel = N'.kernel
  rank : N.rank = N'.rank

namespace Amb.Is
variable (h : N.Is N')
include h

protected theorem mul (k : M.Is M') (d : Disjoint N'.sites M'.sites := by sites) : (N * M).Is (N' * M') :=
  ⟨h.1.mul k.1 d, by simp [h.2, k.2], by rw [Space.lat_mul h.1 k.1 d, mul_source, h.3, k.3], funext fun _ => by simp [h.4, k.4], by simp [h.5, k.5]⟩

theorem valid_of_deg_nonneg (d : ∀ i, 0 ≤ N.deg i) : N.Valid := by
  obtain ⟨v, a, b, c, e⟩ := h
  constructor <;> simp [a, b, c, e, d, v.1, v.lies, v.3, v.4, v.5]

theorem share (v θ X) : N.share v θ X = N'.part v θ X := by rw [Amb.share, h.3, h.4, h.5]; rfl

theorem bulk (v : Weight P) (θ Λ X) : v.lenHull Λ X (vanish N.source N.kernel fun _ => θ) / N.rank = N'.bulk v θ Λ X := by rw [h.3, h.4, h.5]; rfl

theorem bulk_le (f : 𝒦.Frame N) (s) (t : θ ∈ Icc 0 𝒦.H) (x : X ≤ N.source) (l : 0 ≤ Λ) :
    N'.bulk (𝒦.w.restrict s) θ Λ X ≤ 𝒦.unit N.gen * 𝒦.dim N θ X + Λ * 𝒦.η := by
  have z : 𝒦.zero N θ ≤ N'.lat := h.3 ▸ Kit.Data.zero_le t.1
  have := 𝒦.unit_pos N.gen
  have := h.1.rank_pos
  grw [h.1.bulk_le _ θ Λ (h.3 ▸ x) z, ← f.share_zero θ, h.share, Kit.Data.dim, Kit.Data.length, h.5, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity)]
  unfold Space.part Space.share
  grw [𝒦.w.lenShare_restrict_le s (N'.vanish fun _ => θ) (𝒦.zero N θ)]

end Amb.Is

theorem _root_.RankTwoForms.Heights.Space.IsConst.exists_isConst_ambient (q : N'.IsConst) : ∃ Q : Amb K P, Q.IsConst ∧ Q.Is N' :=
  ⟨.const N'.sites N'.lat, Amb.isConst_const q.1.1 q.1.lies (by simp) (by simpa [q.rk_source] using q.1.rank_pos), q.1, rfl, rfl,
    funext fun z => (q.kernel_bot z).symm, by simp [q.rk_source]⟩

structure Kit.Fine (𝒦 : Kit K P) (w : Weight P) (Λ Θ θ₀ e : ℝ) : Prop where
  w : 𝒦.w = w
  numbers : 0 < e ∧ e ≤ 1 ∧ 0 < θ₀ ∧ θ₀ ≤ 1 ∧ 1 ≤ Λ ∧ 99 * Λ ≤ Θ ∧ 99 * Θ ≤ 𝒦.H
  large : 999 * Λ ^ 3 ≤ e * θ₀ * Θ
  small : 𝒦.H ^ 5 * 𝒦.η ≤ e * θ₀

theorem Kit.Fine.mono {w Λ' e'} (f : 𝒦.Fine w Λ Θ θ₀ e) (l : Λ' ∈ Icc 1 Λ) (k : e' ∈ Icc e 1) : 𝒦.Fine w Λ' Θ θ₀ e' := by
  obtain ⟨⟨_, _, _, _, _, _, _⟩, ⟨_, l⟩, k, _⟩ := And.intro f.numbers (And.intro l k)
  have : 0 ≤ Θ := by linarith
  exact ⟨f.w, by grind, by grw [l, f.large, k], by grw [f.small, k]⟩

theorem Kit.Fine.tiny {w} (f : 𝒦.Fine w Λ Θ θ₀ e) (k : ℕ) (l : k ≤ 4 := by norm_num) : 99 * Λ * (𝒦.H ^ k * 𝒦.η) ≤ e * θ₀ := by
  obtain ⟨_, _, _, _, _, _, _⟩ := f.numbers
  have _ := 𝒦.H_pos
  have _ := 𝒦.η_pos
  grw [← f.small, 𝒦.error_mono l, show 99 * Λ ≤ 𝒦.H by linarith]
  linarith

namespace Kit.Data.HasExpectedMultiplicities
variable (h : 𝒦.HasExpectedMultiplicities Θ e₀ B Q R) (m : Q.IsMatrix B c) (n : 𝒦.Suits Θ N) (d : Disjoint N.sites (Q.sites ∪ R)) (t : θ ∈ Icc 0 Θ)
  (x : X ≤ (N * Q).source) (o : Lies Rᶜ X)
include h m n d t x o

theorem approx (l : ∀ i, N.deg i ≤ a i + e ∧ 1 ≤ a i ∧ a i + e ≤ Λ) (p : 0 ≤ e) : 𝒦.dim (N * Q) θ X ≤
    ∑ i, (a i - 1) * a (!i) * (N * Q).share (𝒦.page i) θ X + 2 * Λ * (N * B).share 𝒦.w θ X + 4 * Λ * e * θ + e₀ := by
  obtain ⟨_, _, _, _, -⟩ := m
  have := (n.1 true).late
  have y : X ≤ (N * B).source := x.trans (by amb)
  have k (i) : (N.deg i - 1) * N.deg (!i) * (N * Q).share (𝒦.page i) θ X ≤ (a i - 1) * a (!i) * (N * Q).share (𝒦.page i) θ X + 2 * Λ * e * θ := by
    obtain ⟨⟨_, _, _⟩, _, _, _⟩ := And.intro (l i) (l !i)
    have _ := (n.1 i).le_deg
    have _ := (n.1 !i).le_deg
    have : 0 ≤ Λ := by linarith
    have := (N * Q).share_nonneg (𝒦.page i) θ X
    grw [show (N.deg i - 1) * N.deg (!i) ≤ (a i - 1) * a (!i) + 2 * Λ * e by nlinarith, add_mul]
    gcongr
    exact (𝒦.proportion_part_le i (N * Q) θ X).trans ((N * Q).share_le_depth 𝒦.w θ X)
  have s := mul_le_mul_of_nonneg_right (show N.tot ≤ 2 * Λ by rw [N.tot_def]; linarith [l true, l false]) ((N * B).share_nonneg 𝒦.w θ X)
  have := h n d t x o
  rw [Fintype.sum_bool] at this ⊢
  linarith [k true, k false]

theorem bulk_le (i : (N * Q).Is N') (l : ∀ i, N.deg i ≤ a i + e ∧ 1 ≤ a i ∧ a i + 2 * e ≤ Λ) (p : e ∈ Icc 0 1) (s : N.size + 11 ≤ Θ) (b : Θ ≤ 𝒦.H)
    (r : R.Countable) (k : I = .univ ∨ I.card = 1 ∧ θ ∈ Icc 𝒦.H⁻¹ e) {μ} (u : 0 ≤ μ) : N'.bulk (𝒦.w.restrict {z | 𝒦.side z ∈ I}) θ μ X ≤
      𝒦.unit N.gen * (∑ i ∈ I, (a i - 1) * a (!i) * (N * Q).share (𝒦.page i) θ X + 2 * Λ * (N * B).share 𝒦.w θ X + 8 * Λ * e * θ + e₀ + Λ ^ 2 * 𝒦.η) +
        3 * μ * 𝒦.η := by
  have ⟨_, _, _, _, _⟩ := m
  have v := (n.1 true).late
  have _ := 𝒦.η_pos
  have _ := 𝒦.unit_pos N.gen
  have g : (N * Q).gen = N.gen := by degs
  obtain ⟨_, _⟩ := p
  obtain rfl | ⟨one, _, _⟩ := k
  · grw [i.bulk_le (𝒦 := 𝒦) (by amb) _ (by degs) x u, g, h.approx m n d t x o (a := a) (e := 2 * e) (Λ := Λ) (by grind) (by positivity)]
    gcongr _ * ?_ + ?_ * _ <;> linarith [show 0 ≤ Λ ^ 2 * 𝒦.η by positivity]
  obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 one
  obtain ⟨S, _, _⟩ := exists_lies X
  obtain ⟨D, E, s, _⟩ := 𝒦.exists_separator' θ (N.sites ∪ Q.sites ∪ S ∪ R) (by degs)
  have ⟨_, _, _, h₁, _, h₂, h₃, _⟩ := s
  have _ := h₂ k
  have _ := s.size
  have y : X ≤ (N * B).source := x.trans (by amb)
  have z := h.approx m ((Suits.mk n.1 n.2 le_rfl).mul s.plain s.gen (by degs)) (by sites) t (X := X * E k) (by rw [mul_right_comm]; amb) (by sites) (a := a)
    (e := 2 * e) (Λ := Λ) (fun i => by rw [Amb.mul_deg, h₁]; grind) (by positivity)
  have w (i) : (a i - 1) * a (!i) ∈ Icc 0 (Λ ^ 2) := by constructor <;> nlinarith [l i, l !i]
  rw [mul_right_comm N D, mul_right_comm N D, show (.univ : Finset Bool) = {k, !k} by cases k <;> decide, Finset.sum_pair (by simp)] at z
  rw [show 𝒦.w.restrict {z | 𝒦.side z ∈ ({k} : Finset Bool)} = 𝒦.page k by simp [page]]
  grw [← i.bulk, s.hull_le (i := k) (N := N * Q) (S := N.sites ∪ Q.sites ∪ S) (by amb) (by amb) (by degs) x (by amb) (by sites) (by sites) (by sites) u, g]
  gcongr
  rw [Finset.sum_singleton]
  linarith [mul_le_mul_of_nonneg_left ((N * Q).share_mul_le_left (𝒦.page k) D θ X (E k)) (w k).1,
    mul_le_mul_of_nonneg_left (((N * Q).share_mul_le_right (𝒦.page !k) D θ X (E k)).trans (h₃ k)) (w !k).1, mul_le_mul_of_nonneg_right (w !k).2 𝒦.η_pos.le,
    mul_le_mul_of_nonneg_left ((N * B).share_mul_le_left 𝒦.w D θ X (E k)) (show 0 ≤ Λ by linarith [l k])]

end Kit.Data.HasExpectedMultiplicities

theorem _root_.RankTwoForms.Heights.Space.Valid.part_le_restrict {w : Weight P} {s t u : Set P} (n : N'.Valid) (x : X ≤ N'.lat) (p : 0 ≤ θ) (l : s ⊆ t ∪ u)
    (h : w.prob u ≤ e) : N'.part (w.restrict s) θ X ≤ N'.part (w.restrict t) θ X + e * θ := by
  have k := n.share_le (w.restrict (u \ t)) x fun _ => p
  have := n.rank_pos
  grw [Weight.const, w.mass_restrict, sdiff_subset, h] at k
  grw [← k, Space.part, Space.part, Space.share, Space.share, Space.share, ← add_div]
  gcongr
  have := w.restrict_le_restrict (l.trans union_sdiff_self.ge)
  rw [w.restrict_union disjoint_sdiff_right] at this
  exact this _ (bdd_len X (N'.vanish fun _ => θ)) fun z => len_nonneg _ _

end

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j} {𝒦 : Kit ℋ.K ℋ.Q.P}
  {F Q B : Space ℋ.K ℋ.Q.P} {Q' B' : Amb ℋ.K ℋ.Q.P} {X : ℋ.K.Mod Unit} {R : Set Site} {a : Bool → ℝ} {I : Finset Bool} {g : ℕ} {θ θ₀ Θ c e κ Λ : ℝ}

def Kit.Linked (𝒦 : Kit ℋ.K ℋ.Q.P) (θ₀ e : ℝ) (g : ℕ) (κ : ℝ) (a : Bool → ℝ) (F : Space ℋ.K ℋ.Q.P) : Prop := ∀ T : Set Site, T.Countable →
  ∀ c : Bool → ℝ, (∀ i, c i ∈ Icc 0 (a i)) → ∃ (G N' : Space _ _) (N : Amb _ _), G.IsConst ∧ Disjoint (T ∪ F.sites) G.sites ∧ N.Is N' ∧ N.gen = g ∧
    N.count ≤ 9 ∧ (∀ i, |N.deg i - a i| ≤ e ∧ 𝒦.Splits N i (c i)) ∧ ∀ θ ≥ θ₀, ℋ.Akin (F * G) N' θ e κ

theorem Kit.Linked.mono {e'} (h : 𝒦.Linked θ₀ e g κ a F) (l : e ≤ e') (p : 0 ≤ κ) : 𝒦.Linked θ₀ e' g κ a F := fun T t c r => by
  obtain ⟨G, N', N, γ, d, i, g, n, s, h⟩ := h T t c r
  refine ⟨G, N', N, γ, d, i, g, n, fun i => ⟨(s i).1.trans l, (s i).2⟩, fun θ t => ?_⟩
  obtain ⟨R, H, η, ⟨_, _⟩, k, m⟩ := h θ t
  exact ⟨R, H, η, ⟨‹_›, ‹_›⟩, by grw [k, l], m.mono le_rfl (by gcongr)⟩

theorem Kit.Linked.bulk_le (h : 𝒦.Linked θ₀ e g κ a F) (f : 𝒦.Fine ℋ.Q.w Λ Θ θ₀ e) (r : 𝒦.HasExpectedMultiplicities Θ (e * θ₀) B' Q' R) (m : Q'.IsMatrix B' c) (b : B'.Is B)
    (q' : Q'.Is Q) (q : Q.IsConst) (v : F.Valid) (cR : R.Countable) (d : Disjoint F.sites (Q.sites ∪ R)) (d' : Disjoint Q.sites R)
    (l : ∀ i, a i ∈ Icc 2 (Λ - 2)) (n : g ∈ Icc 3 4) (u : 𝒦.unit g ≤ κ) {σ : ℋ.Q.P → Bool} (s : ℋ.Q.w.prob {z | σ z ≠ 𝒦.side z} ≤ e) (t : θ ∈ Icc θ₀ Θ)
    (k : I = .univ ∨ I.card = 1 ∧ θ ≤ e) (x : X ≤ (F * Q).lat) (o : Lies Rᶜ X) (z : (F * B).part ℋ.Q.w θ X ≤ 9 * (e * θ)) :
    (F * Q).bulk (ℋ.Q.w.restrict {z | σ z ∈ I}) θ (Λ * κ) X ≤
      κ * (∑ i ∈ I, (a i - 1) * a (!i) * (F * Q).part (ℋ.Q.w.restrict {z | σ z = i}) θ X + 50 * Λ ^ 2 * (e * θ)) := by
  obtain ⟨⟨_, _, _, _, _, _, _⟩, t₁, t₂⟩ := And.intro f.numbers t
  have p : 0 < θ := by linarith
  have _ := (𝒦.unit_pos g).trans_le u
  obtain ⟨T, cT, _⟩ := exists_lies X
  obtain ⟨G, N', N, γ, _, i, rfl, _, w, h⟩ := h (Q.sites ∪ R ∪ T) (by valid) 1 fun i => ⟨zero_le_one, by dsimp; linarith [(l i).1]⟩
  replace h := h θ t₁
  obtain ⟨-, _, _⟩ := h.facts
  have _ := And.intro m.subset (And.intro b.2 (And.intro q'.2 i.2))
  have _ := b.1
  have x' := x.trans (F.lat_mono (M := B) (by simpa [q'.3, b.3] using span.mono m.le))
  obtain ⟨Y, y, -, o', h₁, h₂⟩ := h.transfer q (X := X ⊓ sub G.source) (by rw [mul_right_comm]; exact Space.inf_le_lat x G)
  have j := i.mul q'
  have h₃ := r.bulk_le m (N := N) (θ := θ) (X := Y) (a := a) (e := e) (Λ := Λ) (I := I) (μ := Λ * κ)
    ⟨fun i => (w i).2, n, by rw [N.size_eq, N.tot_def]; have : (N.count : ℝ) ≤ 9 := mod_cast ‹_›; grind [w true, w false, l true, l false]⟩
    (by sites) ⟨p.le, t₂⟩ (j.3 ▸ y) (by sites [o' Rᶜ (by sites)]) j (fun i => by grind [w i, l i]) ⟨by positivity, ‹_›⟩
    (by rw [N.size_eq, N.tot_def]; have : (N.count : ℝ) ≤ 9 := mod_cast ‹_›; grind [w true, w false, l true, l false]) (by linarith) cR
    (k.imp_right (.imp_right fun k => ⟨(inv_le_iff_one_le_mul₀ 𝒦.H_pos).2 (by
      have := f.large
      grw [‹e ≤ 1›, t₁, show Θ ≤ 𝒦.H by linarith, ← ‹1 ≤ Λ›] at this <;> linarith), k⟩)) (by positivity)
  replace h₁ := h₁ {z | 𝒦.side z ∈ I} (Λ * κ) (by positivity)
  rw [mul_right_comm, (v.mul q.1 (by sites)).bulk_inf γ _ _ _ x] at h₁
  have h₄ := h₂ univ B b.1 (by sites) (by simpa [q'.3, b.3] using span.mono m.le)
  grw [mul_right_comm F, Space.part_inf _ G _ _ x', Weight.restrict_univ, z] at h₄
  have h₅ (i) : (a i - 1) * a (!i) * (N * Q').share (𝒦.page i) θ Y ≤
      (a i - 1) * a (!i) * (F * Q).part (ℋ.Q.w.restrict {z | σ z = i}) θ X + Λ ^ 2 * (2 * (e * θ)) := by
    have ⟨_, _⟩ : (a i - 1) * a (!i) ∈ Icc 0 (Λ ^ 2) := by constructor <;> nlinarith [(l i).1, (l i).2, (l !i).1, (l !i).2]
    grw [j.share, Kit.Data.page, f.w, h₂ _ Q q.1 (by sites) le_rfl, mul_right_comm F, Space.part_inf _ G _ _ x,
      (v.mul q.1 (by sites)).part_le_restrict x p.le (t := {z | σ z = i}) (by intro; grind) s, add_assoc, ← two_mul, mul_add]
    gcongr
  have h₆ : (F * Q).bulk (ℋ.Q.w.restrict {z | σ z ∈ I}) θ (Λ * κ) X - Λ * κ * (e * θ) ≤ (F * Q).bulk (ℋ.Q.w.restrict {z | 𝒦.side z ∈ I}) θ (Λ * κ) X := by
    have v := v.mul q.1 (by sites)
    refine v.le_bulk fun J i _ => ?_
    grw [v.bulk_le _ θ (Λ * κ) x (i.trans x), v.part_le_restrict (i.trans x) p.le (t := {z | 𝒦.side z ∈ I}) (by intro; grind) s]
    linarith
  have η : 𝒦.η ≤ e * θ := by grw [← t₁, ← f.small, ← 𝒦.η_le]
  have _ := 𝒦.unit_pos N.gen
  have _ : 0 ≤ ∑ i ∈ I, (a i - 1) * a (!i) * (F * Q).part (ℋ.Q.w.restrict {z | σ z = i}) θ X := Finset.sum_nonneg fun i _ =>
    mul_nonneg (by nlinarith [(l i).1, (l !i).1]) ((v.mul q.1 (by sites)).share_nonneg _ (fun _ => θ) X)
  grw [f.w, (i.mul b).share, h₄, Finset.sum_le_sum fun i _ => h₅ i, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, I.card_le_univ, η, t₁, u] at h₃
  have _ : 0 ≤ κ * (e * θ) := by positivity
  have _ : Λ ≤ Λ ^ 2 := by nlinarith
  norm_num only [Fintype.card_bool] at h₃
  linarith [mul_le_mul_of_nonneg_left ‹1 ≤ Λ› ‹0 ≤ κ * (e * θ)›, mul_le_mul_of_nonneg_left ‹Λ ≤ Λ ^ 2› ‹0 ≤ κ * (e * θ)›]

end RankTwoForms.Lift
