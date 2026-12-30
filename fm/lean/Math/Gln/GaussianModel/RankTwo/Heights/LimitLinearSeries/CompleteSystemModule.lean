import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.LatticeIntersection
import Gln.GaussianModel.RankTwo.Heights.Frames.LatticesAtLeg
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.PrimePowerLattice
import Gln.GaussianModel.RankTwo.Heights.Sections.Defs
import Gln.GaussianModel.RankTwo.Heights.Basic
import Gln.GaussianModel.RankTwo.Heights.MarkovInequality

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Limit FinModule
variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j)
  {α : Type} {B T U : Set Site} {N N' : E.Sub Unit} {A A' : (Fun E).Sub Unit} {c e f ε : ℝ} {u : MainLog} {v θ μ ρ Λ H : ℝ}

def Limit.kernels {K : Lin} [Tensor K] [ValuedField K] {P : Type} (X : Space K P) (V : α → Space K P) (l : ℝ) (b : Option α) : P → K.Mod Unit :=
  vanish X.lat (fun z => X.kernel z ⊔ (b.elim 1 V).kernel z) fun _ => l

theorem Limit.exists_room (cB : B.Countable) (cT : T.Countable) :
    ∃ W : Set Site, W.Countable ∧ Disjoint T W ∧ ∀ U : Set Site, U.Countable → ∃ g : Equiv.Perm Site, (∀ s ∈ B, g s = s) ∧ g '' U ⊆ B ∪ W := by
  obtain ⟨w, i, o⟩ := Site.exists_new ℕ (cB.union cT)
  refine ⟨_, Set.countable_range w, Set.disjoint_right.2 (by grind), fun U c => ?_⟩
  obtain ⟨f, k⟩ := Set.countable_iff_exists_injOn.1 c
  obtain ⟨h, e⟩ := Site.exists_extend c (i.comp_injOn k)
  obtain ⟨g, a, b⟩ := Site.exists_glue₂ (T := U \ B) cB (c.mono Set.sdiff_subset) 1 h Set.disjoint_sdiff_right (by simp only [Equiv.Perm.coe_one, Set.image_id, Set.disjoint_right]; grind)
  exact ⟨g, a, by simp only [Equiv.Perm.one_apply] at a; grind⟩

namespace Legs

@[simps] def family : Family E 𝓛.K where
  neutral := 𝓛.neutral
  rich := 𝓛.neutral_isRich
  all _ _ X _ := 𝓛.const_compatibility X
  emb := 𝓛.emb
  trivial u _ _ _ _ a b := by rw [𝓛.emb_neutral u a, 𝓛.emb_neutral u b, ← 𝓛.red_sup a b, Hom.map_sup]
  Costs c _ _ := 𝓛.BothSizesLeCost c
  mono := .mono
  of_neutral := .neutral
  inf := .inf
  map := .map
  comap := .comap

structure Copy (u : MainLog) (N : E.Sub Unit) (A : (Fun E).Sub Unit) (X : Space 𝓛.K 𝓛.Q.P) : Prop where
  valid : X.Valid
  source : X.source = 𝓛.emb u N
  values : 𝓛.Values u A X.kernel

namespace Copy
variable {𝓛} {X X' : Space 𝓛.K 𝓛.Q.P} (h : 𝓛.Copy u N A X)
include h

protected theorem mul (k : 𝓛.Copy u N' A' X') (d : Disjoint X.sites X'.sites) : 𝓛.Copy u (N ⊓ N') (A ⊔ A') (X * X') :=
  ⟨h.valid.mul k.valid d, by simp [h.source, k.source], h.values.sup k.values⟩

theorem reduces : 𝓛.Reduces u (sys (Fun.const E N) A) X.toSample₂ := by rw [Space.toSample₂, h.source]; exact h.values.reduces N
theorem holds : 𝓛.Holds u (sys (Fun.const E N) A) X := ⟨h.valid, h.reduces.isLattice⟩
theorem rank : X.rank = exc (Fun.const E N) A := by simpa using h.holds.rank_eq

end Copy

theorem exists_copy_of_reduces {Y} {r : ℝ} (h : 𝓛.Reduces u (sys (Fun.const E N) A) Y) (k : ∀ z, Y.rank z = r) (p : 0 < r) (c : U.Countable) (cB : B.Countable)
    (dB : Disjoint U B) (n : On B N) (a : On B A) : ∃ X, 𝓛.Copy u N A X ∧ Disjoint U X.sites ∧ B ⊆ X.sites ∧ X.toSample₂ = Y := by
  obtain ⟨_, b, rfl⟩ := Huge.reduces_iff.1 h
  have := b.hasLim
  obtain ⟨T, cT, o⟩ := this.out
  obtain ⟨g, f, d⟩ := exists_perm_disjoint cB cT c dB
  have e : perm g (𝓛.emb u N) = 𝓛.emb u N := On.fixed ((𝓛.emb u).on n) f
  have b' := On.fixed a f ▸ b.perm g
  have := b'.hasLim
  exact ⟨⟨B ∪ g '' T, _, _, r⟩, ⟨⟨cB.union (cT.image g), On.inl ((𝓛.emb u).on n), fun z => On.inr (On.image (o z) g), fun z => by change exc (𝓛.emb u N) (perm g _) = r; rw [← e]; simpa using k z, p⟩, rfl, b'⟩,
    dB.union_right d, by simp, (sample_eq_iff.2 ⟨g, e, by simp [e]⟩).symm⟩

theorem exists_copy (u) (h : (sys (Fun.const E N) A).Over (surface S j).const (surface S j).field) (c : U.Countable) (cB : B.Countable) (dB : Disjoint U B)
    (n : On B N) (a : On B A) : ∃ X, 𝓛.Copy u N A X ∧ Disjoint U X.sites ∧ B ⊆ X.sites :=
  let ⟨_, y, _, k⟩ := 𝓛.exists_holds u h Set.countable_empty
  (𝓛.exists_copy_of_reduces k (congrFun y.valid.rank_toSample) y.valid.rank_pos c cB dB n a).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

structure IsGauss (Z : Sys (Fun E)) (H d ε μ : ℝ) : Prop where
  pos : 0 < μ
  error : 0 < ε
  size (i) : 𝓛.HasSize i H Z
  balanced : 𝓛.Likely ε fun u => ∀ Y, 𝓛.Reduces u Z Y → Y.BalancedAt 𝓛.γ d ε μ

variable {𝓛} {Z : Sys (Fun E)}

theorem IsGauss.exists_sees (z : 𝓛.IsGauss Z H (θ * e) ε μ) (x : ∀ i, 𝓛.HasSize i H (sys (Fun.const E N) A))
    (hull : (Z * sys (Fun.const E N) A).hull (surface S j).const (μ / ε) ≤ (1 + ε) * μ) (oN : On B N) (oA : On B A) (lB : B ⊆ T) (cT : T.Countable)
    (p : 0 < θ) (e0 : 4 * ε ≤ e) (e1 : e ≤ 1 / 2) (big : 2 ≤ e * Λ) :
    ∃ (Q : Set Site) (G : _), Q.Countable ∧ Disjoint T Q ∧ 𝓛.family.IsBoundedRelationImage (Λ * exc (Fun.const E N) A * (18 * H / ε)) (B ∪ Q) G ∧
      𝓛.Likely ε fun u => ∀ X, 𝓛.Copy u N A X → Disjoint X.sites Q → Sees 𝓛.γ Q X Λ θ e (G u) := by
  obtain ⟨μ0, ε0, z, bal⟩ := z
  have e0' : 0 < e := by linarith
  obtain ⟨M, C, Q, cQ, dQ, oM, oC, rfl⟩ := (z 0).exists_off cT
  obtain ⟨nN, -, r0, -⟩ := Sizes.hasSize_sys.1 (x 0)
  obtain ⟨nM, -, ρ0, -⟩ := Sizes.hasSize_sys.1 (z 0)
  have eq : sys (Fun.const E N) A * sys (Fun.const E M) C = sys (Fun.const E (N ⊓ M)) (A ⊔ C) := by
    rw [Hom.map_inf]; exact sys_mul_of_disjoint (dQ.mono_left lB) ((Fun.const E).on oN) oA ((Fun.const E).on oM) oC
  have rank := congr(Sys.rank $eq)
  simp only [Sys.rank_mul, Sys.rank_sys] at rank
  obtain ⟨L, hL, R, -, m, oR, cR⟩ := Sizes.exists_minimiser (Λ := μ / ε / 2) (𝓛.neutral.inf nN nM) (fun i => (Sizes.hasSize_sys.1 (eq ▸ (x i).mul (z i))).2.2.2) (by positivity)
  rw [mul_comm, eq, Sys.hull_sys, ← rank, div_le_iff₀ (by positivity)] at hull
  replace hull := m.eq ▸ (show rawHull _ L _ _ ≤ _ by gcongr; exacts [m.nonneg, by linarith [hL.2]]).trans hull
  obtain ⟨W, cW, dW, room⟩ : ∃ W : Set Site, W.Countable ∧ Disjoint T W ∧ ∀ u, ∃ a, 𝓛.Copy u M C ⟨Q ∪ W, 𝓛.emb u M, a, exc (Fun.const E M) C⟩ := by
    obtain ⟨W, cW, dW, room⟩ := exists_room cQ cT
    refine ⟨W, cW, dW, fun u => ?_⟩
    obtain ⟨X, h, -⟩ := 𝓛.exists_copy u (z 0).isOver Set.countable_empty cQ (by simp) oM oC
    obtain ⟨g, f, l⟩ := room _ h.valid.countable
    have e : perm g (𝓛.emb u M) = 𝓛.emb u M := On.fixed ((𝓛.emb u).on oM) f
    exact ⟨_, ⟨cQ.union cW, On.inl ((𝓛.emb u).on oM), fun z => On.mono (On.image (h.valid.kernel_on z) g) l,
      fun z => by rw [← h.rank, ← h.valid.rank_eq z, h.source]; conv_lhs => rw [← e]; simp, ρ0⟩, rfl, On.fixed oC f ▸ h.values.perm g⟩
  have bal' := bal.mono fun u h a (k : 𝓛.Copy u M C ⟨Q ∪ W, 𝓛.emb u M, a, exc (Fun.const E M) C⟩) =>
    have := k.valid.hasLim; Samp.balancedAt_samp_iff_balanced.1 ((h _ k.reduces).mono le_rfl (show ε ≤ e by linarith))
  have H0 := (x 0).nonneg
  obtain ⟨Q', G, cQ', l, d, cheap, h⟩ := 𝓛.family.exists_sees (γ := 𝓛.γ) (Q := Q ∪ W) (μ := μ) (c := 9 * H / ε * exc (Fun.const E N) A) (ρ := exc (Fun.const E M) C) nN nM
    (fun i => (cR i).mono (le_of_eq (by rw [← rank]; ring))) oN (On.inl oM) (oR _ (by sites) (by sites)) lB (by sites) cT (cQ.union cW) p e0' e1 big (by positivity) (by positivity) r0 (by
      obtain ⟨u, -, h⟩ := bal'.exists (by linarith)
      obtain ⟨a, k⟩ := room u
      have := (h a k).trans (𝓛.γ.hullAt_le _ _ _ _ ⊥)
      simp [k.valid.mean_share (v := 𝓛.γ), Weight.shareAt] at this
      nlinarith [mul_pos μ0 ρ0])
  refine ⟨Q', G, cQ', d, cheap.mono (le_of_eq (by ring)), bal'.mono fun u b ⟨U, _, a, _⟩ k d => ?_⟩
  obtain rfl := k.source
  obtain rfl := k.rank
  obtain ⟨a', k'⟩ := room u
  have rρ := mul_pos r0 ρ0
  refine h u U a a' d ⟨k.valid, k'.valid, d.mono_right l, by positivity, μ0, b a' k', ?_, ?_⟩
  · change exc (𝓛.emb u N ⊓ 𝓛.emb u M) (𝓛.emb u R) ≤ _
    rw [← Hom.map_inf, Emb.excess_hom_eq]; dsimp only; nlinarith [mul_nonneg m.nonneg (exc_nonneg (Fun.const E R) (A ⊔ C)), mul_pos μ0 rρ, (Fun.const E).excess_hom_eq (N ⊓ M) R]
  · refine ((k.values.sup k'.values).share_emb Huge.γ_mem R).trans_le (le_of_mul_le_mul_left ?_ (show 0 < μ / ε / 2 by positivity))
    have : μ / ε / 2 * (4 * ε) = 2 * μ := by field_simp; ring
    dsimp only; grw [← e0]; rw [← mul_assoc, this]
    nlinarith [mul_le_mul_of_nonneg_right hL.1 (exc_nonneg (Fun.const E R) (A ⊔ C)), mul_pos μ0 rρ, exc_nonneg (Fun.const E (N ⊓ M)) (Fun.const E R)]

theorem _root_.RankTwoForms.Heights.Limit.exists_disjoint_family {p : Set Site → Prop} (cT : T.Countable) (h : ∀ U ⊇ T, U.Countable → ∃ Q : Set Site, Q.Countable ∧ Disjoint U Q ∧ p Q) (n : ℕ) :
    ∃ Q : Fin n → Set Site, (Pairwise fun j k => Disjoint (Q j) (Q k)) ∧ ∀ j, (Q j).Countable ∧ Disjoint T (Q j) ∧ p (Q j) := by
  induction n with
  | zero => exact ⟨Fin.elim0, (·.elim0), (·.elim0)⟩
  | succ n k =>
    obtain ⟨Q, d, k⟩ := k
    obtain ⟨W, c, e, h⟩ := h _ Set.subset_union_left (cT.union (Set.countable_iUnion fun j => (k j).1))
    simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left] at e
    exact ⟨Fin.cons W Q, pairwise_fin_succ_iff.2 ⟨e.2, fun j => (e.2 j).symm, d⟩, Fin.cases ⟨c, e.1, h⟩ k⟩

theorem Sections.exists_inverse {C} (h : 𝓛.Sections C) (t : θ ∈ Set.Ioc 0 1) (e0 : 0 < e) (e1 : e ≤ 1) (ε0 : 0 < ε) : ∃ P, 𝓛.family.IsBoundedRelationImage (4 * C) .univ P ∧
    𝓛.Likely (2 * ε) fun u => Nearly (θ * (5 * e)) (5 * e) (twist θ (P u)) (ball 0 : 𝓛.K.Mod Unit) ∧ Nearly (θ * (5 * e)) (5 * e) (ball 0) (twist θ (P u)) := by
  have p := t.1; have C0 := one_pos.trans_le h.one_le
  obtain ⟨_, Z, Γ, -, z, n, -, k⟩ := h.power (ε := ε * e * e / 2) Set.countable_empty p (by positivity)
  have r0 := sub_pos.2 z.rk_lt
  obtain ⟨P, c, h⟩ := 𝓛.family.exists_inverse (c := C) (z.costs.mono (by grw [t.2]; simp)) n z.rk_lt C0.le p e0
  have a := Likely.of_mean (η := ε) (t := θ * e * ((1 - rk Z) * e)) (fun _ => len_nonneg ..) (by positivity) (fun m u => (k.le m u).trans (by linarith [show 0 ≤ ε * (θ * e * ((1 - rk Z) * e)) by positivity]))
    (bdd_len_of_le (fun _ => lat_le_ball _) _ (WithinAll.const (ball_within_ball ..)).sup_right)
  have b := Likely.of_mean (η := ε) (t := θ * e * ((1 - rk Z) * e)) (fun _ => len_nonneg ..) (by positivity) (fun m u => (k.ge (θ := 2 * θ) (by positivity) m u).trans (by linarith))
    (bdd_len _ _ (WithinAll.const (ball_within_ball ..)).sup_right)
  refine ⟨P, c, ((a.and b).of_le (two_mul ε).ge).mono fun u k => h u (Nearly.of_len (by positivity) ?_) (Nearly.of_len_sup (by positivity) (by simp) ?_)⟩
  · rw [len_sup_of_le le_sup_right, sup_comm]; exact k.1
  · rw [len_sup_of_le (le_sup_of_le_left le_sup_right)]
    refine (len_mono_right (ball θ) (Z := 𝓛.embeddedLattice Z Γ u ⊔ ball (2 * θ)) (sup_le_sup (by simp only [embeddedLattice, family_emb, pow_unit]; order) ?_) ((ball_within_ball ..).trans_le le_sup_right)).trans k.2
    rw [Hom.map_sup, twist_ball]; exact le_sup_of_le_left (ball_le_ball (by nlinarith))

theorem Copy.measures {X V : Space 𝓛.K 𝓛.Q.P} {Q S₀ R G} (hX : 𝓛.Copy u N A X) (y : 𝓛.Copy u ⊤ A' V) (dV : Disjoint X.sites V.sites) (dQ : Disjoint U Q) (l : X.sites ∪ V.sites ⊆ U)
    (sees : ∀ X, 𝓛.Copy u N (A ⊔ A') X → Disjoint X.sites Q → Sees 𝓛.γ Q X Λ θ f G) (oS : ValuedField.Lies U S₀) (oR : On X.sites R) (wS : S₀ ≲ X.lat) (lR : R ≤ X.source)
    (sR : 𝓛.γ.share X.kernel R ≤ f * X.rank) (sS : 𝓛.γ.lenShare (X.vanish fun _ => θ) S₀ ≤ θ * f * (f * exc (Fun.const E N) (A ⊔ A'))) (p : 0 < θ) (fe : f ≤ e)
    (small : 26 * f * (Λ * exc (Fun.const E N) (A ⊔ A')) ≤ v * e * e) (ee : v * e * e ≤ v * e) :
    X.lat ≤ G ∧ Measures 𝓛.γ Q (vanish X.lat (fun z => X.kernel z ⊔ V.kernel z) fun _ => θ) Λ θ e v S₀ R G := by
  have copy : 𝓛.Copy u N (A ⊔ A') (X * V) := by simpa using hX.mul y dV
  have src := copy.source.trans hX.source.symm
  replace sees := sees _ copy (dQ.mono_left l)
  have this (z) : exc R (X.kernel z ⊔ V.kernel z) = exc R (X.kernel z) * V.rank := by
    rw [← y.valid.rank_eq z, ← excess_inf_sup_of_on_compl₂ oR (hX.valid.kernel_on z) (On.compl y.valid.source_on dV) (On.compl (y.valid.kernel_on z) dV)]; simp [y.source]
  rw [← copy.rank] at small sS
  replace sS := (𝓛.γ.lenShare_mono (B := vanish X.lat (fun z => X.kernel z ⊔ V.kernel z) fun _ => θ) (fun z => vanish_mono le_rfl (by simp) (by simp)) le_rfl).trans sS
  rw [Space.lat, ← src] at wS sS ⊢
  refine ⟨sees.le, sees.measures (ValuedField.Lies.compl oS dQ.symm) (On.compl (On.mono (On.inl oR) l) dQ.symm) wS (src ▸ lR) ?_ sS p fe small ee⟩
  simp only [Weight.share, Space.mul_kernel, this, Weight.mul_const, Space.mul_rank, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right sR y.valid.rank_pos.le

theorem IsGauss.exists_alike [Fintype α] {m n : ℕ} {D} {C : α → E.Sub Unit} {M : α → (Fun E).Sub Unit} {Λ : Option α → ℝ} {ε₀ x d C₀ : ℝ} (z : 𝓛.IsGauss Z H (θ * f) ε μ)
    (sec : 𝓛.Sections C₀) (mv : m * v = 1) (size : ∀ (b : Option α) i, 𝓛.HasSize i H (sys (Fun.const E N) (A ⊔ b.elim ⊥ M)))
    (hull : ∀ b : Option α, (Z * sys (Fun.const E N) (A ⊔ b.elim ⊥ M)).hull (surface S j).const (μ / ε) ≤ (1 + ε) * μ)
    (hD : 𝓛.family.IsBoundedRelationImage (v * c) Tᶜ D) (lD : ∀ u, D u ≤ sub (𝓛.emb u N)) (hC : ∀ i, 𝓛.BothSizesLeCost c (C i) ∧ On T (C i)) (oM : ∀ i, On T (M i))
    (oN : On U N) (oA : On U A) (dU : Disjoint T U) (cT : T.Countable) (cU : U.Countable) (t : θ ∈ Set.Ioc 0 1) (hd : d ∈ Set.Ioc 0 1) (x0 : 0 ≤ x) (n0 : 0 < n)
    (f0 : 4 * ε ≤ f) (fe : f ≤ e) (e1 : e ≤ 1 / 6) (big : ∀ b, 2 ≤ f * Λ b) (cost : ∀ b, Λ b * exc (Fun.const E N) A * (18 * H / ε) ≤ v * c) (cost' : 4 * C₀ ≤ c)
    (small : ∀ b, 26 * f * (Λ b * exc (Fun.const E N) A) ≤ v * e * e) (ε₁ : ε₀ ≤ θ * e * e)
    (ε₂ : ∀ b : Option α, v * ε₀ ≤ Λ none * (θ * f * (f * exc (Fun.const E N) (A ⊔ b.elim ⊥ M)))) :
    ∃ (Q : Set Site) (Φ : α → E.Sub (Unit ⊕ Unit)), Q.Countable ∧ Disjoint (T ∪ U) Q ∧ (∀ i, 𝓛.BothSizesLeCost (6 * n * c) (Φ i)) ∧
      𝓛.Likely ((Fintype.card (Option α) * n + 2) * ε) fun u => ∀ X (V : α → _) (W : Set Site), 𝓛.Copy u N A X → W.Countable → T ∪ X.sites ⊆ W → Disjoint W Q →
        (∀ i, 𝓛.Copy u ⊤ (M i) (V i) ∧ (V i).sites ⊆ W \ X.sites) → ∀ k l D₀ S₀ J R w,
        Sharp 𝓛.γ (kernels X V θ) (𝓛.emb u <| C ·) (Λ none) (Λ ∘ some) θ d ε₀ (θ * x) v (twist l X.lat) D₀ S₀ J → 0 < w →
        ValuedField.Lies (W \ T) D₀ → ValuedField.Lies (W \ T) S₀ → (∀ i, ValuedField.Lies W (J i)) → On (X.sites \ T) R → R ≤ X.source →
        𝓛.γ.share X.kernel R ≤ f * X.rank → Nearly (θ * e) (v * e) (twist k (D u)) (D₀ ⊔ sub R) → Nearly (θ * e) (v * e) D₀ (twist k (D u) ⊔ sub R) →
        Alike T (θ * ((842 * (n + 1) + 4 / d) * e + x + 2 / (1 + d) ^ n) * (v / w)) (presented θ (v / w) fun i => 𝓛.emb u (Option.elim i ⊥ Φ)) (moduleOf θ D₀ S₀ J w) := by
  have ε0 := z.error; have H0 := (z.size 0).nonneg; have p := t.1
  have f0' : 0 < f := by linarith
  have e0 := f0'.trans_le fe
  have Λ0 (b) : 0 < Λ b := pos_of_mul_pos_right (by linarith [big b]) f0'.le
  have v0 : 0 < v := pos_of_mul_pos_right (mv ▸ one_pos) m.cast_nonneg
  have le (b : Option α) : Λ b * exc (Fun.const E N) (A ⊔ b.elim ⊥ M) ≤ Λ b * exc (Fun.const E N) A := mul_le_mul_of_nonneg_left (excess_mono₃ le_rfl le_sup_left) (Λ0 b).le
  choose Q pair hQ using fun b : Option α => exists_disjoint_family (cT.union cU) (fun _ l c => (z.exists_sees (B := b.elim U fun _ => T ∪ U) (size b) (hull b) (b.rec oN fun _ => On.inr oN)
    (b.rec (Class.sup _ oA (Class.bot _)) fun i => Class.sup _ (On.inr oA) (On.inl (oM i))) (.trans (by cases b <;> simp) l) c p f0 (by linarith) (big b)).imp
      fun _ h => (exists_and_left.1 h).imp_right exists_and_left.1) n
  choose cQ dQ G hG sees using hQ
  obtain ⟨P, hP, inv⟩ := sec.exists_inverse t e0 (by linarith) ε0
  replace cost (b) := (mul_le_mul_of_nonneg_right (le b) (by positivity)).trans (cost b)
  obtain ⟨Φ, cΦ, h⟩ := 𝓛.family.exists_alike (e := 6 * e) (x := x + (2 * n + 2 + 4 / d) * e + 2 / (1 + d) ^ n) (H := fun i => G (some i)) mv cT t ⟨by positivity, by linarith⟩
    (by have := hd.1; positivity) hD ((hG none ⟨0, n0⟩).mono (cost _) (Set.union_subset dU.subset_compl_left ((dQ ..).mono_left le_sup_left).subset_compl_left))
    (fun i j => (hG _ j).mono (cost _) (by simp)) (hP.mono cost' le_rfl) hC
  refine ⟨⋃ b, ⋃ j, Q b j, Φ, by simpa using cQ, by simpa only [Set.disjoint_iUnion_right], cΦ, (((Likely.all fun b => Likely.all (sees b)).and inv).of_le (by simp only [Fintype.card_fin]; linarith)).mono
    fun u ⟨sees, inv⟩ X V W hX cW lW dW hV k l D₀ S₀ J R w s w0 oD oS oJ oR lR sR d₁ d₂ => ?_⟩
  simp only [Set.disjoint_iUnion_right] at dW
  have ⟨lT, lX⟩ := Set.union_subset_iff.1 lW
  replace hV (b : Option α) : 𝓛.Copy u ⊤ (b.elim ⊥ M) (b.elim 1 V) ∧ (b.elim 1 V).sites ⊆ W \ X.sites := b.rec ⟨⟨.one, by simp, .bot⟩, by simp⟩ hV
  have sS : Λ none * 𝓛.γ.lenShare (X.vanish fun _ => θ) S₀ ≤ v * ε₀ := by simpa [kernels] using s.flat.share
  have g (b j) := hX.measures (hV b).1 (Set.disjoint_sdiff_right.mono_right (hV b).2) (dW b j) (Set.union_subset lX ((hV b).2.trans Set.sdiff_subset)) (sees b j)
    (ValuedField.Lies.mono oS Set.sdiff_subset) (On.mono oR Set.sdiff_subset) ((s.le.trans s.le_frame).trans_within (twist_within ..)) lR sR
    (le_of_mul_le_mul_left (sS.trans (ε₂ b)) (Λ0 _)) p fe ((mul_le_mul_of_nonneg_left (le b) (by positivity)).trans (small b)) (by nlinarith [mul_pos v0 e0])
  refine (h u k _ _ ((s.mono ε₁ le_rfl v0.le).ready (g none ⟨0, n0⟩).2 (fun i j => (g (some i) j).2) d₁ d₂ ?_ (by simp) cW oD oS (On.mono oR (by gcongr))
    (fun i => (𝓛.emb u).on (On.mono (hC i).2 lT)) (fun b z => ValuedField.Lies.vanish (ValuedField.Lies.mono hX.valid.lies lX)
      (Class.sup _ (On.mono (hX.valid.kernel_on z) lX) (On.mono ((hV b).1.valid.kernel_on z) ((hV b).2.trans Set.sdiff_subset)))) oJ (dW ..) (fun _ _ => dW ..)
    (fun i j k n => ValuedField.Lies.compl ((hG _ k).lies u) (Set.disjoint_union_right.2 ⟨(dQ _ j).symm, pair _ n⟩)) p e0 (by linarith) v0 x0 hd.1 hd.2 (fun _ => Λ0 _) w)
      (inv.1.mono (by nlinarith)) (inv.2.mono (by nlinarith)) w0).mono (le_of_eq (by simp only [moduleOf_unit]; ring))
  rw [span_twist]; exact (span_le_iff.2 (lD u)).trans (by simpa [hX.source] using span.mono (g none ⟨0, n0⟩).1)

end Legs
end RankTwoForms.Heights
