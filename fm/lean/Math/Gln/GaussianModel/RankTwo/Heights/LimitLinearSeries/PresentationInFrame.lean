import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.StandardFrameChoice
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.MultiplierTransfer
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.PaddingApproximation

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Limit FinModule Complete Set

structure Limit.Errors (θ d e f η δ ℓ l ρ : ℝ) : Prop where
  depth : θ ∈ Ioc 0 (1 / 4)
  gap : d ∈ Ioc 0 (1 / 2)
  f_pos : 0 < f
  η_pos : 0 < η
  δ_pos : 0 < δ
  price : 4 ≤ l
  e_le : e ≤ 1 / 6
  f_le : f ≤ e
  f_small : 208 * f * l ≤ e * e
  η_le : 320 * η ≤ e * e
  η_small : 160 * η ≤ f * f * ρ
  δ_le : l * δ ≤ η
  ℓ_le : l * ℓ ≤ η * θ

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j} {α : Type} [Fintype α]
  {𝓢 : Component.Surface 𝓛.K 𝓛.Q.P} {𝓕 : Frames 𝓢} {T T' U : Set Site} {θ d e f η δ ℓ l ρ s μ g : ℝ} {Λ : Option α → ℝ} {V : α → Space 𝓛.K 𝓛.Q.P}

variable (𝓕) in
structure Limit.Steady (V : α → Space 𝓛.K 𝓛.Q.P) (Λ : Option α → ℝ) (θ d η g μ s : ℝ) (τ : Kind) (X : Frame 𝓛.K 𝓛.Q.P) (Y : 𝓛.K.Mod Unit) : Prop where
  hi : 𝓕.dim τ θ ≤ (μ + η) * s
  lo : (μ - η) * s ≤ 𝓕.dim (τ.raise (-(2 * θ))) θ
  flat : (μ - η) * s * θ ≤ X.hull 𝓢 (τ.k + θ) (3 * s) Y
  gap (i) : letI J (t) := (V i • X).rel 𝓢 (τ.k + θ) (t * Λ (some i)) ((V i).lat * Y); (V i • X).len (J (1 - d)) (J (1 + d)) ≤ g * θ * s

omit [Fintype α] in
theorem Limit.Steady.sharp {τ X D S₀ H Λ' v t} {V' : α → Space 𝓛.K 𝓛.Q.P} {C} (h : Steady 𝓕 V Λ θ d η g μ s τ X (D ⊓ twist (-θ) S₀)) (lat : 𝓕.Lattices τ θ H Λ' X D S₀)
    (err : Errors θ d e f η δ ℓ l ρ) (dT : Disjoint T X.sites) (near : ∀ i, Frames.Lattices.IsNear T δ 𝓢 (V i) (C i) (V' i).kernel) (hΛ : ∀ b, Λ b ∈ Ioc 0 (l * s))
    (Λ₀ : Λ none = 4 * s) (lΛ : l * s ≤ Λ') (hv : |v - μ * s| ≤ 3 * η * s) (v₁ : v ∈ Icc (s / 8) (4 * s)) (t0 : 0 ≤ t) (ht : |t - 1| ≤ 2 * ℓ) (large : 8 ≤ η * θ * s) :
    ∃ J : α → _, (∀ i, ValuedField.Lies (T ∪ X.sites) (J i)) ∧ Sharp 𝓢.g (kernels X.toSpace V' (τ.k + θ)) C (t * (Λ none * X.κ)) (fun i => t * (Λ (some i) * X.κ)) θ d
      (16 * (η * θ * s) / v) ((2 * (g * θ * s) + 56 * (η * θ * s) / d) / v) (v * (X.κ * X.rank)) X.lat D S₀ J ∧
      Alike T (68 * (η * θ * s)) (moduleOf θ D S₀ J (X.κ * X.rank)) (X.module 𝓢 V (τ.k + θ) Λ (D ⊓ twist (-θ) S₀)) := by
  obtain ⟨⟨θ0, θ₁⟩, hd, f0, η0, δ0, l₄, e₁, fe, -, ηe, -, lδ, lℓ⟩ := err
  have s0 : 0 < s := by linarith [(hΛ none).1]
  have v0 : 0 < v := by linarith [v₁.1]
  have η₁ : η ≤ 1 / 8 := by nlinarith
  have θs := mul_pos θ0 s0
  have u0 := lat.valid.unit_pos; have κ0 := lat.valid.κ_pos
  have ⟨a, b⟩ := abs_le.1 hv
  replace a := mul_le_mul_of_nonneg_left a θ0.le; replace b := mul_le_mul_of_nonneg_left b θ0.le
  obtain ⟨J, o, k, alike⟩ := lat.sharp (d := v) (x := 4 * (η * θ * s)) dT (by linarith [mul_le_mul_of_nonneg_left h.hi θ0.le]) θ0 (by linarith) hd
    (by grw [v₁.2, show δ ≤ η / 4 by nlinarith]; linarith [mul_le_mul_of_nonneg_right η₁ (mul_pos η0 θs).le]) near v0
    (fun b => ⟨(hΛ b).1, (hΛ b).2.trans lΛ, by grw [(hΛ b).2]; linarith [mul_le_mul_of_nonneg_right lδ θs.le]⟩) Λ₀ (by linarith [mul_le_mul_of_nonneg_left h.lo θ0.le])
    (by linarith [h.flat]) h.gap
  have q (x) : v * (X.κ * X.rank) * (x / v) = X.κ * X.rank * x := by field_simp
  have small (b) : |t - 1| * (Λ b * X.κ * X.rank) ≤ v * (X.κ * X.rank) * (4 * (η * θ * s) / v) := by
    rw [q, mul_assoc (Λ b)]; grw [(hΛ b).2, ht]; linarith [mul_le_mul_of_nonneg_right lℓ (mul_pos s0 u0).le, mul_pos u0 (mul_pos η0 θs)]
  refine ⟨J, o, (k.price lat.valid.toValid θ0.le t0 ⟨hd.1, by linarith [hd.2]⟩ (mul_pos (hΛ _).1 κ0) ?_ (small _) fun i => ⟨(mul_pos (hΛ _).1 κ0).le, small _⟩).mono
    (le_of_eq (by ring)) (le_of_eq (by ring)) (by positivity), alike.mono (by linarith)⟩
  rw [q, Λ₀]; linarith [mul_le_mul_of_nonneg_right η₁ (mul_pos θs u0).le, mul_le_mul_of_nonneg_right θ₁ (mul_pos s0 u0).le, mul_pos s0 u0]

theorem Limit.Errors.exists_rank {w} (err : Errors θ d e f η δ ℓ l ρ) (hμ : μ ∈ Icc (1 / 4) 2) (s0 : 0 < s) (w0 : 0 < w) (small : 2 * s * w ≤ η) :
    ∃ (m : ℕ) (v : ℝ), m * (v * w) = 1 ∧ v ∈ Icc (s / 8) (2 * s) ∧
      ∀ u : MainLog, ‖u‖ ≤ ℓ → |u.1.exp - 1| ≤ 2 * ℓ ∧ u.1.exp ∈ Icc (1 / 2) 2 ∧ |v * u.1.exp - μ * s| ≤ 3 * η * s ∧ v * u.1.exp ∈ Icc (s / 8) (4 * s) := by
  obtain ⟨⟨θ0, θ₁⟩, -, f0, η0, -, l₄, e₁, fe, -, ηe, -, -, lℓ⟩ := err
  have η₁ : η ≤ 1 / 100 := by nlinarith
  have μ0 : 0 < μ := by linarith [hμ.1]
  obtain ⟨m, a, b⟩ : ∃ m : ℕ, m * (μ * s * w) ∈ Icc 1 (1 + η) := ⟨⌈1 / (μ * s * w)⌉₊, (div_le_iff₀ (by positivity)).1 (Nat.le_ceil _), by
    grw [(Nat.ceil_lt_add_one (by positivity)).le]; rw [add_mul, div_mul_cancel₀ _ (by positivity), one_mul]; grw [hμ.2, small]⟩
  have m0 : (0 : ℝ) < m := pos_of_mul_pos_left (one_pos.trans_le a) (by positivity)
  obtain ⟨v, v0, e⟩ : ∃ v > 0, m * (v * w) = 1 := ⟨1 / (m * w), by positivity, by field_simp⟩
  have q : m * (μ * s * w) * v = μ * s := by linear_combination μ * s * e
  replace a := q ▸ mul_le_mul_of_nonneg_right a v0.le; replace b := q ▸ mul_le_mul_of_nonneg_right b v0.le
  have ⟨μ₁, μ₂⟩ := hμ.imp (mul_le_mul_of_nonneg_right · s0.le) (mul_le_mul_of_nonneg_right · s0.le)
  have v₂ : v ≤ 2 * s := by linarith
  have := mul_le_mul_of_nonneg_left v₂ η0.le; have := mul_le_mul_of_nonneg_right η₁ s0.le
  refine ⟨m, v, e, ⟨by linarith, v₂⟩, fun u h => ?_⟩
  have ℓη : ℓ ≤ η / 4 := by nlinarith [norm_nonneg u]
  replace h := (MainLog.norm_le_iff.1 h).1
  have x := (Real.abs_exp_sub_one_le (x := u.1) (by linarith)).trans (mul_le_mul_of_nonneg_left h zero_le_two)
  have ⟨x₁, x₂⟩ := abs_le.1 (x.trans (show _ ≤ η / 2 by linarith))
  have := mul_le_mul_of_nonneg_left x₁ v0.le; have := mul_le_mul_of_nonneg_left x₂ v0.le; have := mul_pos η0 s0
  exact ⟨x, ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

namespace Legs

set_option maxHeartbeats 1200000 in
theorem exists_presentation (hw : 𝓢.w = 𝓛.Q.w) (hg : 𝓢.g = 𝓛.γ) (hp : 𝓢.plane = 𝓛.Q.plane) (err : Errors θ d e f η δ ℓ l ρ) (σ : 𝓛.Section) {N B A Z} {n : ℕ}
    {C : α → E.Sub Unit} {M : α → (Fun E).Sub Unit} {C₀ H H' ε μ₀ μ₁ μ₂ κ ζ ξ c c₁ c₂ Λ' : ℝ} (sec : 𝓛.Sections C₀) (z : 𝓛.IsGauss Z H' (θ * f) ε μ₀)
    (p₁ : 𝓛.Presents (N ⊓ σ.g) (B ⊓ σ.g) A (exc (Fun.const E (N ⊓ σ.g)) A) κ μ₁ c₁ ζ)
    (p₂ : 𝓛.Presents (N ⊓ σ.N) (B ⊓ σ.N) (A ⊔ σ.A) (exc (Fun.const E (N ⊓ σ.N)) (A ⊔ σ.A)) κ μ₂ c₂ ζ) (nB : 𝓛.neutral B) (lB : B ≤ N)
    (cT : T.Countable) (cT' : T'.Countable) (cU : U.Countable) (dT : Disjoint T T') (dU : Disjoint (T' ∪ T) U) (oσ : On T' σ.N ∧ On T' σ.g ∧ On T' σ.A)
    (oN : On U N) (oB : On U B) (oA : On U A) (hC : ∀ i, 𝓛.BothSizesLeCost c (C i) ∧ On T (C i)) (oM : ∀ i, On T (M i))
    (hM : ∀ i, (sys ⊤ (M i)).Over (surface S j).const (surface S j).field) (hV : ∀ i, (V i).Valid ∧ (V i).sites ⊆ T)
    (near : ∀ i u, ‖u‖ ≤ ℓ → dist (V i).source (𝓛.emb u (C i)) ≤ δ ∧ ∀ a, 𝓛.Values u (M i) a → (𝓛.γ fun z => dist ((V i).source ⊓ (V i).kernel z) (a z)) ≤ δ)
    (pads : ∀ b : Option α, letI X := sys (Fun.const E N) A * sys (Fun.const E σ.g) ⊥ * sys ⊤ (b.elim ⊥ M)
      ρ ≤ (sys ⊤ (b.elim ⊥ M)).rank ∧ (∀ i, 𝓛.HasSize i H' X) ∧ (Z * X).hull (surface S j).const (μ₀ / ε) ≤ (1 + ε) * μ₀)
    (hΛ : ∀ b, Λ b ∈ Ioc 0 (l * s)) (Λ₀ : Λ none = 4 * s) (big : ∀ b, 2 ≤ f * Λ b) (hμ : μ ∈ Icc (1 / 4) 2) (n0 : 0 < n) (g0 : 0 ≤ g) (εf : 4 * ε ≤ f) (κ₁ : 1 ≤ κ)
    (large : 8 ≤ η * θ * s) (round : 2 * s ≤ η * (μ₁ - ζ)) (h₁ : μ₁ ∈ Icc 1 (Λ' / 2)) (h₂ : μ₂ ∈ Icc 1 (Λ' / 2)) (lΛ : 2 * (l * s) ≤ Λ') (hζ : ζ ∈ Ioc 0 ξ) (ξ₁ : ξ ≤ θ * e / 2) (ξf : 2 * ξ ≤ f)
    (ξ₂ : 2 * Λ' * H * ξ ≤ 1) (ξ₃ : 2 * ξ * H ^ 3 ≤ 1) (cost₁ : 8 * c₂ ≤ s * c) (cost₂ : 8 * l * (18 * H' / ε) ≤ c) (cost₃ : 4 * C₀ ≤ c) :
    ∃ Φ : α → E.Sub (Unit ⊕ Unit), (∀ i, 𝓛.BothSizesLeCost (6 * n * c) (Φ i)) ∧ 𝓛.Likely ((Fintype.card (Option α) * n + 2) * ε + (ζ + ζ)) fun u => ‖u‖ ≤ ℓ →
      ∀ 𝒳, 𝓛.Linked σ T' U N A 𝒳 u κ H ξ → ∃ X ∈ 𝒳, Disjoint T X.sites ∧ ∀ τ D S₀ t ζ', 𝓕.Lattices τ θ H Λ' X D S₀ → σ.HasExponent 𝓛.toHuge u (t - τ.m ·) ζ' →
        ζ' ∈ Icc 0 ξ → (∀ x, τ.m x ∈ Icc 0 H) → t ∈ Icc 1 H → τ.k + θ ∈ Icc 0 H → τ.a * τ.b ≤ Λ' → Steady 𝓕 V Λ θ d η g μ s τ X (D ⊓ twist (-θ) S₀) →
        Alike T (θ * s * (4 * ((842 * (n + 1) + 4 / d) * e + (16 * g + 832 * η / d) + 2 / (1 + d) ^ n) + 72 * η))
          (X.module 𝓢 V (τ.k + θ) Λ (D ⊓ twist (-θ) S₀)) (presented θ (μ * s) fun i => 𝓛.emb u (Option.elim i ⊥ Φ)) := by
  have ⟨⟨θ0, θ₁⟩, ⟨d0, d₁⟩, f0, η0, _, l₄, e₁, fe, fl, ηe, ηf, _, _⟩ := err
  have s0 : 0 < s := by linarith [(hΛ none).1]
  have κ0 := one_pos.trans_le κ₁; have e0 := f0.trans_le fe; have ε0 := z.error; have H0 := (z.size 0).nonneg; have ξ0 := hζ.1.trans_le hζ.2
  have c0 : 0 ≤ c := by linarith [sec.one_le]
  have Λ0 : 0 < Λ' := by linarith [h₁.1, h₁.2]
  have hd : d ∈ Ioc 0 1 := ⟨d0, by linarith⟩
  have ⟨dU₁, dU₂⟩ := disjoint_union_left.1 dU
  have oN' := (On (U ∪ T')).inf (On.inl oN) (On.inr oσ.2.1)
  have eg := sup_bot_eq A ▸ sys_const_mul dU₁.symm oN oA oσ.2.1 (Class.bot _)
  have ep (b : Option α) := sys_const_mul (dU₂.union_right dT).symm oN' (On.inl oA) (Class.top _) (A' := b.elim ⊥ M) (b.rec (Class.bot _) oM)
  simp only [inf_top_eq, Lax.map_top] at ep
  simp only [← eg, ← ep] at pads
  have rank : exc (Fun.const E (N ⊓ σ.N)) (A ⊔ σ.A) = exc (Fun.const E (N ⊓ σ.g)) A := by
    rw [← Sys.rank_sys, ← Sys.rank_sys, eg, sys_const_mul dU₁.symm oN oA oσ.1 oσ.2.2]; simp [σ.rank]
  have r0 : 0 < exc (Fun.const E (N ⊓ σ.g)) A := by simpa using ((pads none).2.1 0).isOver.pos
  replace ep (b) := congr(Sys.rank $(ep b))
  simp only [Sys.rank_mul, Sys.rank_sys (Fun.const E _)] at ep
  have small := p₁.le_hull.trans (rawHull_le (by have := h₁.1; positivity) (const_mem S j ⊥))
  rw [rank] at p₂
  generalize hr : exc (Fun.const E (N ⊓ σ.g)) A = r at *
  have κr := mul_pos κ0 r0
  obtain ⟨m, v, mv, ⟨v₁, v₂⟩, leg⟩ := err.exists_rank hμ s0 κr (by
    replace small : (μ₁ - ζ) * κ * r ≤ 1 := small.trans (by simpa [exc] using rk_le_one (Fun.const E (B ⊓ σ.g)))
    linarith [mul_le_mul_of_nonneg_right round κr.le, mul_le_mul_of_nonneg_left small η0.le])
  have v0 : 0 < v := by linarith
  obtain ⟨D, hD, lD, divide⟩ := exists_divisor σ p₁ p₂ nB lB hr rank cT (cU.union cT') (dU₂.union_right dT) (On.inl oB) (On.inr oσ.1) (On.inr oσ.2.1)
    (Class.sup _ (On.inl oA) (On.inr oσ.2.2)) κ0 h₁ h₂ hζ.1
  obtain ⟨Q, Φ, cQ, dQ, cΦ, core⟩ := z.exists_alike (Λ := (Λ · * κ)) (ε₀ := 320 * η * θ) (x := 16 * g + 832 * η / d) sec mv (pads · |>.2.1) (pads · |>.2.2)
    (hD.mono (c' := v * (κ * r) * c) (by grw [← v₁]; linarith [mul_le_mul_of_nonneg_right cost₁ κr.le]) le_rfl) lD hC oM oN' (On.inl oA) (dU₂.union_right dT) cT (cU.union cT')
    ⟨θ0, by linarith⟩ hd (by positivity) n0 εf fe e₁ (fun b => by grw [← κ₁]; exacts [by simpa using big b, (hΛ b).1.le])
    (fun b => by rw [hr]; grw [← v₁, (hΛ b).2]; linarith [mul_le_mul_of_nonneg_right cost₂ (mul_pos s0 κr).le]) cost₃
    (fun b => by rw [hr]; grw [← v₁, (hΛ b).2]; linarith [mul_le_mul_of_nonneg_right fl (mul_pos s0 κr).le]) (by linarith [mul_le_mul_of_nonneg_right ηe θ0.le])
    fun b => by rw [ep, Λ₀]; grw [v₂, ← (pads b).1]; linarith [mul_le_mul_of_nonneg_right ηf (mul_pos θ0 (mul_pos s0 κr)).le]
  refine ⟨Φ, cΦ, (core.and divide).mono fun u ⟨core, divide⟩ hu 𝒳 link => ?_⟩
  obtain ⟨t₁, ⟨t₂, t₃⟩, v₃, v₄⟩ := leg u hu
  have t0 := u.1.exp_pos
  choose V' hV' dV' _ using fun i => 𝓛.exists_copy (N := ⊤) (A := M i) u (by simpa using hM i) (cQ.union (cT'.union cU)) cT (by clear * - dQ dU dT; sites) (Class.top _) (oM i)
  obtain ⟨W, cW, dW, lT, lV⟩ : ∃ W : Set Site, W.Countable ∧ Disjoint (Q ∪ (T' ∪ U)) W ∧ T ⊆ W ∧ ∀ i, (V' i).sites ⊆ W :=
    ⟨T ∪ ⋃ i, (V' i).sites, cT.union (countable_iUnion fun i => (hV' i).valid.countable), .union_right (by clear * - dQ dU dT; sites) (disjoint_iUnion_right.2 dV'), by simp,
      fun i => subset_union_of_subset_right (subset_iUnion (fun i => (V' i).sites) i) _⟩
  obtain ⟨X, Y, X', G, k, R, x, y, dXY, lU, lY, dX', hG, rG, dG, mem, mult⟩ := link (W ∪ Q) (cW.union cQ) (by clear * - dQ dW; sites)
  have dW' := dX'.mono_left le_sup_left
  refine ⟨_, mem, dW'.mono_left lT, fun τ D₁ S₁ t ζ' lat ex hζ' hm ht hk ab steady => ?_⟩
  have H₁ := ht.1.trans ht.2
  have r0' := mult.valid.rank_pos
  have w0 : 0 < κ / u.1.exp * X'.rank := by positivity
  have oC (i) := (𝓛.emb u).on (On.mono (hC i).2 lT)
  obtain ⟨J, oJ, sharp, a₁⟩ := steady.sharp (V' := V') lat err dW' (fun i => ⟨(hV i).1, (hV i).2.trans lT, oC i, fun z => On.mono ((hV' i).valid.kernel_on z) (lV i), (near i u hu).1,
    hg ▸ (near i u hu).2 _ (hV' i).values⟩) hΛ Λ₀ (by linarith [mul_pos (four_pos.trans_le l₄) s0]) v₃ v₄ t0.le t₁ large
  have x' : 𝓛.Copy u (N ⊓ σ.g) A (X * .const Y.sites (𝓛.emb u σ.g)) := sup_bot_eq A ▸ x.mul ⟨(Space.isConst_const y.valid.countable ((𝓛.emb u).on (On.mono oσ.2.1 lY))
    (by simpa using σ.pos)).1, rfl, .bot⟩ dXY
  have rX : k * X'.rank = r := by rw [mult.rank_eq, Space.mul_rank, x'.rank, hr, mul_left_comm, rG, mul_one]
  have q (a) : u.1.exp * (a * (κ / u.1.exp)) = a * κ := by field_simp
  simp only [hg, q] at sharp
  have deep := lat.deep
  rw [hw, hp] at deep
  have κ₂ : κ / 2 ≤ κ / u.1.exp := by gcongr
  have κ₃ : κ / u.1.exp ≤ 2 * κ := by grw [← t₂]; linarith
  obtain ⟨W', D', S', J', cW', lW', dW'', oD', oS', oJ', deep, sharp, a₂⟩ := mult.sharp (Λ := (Λ · * κ)) x'.valid hG rG dG cW cQ dX' (dW.mono_left le_sup_left).symm
    (fun i => ⟨(hV' i).valid, by simp [(hV' i).source], lV i⟩) oC sharp deep (fun Y l => by
      have := mul_le_mul_of_nonneg_left ((lat.null Y l).trans (add_le_add (mul_le_mul_of_nonneg_right ab (mult.valid.share_nonneg _ _ Y l.within)) le_rfl)) w0.le
      rw [lat.valid.len_eq, mult.valid.lenShare_eq, ← hw]; exact this.trans_eq (by ring))
    lat.lies lat.lies' oJ (fun _ => hm _) hk (fun b => ⟨(mul_pos (hΛ b).1 κ0).le, by dsimp only; grw [(hΛ b).2, ← κ₂]; linarith [mul_le_mul_of_nonneg_right lΛ κ0.le]⟩) hd θ0
    (mul_pos (mul_pos v0 t0) w0) w0 ξ0.le (mul_le_mul_of_nonneg_right (by dsimp only; linarith [mul_le_mul_of_nonneg_right ξ₃ κ0.le]) r0'.le)
    (by dsimp only; linarith [mul_le_mul_of_nonneg_right ξ₂ w0.le])
  dsimp only at deep sharp a₂
  have kw : k * (κ / u.1.exp * X'.rank) = κ / u.1.exp * r := by rw [← rX]; ring
  have tiny {ζ} (l : ζ ∈ Icc 0 ξ) : Λ' * (κ / u.1.exp) * H * ζ ≤ κ := by have := l.1; grw [κ₃, l.2]; linarith [mul_le_mul_of_nonneg_right ξ₂ κ0.le]
  obtain ⟨R, lR, oR, sR, n₁, n₂⟩ := divide X Y x y dXY (On.mono oσ.2.1 lY) (On.mono oA lU) (d := θ * e / 2) ex (by simpa only [sub_sub_cancel] using hm) ht
    (by simpa only [sub_sub_cancel] using deep.mono (e := 8 * (κ * r)) (by rw [mul_left_comm, kw]; grw [κ₃]; linarith)) (twist_le_twist_iff.1 sharp.le_frame)
    (by simpa only [twist_within_iff, within_twist_iff] using sharp.within.trans_le sharp.le) ⟨hζ'.1, tiny hζ'⟩ ⟨hζ.2.trans ξ₁, by grw [θ₁, e₁]; norm_num⟩
    (by grw [← κ₂]; linarith) (tiny ⟨hζ.1.le, hζ.2⟩)
  have adjust {Y Z : 𝓛.K.Mod Unit} (h : Nearly (2 * (θ * e / 2)) (144 * (κ * r / (θ * e / 2))) Y Z) : Nearly (θ * e) (v * (κ * r) * e) (twist (-τ.k) Y) (twist (-τ.k) Z) :=
    (h.twist _).mono (by linarith) (by grw [← v₁]; field_simp; linarith [mul_le_mul_of_nonneg_right ηe (mul_pos θ0 s0).le])
  replace n₁ := adjust n₁; replace n₂ := adjust n₂
  rw [Hom.map_sup, twist_twist, twist_sub] at n₁ n₂
  rw [show k * (v * u.1.exp * (κ / u.1.exp * X'.rank)) = v * (κ * r) by rw [← rX]; field_simp,
    show 2 * (κ / u.1.exp * X'.rank) / (v * u.1.exp * (κ / u.1.exp * X'.rank)) = 2 / (v * u.1.exp) by field_simp] at sharp
  have dX := mult.sites_eq ▸ dW'
  rw [Space.mul_sites] at dX
  have a₃ := core _ V' W' x' cW' ((union_subset_union_left _ lT).trans lW') dW'' (fun i => ⟨hV' i, by have := lV i; clear * - this lW' dX; sites⟩) _ _ _ _ _ R (k * (κ / u.1.exp * X'.rank))
    (sharp.mono (by grw [← v₄.1]; field_simp; linarith) (by grw [← v₄.1]; field_simp; linarith) (by positivity)) (by rw [kw]; positivity)
    (lies_twist.2 (ValuedField.Lies.mono oD' (by gcongr))) (ValuedField.Lies.mono oS' (by gcongr)) oJ' (On.mono oR (by clear * - dX lT; sites)) lR
    (sR.trans (mul_le_mul_of_nonneg_right (by linarith [hζ.2]) x'.valid.rank_pos.le)) n₁ n₂
  rw [show v * (κ * r) / (k * (κ / u.1.exp * X'.rank)) = v * u.1.exp by rw [kw]; field_simp] at a₃
  refine ((((a₁.symm.trans a₂ cW).subset lT).trans a₃.symm cT).trans (alike_presented _ cT θ0.le (by positivity) (mul_pos (by linarith [hμ.1]) s0)) cT).mono ?_
  grw [v₃, v₄.2]; linarith

end Legs
end RankTwoForms.Heights
