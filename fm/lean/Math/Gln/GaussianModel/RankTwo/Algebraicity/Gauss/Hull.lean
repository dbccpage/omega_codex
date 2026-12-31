import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.HullAsTestLimit
import Gln.GaussianModel.RankTwo.BaseChange.Values.Defs
import Gln.GaussianModel.MaassForms.Variety.Hull.SourceKernel

noncomputable section
namespace RankTwoForms.Algebraicity₂.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Finset
open scoped BigOperators

variable {k : Lin} [Tensor k] [Complete k] {ι κ α : Type} [Finite ι] [Finite κ] [Fintype α] [Nonempty α] {Λ δ ε : ℝ}

def monotoneHull (Λ : ℝ) (N : k.Sub ι) (A : (Fun k).Sub ι) : ℝ := rawHull (Fun.const k).range Λ (Fun.const k N) A + Λ * rk A

def Spans (δ : ℝ) (A : (Fun k).Sub ι) (v : α → k.Sub ι) : Prop := ∀ C, |(𝔼 a, rk (C ⊔ v a)) - rk (Fun.const k C ⊔ A)| ≤ δ

omit [Complete k] in
theorem rk_sup_map (C : k.Sub ι) (X : k.Sub κ) (g : Mat κ ι) : rk (C ⊔ X.map g) = rk C + rk X - rk (X ⊓ C.comap g) := by
  have := excess_map_mat g X C
  rw [exc, excess_eq_rank_sub_rank_inf₂, sup_comm] at this; linarith

omit [Complete k] in
theorem _root_.RankTwoForms.Fun.Samples.spans {R : (Fun k).Sub κ} {v : α → k.Sub κ} (h : Fun.Samples δ R v) {K : Lin} [Tensor K] (σ : SitedFieldEmbedding k K) (b) (g : Mat κ ι) :
    Spans (2 * δ) ((Fun.const K b ⊓ Fun.map σ R).map g) fun a => (b ⊓ σ (v a)).map g := fun C => by
  have p := abs_le.1 (h σ b)
  have q := abs_le.1 (h σ (b ⊓ C.comap g))
  rw [Hom.map_inf, Hom.map_comap] at q
  simp only [rk_sup_map, Emb.rk_eq, expect_sub_distrib, expect_add_distrib, Fintype.expect_const, inf_right_comm _ _ (Lin.Sub.comap g _), abs_le]
  constructor <;> linarith [p.1, p.2, q.1, q.2]

theorem Spans.abs_meanHull {A : (Fun k).Sub ι} {v : α → k.Sub ι} (h : Spans δ A v) (l : 0 ≤ Λ) (N) :
    |meanHull Λ N v + Λ * (𝔼 a, rk (v a)) - monotoneHull Λ N A| ≤ Λ * δ := by
  have e (K) : 𝔼 a, exc K (v a) = (𝔼 a, rk (K ⊔ v a)) - 𝔼 a, rk (v a) := expect_sub_distrib ..
  have p : monotoneHull Λ N A - Λ * δ - Λ * (𝔼 a, rk (v a)) ≤ meanHull Λ N v := le_meanHull fun K _ => by
    have := rawHull_le (k := (Fun.const k).range) (N := Fun.const k N) (A := A) l (SitedFieldEmbedding.range_self _ K)
    rw [Emb.excess_hom_eq, exc.eq_1 _ A] at this
    rw [e, monotoneHull]; linear_combination this + Λ * (abs_le.1 (h K)).1
  have q : meanHull Λ N v + Λ * (𝔼 a, rk (v a)) - Λ * δ - Λ * rk A ≤ rawHull (Fun.const k).range Λ (Fun.const k N) A := by
    refine le_unnormalisedHull_of_le (SitedFieldEmbedding.range_self _ N) l fun K k c => ?_
    obtain ⟨K, rfl⟩ := (SitedFieldEmbedding.range_apply _).1 k
    have := meanHull_le v l ((Emb.le_iff _).1 c)
    rw [e] at this
    rw [Emb.excess_hom_eq, exc.eq_1 _ A]; linear_combination this + Λ * (abs_le.1 (h K)).2
  rw [abs_le]; unfold monotoneHull at *; constructor <;> linarith

variable (α) in
theorem exists_test (N : k.Sub ι) (o : 1 ≤ Λ) (e : 0 < ε) : ∃ (β : Type) (_ : Fintype β) (j : β → α) (Z : _) (c : ℝ), 0 ≤ c ∧ c * Fintype.card β ≤ Λ ∧
    Z ≤ N.right β ∧ (∀ S, On S N → On S Z) ∧ ∀ {K : Lin} [Tensor K] [Complete K] (σ : SitedFieldEmbedding k K) {δ A v}, Spans δ A v →
      |c * rk (σ Z ⊔ .pi fun i => v (j i)) - monotoneHull Λ (σ N) A| ≤ ε + Λ * δ := by
  classical
  obtain ⟨θ, t, small⟩ := exists_pos_mul_lt e (2 * Nat.card ι)
  obtain ⟨n, m, D, _, _, X, x, m0, lo, hi, h⟩ := exists_poly (α := α) ι o t
  let r : (Fin n → α) × Fin n × D × ι ≃ ((Fin n → α) × Fin n × D) × ι := ⟨fun p => ((p.1, p.2.1, p.2.2.1), p.2.2.2), fun p => (p.1.1, p.1.2.1, p.1.2.2, p.2), fun _ => rfl, fun _ => rfl⟩
  have l : 0 ≤ Λ := by linarith
  rw [← div_le_iff₀ (by positivity)] at lo
  rw [← le_div_iff₀ (by positivity)] at hi
  refine ⟨_, inferInstance, fun p => p.1 p.2.1, ((poly X (N.right D) m).right _).reindex r, (Fintype.card (Fin n → α) * m * Fintype.card D : ℝ)⁻¹, by positivity,
    lo.trans_eq' (by simp only [Fintype.card_prod, Nat.cast_mul, Fintype.card_fin]; field_simp), fun p u => mem_right.2 fun i => ?_,
    fun S s => Class.reindex _ (Class.right _ (poly_mem (Class.right _ s))), fun {K} _ _ σ δ A v s => ?_⟩
  · simpa [coord, r] using mem_right.1 ((x N).coord_mem (mem_right.1 (mem_reindex.1 u) i.1) i.2.1) i.2.2
  refine (abs_sub_le ..).trans (add_le_add ?_ (s.abs_meanHull l _))
  have : σ (((poly X (N.right D) m).right _).reindex r) ⊔ (.pi fun i => v (i.1 i.2.1)) =
      (Lin.Sub.pi fun z : Fin n → α => poly X ((σ N).right D) m ⊔ .pi fun j => (v (z j)).right D).reindex r := by
    rw [pi_sup, reindex_sup]
    congr 1
    · simp only [Lax.map_reindex, Lax.map_right, map_poly]; rfl
    · ext; simp [r]
  obtain ⟨p, q⟩ := h (σ N) v
  have u (j : Fin n) : 𝔼 z : Fin n → α, rk (v (z j)) = 𝔼 a, rk (v a) := by rw [← expect_update _ j]; simp
  simp only [exc, expect_sub_distrib, rk_pi, rk_right, expect_sum_comm, ← mul_expect, u, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.card_eq_fintype_card] at p q
  rw [this, rk_reindex, rk_pi, ← Fintype.card_mul_expect]
  have a : 𝔼 a, rk (v a) ≤ Nat.card ι := expect_le univ_nonempty fun _ _ => rk_le_card _
  have a0 : 0 ≤ 𝔼 a, rk (v a) := expect_nonneg fun _ _ => rk_nonneg _
  have b : meanHull Λ (σ N) v ≤ Nat.card ι := (meanHull_le v l bot_le).trans (by simpa [exc] using rk_le_card (σ N))
  obtain ⟨w, e⟩ : ∃ w, 𝔼 z : Fin n → α, rk (poly X ((σ N).right D) m ⊔ .pi fun j => (v (z j)).right D) = m * Fintype.card D * (w + n / m * 𝔼 a, rk (v a)) :=
    ⟨_, by rw [sub_add_cancel, mul_div_cancel₀ _ (by positivity)]⟩
  rw [e] at p q ⊢
  have d : (0 : ℝ) < m * Fintype.card D := by positivity
  replace p : (1 - θ) * meanHull Λ (σ N) v ≤ w := le_of_mul_le_mul_left (by convert p using 1 <;> field) d
  replace q : w ≤ meanHull Λ (σ N) v := le_of_mul_le_mul_left (by convert q using 1; field) d
  rw [← mul_assoc (Fintype.card _ : ℝ), ← mul_assoc (Fintype.card _ : ℝ), inv_mul_cancel_left₀ (by positivity), abs_le]
  constructor <;> nlinarith

end RankTwoForms.Algebraicity₂.Gauss
