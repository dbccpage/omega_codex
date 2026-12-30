import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs
import Gln.GaussianModel.MaassForms.Descent.TameElements.Reads
import Gln.GaussianModel.MaassForms.RichFields.SupermodularMaximisers
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants

namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Finset
open scoped BigOperators

variable {Ω k₀ : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor k₀] [Complete k₀] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P]
  {C : Curve Ω G P} {v : C.Var} {ι : Type} [Finite ι] {j : SitedFieldEmbedding k₀ Ω} {x : P} {A : Ω.Sub ι} {b : G → k₀.Sub ι} {ε : ℝ}

theorem Reads.exists_sample (h : Reads v j x A b) (p : 0 < ε) : ∃ (s : Finset P) (g : P → G), s.Nonempty ∧
    ∀ X, v.const X → |𝔼 y ∈ s, rk (j (b (g y)) ⊓ X) - rk (A ⊓ X)| ≤ ε := by
  obtain ⟨s, n, q, l⟩ := v.exists_sample h.1 (half_pos p) (q := fun y => ∃ g, dist (v.val y A) (j (b g)) ≤ ε / 2) <|
    (tendsto_comap : Tendsto (· • x) (farAt G x) _).frequently ((h.2.eventually_le_const (half_pos p)).frequently.mono fun g l => ⟨g, l⟩)
  choose! g q using q
  refine ⟨s, g, n, fun X c => ?_⟩
  have e : v.genericExcess₂ A X = exc A X :=
    tendsto_nhds_unique (v.tendsto_farExc h.1 X) (by simpa only [v.val_const _ c] using v.tendsto_excess_value h.1 (v.const_le c))
  have h₁ := l X
  have h₂ := expect_le n fun y _ => v.excess_le_genericExcess h.1 X y
  have h₃ : |𝔼 y ∈ s, (rk (v.val y A ⊓ X) - rk (j (b (g y)) ⊓ X))| ≤ ε / 2 := (abs_expect_le ..).trans <| expect_le n fun y m =>
    (abs_rk_sub_le ..).trans ((dist_inf_inf ..).trans (by simpa using q y m))
  rw [← expect_eq_sum_div_card] at h₁
  simp only [e, excess_eq_rank_sub_rank_inf₂, (v.val _).rk_eq h.1, expect_sub_distrib, expect_const n, abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

theorem Elements.rk_turn_inf {Θ : Ω.Sub (Unit ⊕ Unit)} (p : IsPacking Θ) (A B : Ω.Sub ι) :
    rk (A.prod B ⊓ inter fun i => Θ.comap (.pull (Sum.map (fun _ => i) fun _ => i))) = rk (turn Θ A ⊓ B) := by
  have e (z : ι ⊕ ι → Ω.M) (i) : (fun k : Unit ⊕ Unit => z (k.map (fun _ => i) fun _ => i)) = Sum.elim (fun _ => z (.inl i)) fun _ => z (.inr i) := by
    ext (_ | _) <;> rfl
  rw [← rk_map_eq (f := .snd)]
  · congr 1; ext y
    simp only [Lin.Sub.mem_map, Lin.Sub.mem_inf, Lin.Sub.mem_prod, Lin.Sub.mem_inter, Lin.Sub.mem_comap, Mat.pull_app, e, mem_turn]
    exact ⟨by rintro ⟨z, ⟨⟨a, b⟩, t⟩, rfl⟩; exact ⟨⟨_, a, t⟩, b⟩, fun ⟨⟨z, a, t⟩, b⟩ => ⟨Sum.elim z y, ⟨⟨a, b⟩, t⟩, rfl⟩⟩
  · rintro z m o
    ext (i | i)
    · simpa using congrFun (Lin.Sub.mem_bot.1 (p.injective.le ⟨Lin.Sub.mem_inter.1 m.2 i, by simpa [funext_iff] using congrFun o i⟩)) (.inl ())
    · simpa using congrFun o i

theorem Reads.mem_constants_of_reads [IsRich k₀] (h : Reads v j x A b) (c : j.range ≤ v.const) : old j.range A := exchangeable_of_dist_turn_perm_lt fun σ ε p => by
  have q : 0 < ε / 8 := by positivity
  obtain ⟨s, g, n, l⟩ := Reads.exists_sample (A := A.prod (perm σ A)) (b := fun g => (b g).prod (perm σ (b g)))
    ((h.comap .fst).inf ((h.perm σ).comap .snd)) q
  obtain ⟨Θ, m, -, k, d⟩ := j.rich_range.exists_swap_family (X := fun y : s => j (b (g y)))
    (fun _ => Nullstellensatz.Constants.le_baseConstantPart (j.range_self _)) σ Set.countable_empty (by simp) q
  have h₁ := l ⊤ v.const.top
  have h₂ := l (inter fun i => Θ.comap (.pull (Sum.map (fun _ => i) fun _ => i))) (v.const.toClass.inter fun _ => v.const.comap (c m))
  have h₃ := expect_le n fun y m => ((excess_le_dist₂ ..).trans (d ⟨y, m⟩).le : exc (turn Θ (j (b (g y)))) (perm σ (j (b (g y)))) ≤ _)
  have r (X : Ω.Sub ι) : rk (turn Θ X) = rk X := by rw [← turnEmb_apply k, Emb.rk_eq]
  refine ⟨Θ, m, ?_⟩
  simp only [Lax.map_prod, j.map_perm, Elements.rk_turn_inf k, inf_top_eq, rk_prod, Emb.rk_eq, expect_add_distrib, expect_sub_distrib, abs_le,
    dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, r] at h₁ h₂ h₃ ⊢
  linarith

open Nullstellensatz Nullstellensatz.Shadow in
theorem Elements.exists_mean_le (j : SitedFieldEmbedding k₀ Ω) (s : Finset P) (b : P → k₀.Sub ι) {Λ : ℝ} (p : 0 ≤ Λ) (t : ℝ) (X : Ω.Sub ι) :
    ∃ Y, Λ * 𝔼 y ∈ s, rk (j (b y) ⊓ X) - t * rk X ≤ Λ * 𝔼 y ∈ s, rk (j (b y) ⊓ j Y) - t * rk (j Y) := by
  have h : Terms s (fun _ => Λ / #s) (fun y => Flag.ind (b y)) 0 1 := ⟨fun _ _ => by positivity, fun _ _ => lawSupportedIn_ind _⟩
  have o (X : Ω.Sub ι) : On .univ X := let ⟨_, _, o⟩ := Oscillation.exists_sites X; On.mono o (Set.subset_univ _)
  have := (ofMix_spec (T := .univ) (h.map (.ofEmb j.toEmb)) fun _ _ _ => o _).1.max t (On.inl (o X))
  have e (Z) : mix s (fun _ => Λ / #s) (fun y => img j.toEmb (Flag.ind (b y))) Z = Λ * 𝔼 y ∈ s, rk (j (b y) ⊓ Z) := by
    simp [mix, ← mul_sum, expect_eq_sum_div_card]; ring
  rw [e, e, ofMix_img j h] at this
  exact ⟨_, this⟩

theorem Reads.exists_minimiser {A b} (h : Reads (ι := Unit) v j x A b) (c : j.range ≤ v.const) {Λ : ℝ} (p : 0 ≤ Λ) :
    ∃ K, ∀ X, v.const X → cost A Λ (j K) ≤ cost A Λ X := by
  have e (X) : cost A Λ X = 1 - (Λ * rk (A ⊓ X) - (Λ - 1) * rk X) := by rw [cost, excess_eq_rank_sub_rank_inf₂, inf_comm]; ring
  have : Supermodular (fun _ => True) fun K => -cost A Λ (j K) := by
    refine ⟨⟨⊥, trivial⟩, by simp, by simp, fun {X Y} _ _ => ?_, fun _ => ?_, 0, fun X _ => ?_⟩
    · have : rk (A ⊓ j X) + rk (A ⊓ j Y) ≤ rk (A ⊓ (j X ⊔ j Y)) + rk (A ⊓ (j X ⊓ j Y)) := by
        rw [← rk_sup_add_inf, ← inf_inf_distrib_left]; gcongr; exact le_inf_sup
      simp only [e, Hom.map_sup, Hom.map_inf]
      linear_combination mul_le_mul_of_nonneg_left this p + (Λ - 1) * rk_sup_add_inf (j X) (j Y)
    · simp only [true_and, cost]; exact isClosed_le continuous_const (by fun_prop)
    · rw [cost]; linarith [rk_le_one (j X), mul_nonneg p (exc_nonneg (j X) A)]
  obtain ⟨K, m⟩ := this.exists_isMaximiser
  refine ⟨K, fun X n => le_of_forall_pos_le_add fun δ q => ?_⟩
  obtain ⟨ε, q, small⟩ := exists_pos_mul_lt q (2 * Λ)
  obtain ⟨s, g, -, l⟩ := h.exists_sample q
  obtain ⟨Y, y⟩ := Elements.exists_mean_le j s (fun y => b (g y)) p (Λ - 1) X
  have := m.le (Y := Y) trivial
  simp only [e] at this ⊢
  linarith [mul_le_mul_of_nonneg_left (abs_le.1 (l X n)).1 p, mul_le_mul_of_nonneg_left (abs_le.1 (l _ (c (j.range_self Y)))).2 p]

end Maass.Descent
