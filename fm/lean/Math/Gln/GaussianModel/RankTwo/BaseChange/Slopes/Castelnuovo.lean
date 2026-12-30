import Gln.GaussianModel.RankTwo.BaseChange.Slopes.Defs
import Gln.GaussianModel.MaassForms.Variety.Yomdin.Cuts
import Gln.GaussianModel.MaassForms.Variety.Degree.Block

namespace RankTwoForms.Slopes
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Yomdin Lin.Sub Filter Topology

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {h : Height k F} {X V : Sys Ω} {N A : Ω.Sub Unit} {a b κ μ ν γ η ε D : ℝ}

def Flat (k : SubField Ω) (X : Sys Ω) (μ η : ℝ) : Prop := X.hull k (2 * μ) ≤ X.hull k μ + η * μ

def CastelnuovoBound (h : Height k F) (N A : Ω.Sub Unit) (κ ν γ : ℝ) : Prop := ∀ S B, k S → S ≤ N → Bdl B → B ≤ h.emb S →
  rawHull k (ν * κ) S A ≤ κ * (ht B + ν * (exc B (h.emb A) / γ + 4 * γ * (exc (h.emb S) B + exc N A)))

theorem Flat.mono (f : Flat k X μ η) (p : 0 ≤ μ) (l : η ≤ ε) : Flat k X μ ε := le_trans f (by gcongr)

theorem Flat.le (f : Flat k X μ (γ * η)) (p : 0 < μ) (g : 0 < γ) (g1 : γ ≤ 1) (l : (1 + γ) * μ ≤ a) (l' : a ≤ b) :
    X.hull k b - X.hull k a ≤ η * (b - a) := by
  have c := X.concaveOn_hull k
  have lt : μ < (1 + γ) * μ := by nlinarith
  have a0 : 0 ≤ a := by linarith
  obtain rfl | l' := l'.eq_or_lt
  · simp
  have s := (c.slope_anti_adjacent p.le (a0.trans l'.le) (lt.trans_le l) l').trans
    (show (X.hull k a - X.hull k μ) / (a - μ) ≤ (X.hull k ((1 + γ) * μ) - X.hull k μ) / ((1 + γ) * μ - μ) by
      have := c.neg.secant_mono p.le (p.trans lt).le a0 lt.ne' (lt.trans_le l).ne' l
      simp only [Pi.neg_apply] at this
      linear_combination this)
  rw [← div_le_iff₀ (sub_pos.2 l')]
  refine s.trans ((div_le_iff₀ (sub_pos.2 lt)).2 ?_)
  unfold Flat at f
  linarith [X.hull_mono (k := k) (p.trans lt).le (show (1 + γ) * μ ≤ 2 * μ by nlinarith)]

variable [Complete Ω]

theorem castelnuovo (r : k.Rich) (x : (sys N A).Over k F) (v : V.Over k F) (g : 0 < γ) (g1 : γ < 1) (ν0 : 0 < ν) (κ0 : 0 < κ) (D0 : 0 < D)
    (e : h.Even V D (γ ^ 3 / 2 * ν) (γ ^ 3 / 2)) (f : Flat k (sys N A * V) (κ * D) (γ * (γ / 2))) : CastelnuovoBound h N A κ ν γ := by
  intro S B s sN b bS
  obtain ⟨n, a, pos⟩ := Sys.over_sys.1 x
  have v0 := v.pos
  have g2 := sub_pos.2 g1
  have eB := exc_nonneg B (h.emb A)
  have eC := exc_nonneg (h.emb S) B
  have hB := ht_nonneg b
  have sA : exc S A ≤ exc N A := excess_mono₃ sN le_rfl
  obtain lo | hi := le_total D (γ * ν / 2)
  · have m₁ := f.le (by positivity) g g1.le (a := γ * ν * κ) (b := ν * κ) (by nlinarith [mul_pos κ0 D0]) (by nlinarith [mul_pos κ0 ν0])
    have m₂ := (x.mul v).hull_le (Λ := γ * ν * κ) (by positivity)
    have m₃ := Sys.hull_le_mul r x.source v (Λ := ν * κ) (by positivity)
    have : (sys N A).hull k (ν * κ) ≤ 4 * (γ * ν * κ) := by nlinarith [show 0 < γ * ν * κ by positivity]
    rw [Sys.hull_sys, div_le_iff₀ pos] at this
    refine (unnormalisedHull_mono (by positivity) le_rfl sN le_rfl).trans (this.trans ?_)
    linarith [show 0 ≤ κ * (ht B + ν * (exc B (h.emb A) / γ + 4 * γ * exc (h.emb S) B)) by positivity]
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / γ)
  have m0 : (0 : ℝ) < m := (one_div_pos.2 g).trans hm
  rw [div_lt_iff₀ g] at hm
  have mv : Moved h D (γ ^ 3 / 2 * ν) (γ ^ 3 / 2) (sys S A) ((1 - γ) * D * ((ht B + γ ^ 3 / 2 * ν * exc (h.emb S) B) / ((1 - γ) * D)))
      (γ * D * (exc B (h.emb A) / γ + γ ^ 2 / 2 * exc N A + γ * exc (h.emb S) B)) := by
    refine ⟨S, A, B, rfl, s, a, b, bS, by rw [mul_div_cancel₀ _ (by positivity)], ?_⟩
    linear_combination D * γ ^ 3 / 2 * sA + γ ^ 2 * exc (h.emb S) B * hi - D * mul_div_cancel₀ (exc B (h.emb A)) g.ne'
  have L0 : 0 < m * (κ * D) / (1 - γ) ^ 2 := by positivity
  have cuts := mv.cuts (ν := ν * κ) r v e D0 (by positivity) (by positivity) L0 (by positivity) g.le g2 m (by positivity)
  have sh : ∀ l ∈ Finset.range m, share k (m * (κ * D) / (1 - γ) ^ 2) (sys S A * V) l ≤ γ / 2 * exc N A * V.rank := fun l lt => by
    have p := div_add_two_lt_div_add_one_for_price L0 l
    have lm : (l + 1 : ℝ) ≤ m := by exact_mod_cast Finset.mem_range.1 lt
    have := f.le (by positivity) g g1.le (a := m * (κ * D) / (1 - γ) ^ 2 / (l + 2)) (by
      rw [div_div, le_div_iff₀ (by positivity)]
      have : 0 ≤ γ ^ 2 * (1 - γ) * (l + 2) := by positivity
      linear_combination κ * D * ((1 - γ) * lm + hm.le + g.le + this)) p.le
    rw [share, div_le_iff₀ (sub_pos.2 p)]
    refine (((Sys.isSub_sys s sN A).mul_right v.source).unnormalisedHull_sub_le (x.mul v).source (by positivity) p.le).trans ?_
    simp only [(x.mul v).raw_eq_rank_mul_hull, Sys.rank_mul, Sys.rank_sys]
    linear_combination exc N A * V.rank * this
  grw [Finset.sum_le_card_nsmul _ _ _ sh] at cuts
  have main : rawHull k (ν * κ) S A - ν * κ * (exc B (h.emb A) / γ + (γ + γ ^ 2) / 2 * exc N A + γ * exc (h.emb S) B) ≤
      κ * (ht B + γ ^ 3 / 2 * ν * exc (h.emb S) B) / (1 - γ) ^ 3 := by
    rw [Sys.raw_sys_eq_unnormalisedHull, Finset.card_range, nsmul_eq_mul] at cuts
    refine sub_le_iff_le_add.2 (le_of_mul_le_mul_left (cuts.trans_eq ?_) m0)
    field_simp; ring
  rw [le_div_iff₀ (by positivity)] at main
  have up := (unnormalisedHull_le_mul (Λ := ν * κ) (A := A) s (by positivity)).trans (mul_le_mul_of_nonneg_left sA (by positivity))
  have lo := unnormalisedHull_nonneg (k := k) (Λ := ν * κ) (N := S) (A := A) (by positivity)
  have c₁ : 1 - 3 * γ ≤ (1 - γ) ^ 3 := by nlinarith [mul_pos (mul_pos g g) g2]
  have c₂ : (1 - γ) ^ 3 ≤ 1 := pow_le_one₀ g2.le (by linarith)
  have c₃ : γ ^ 2 ≤ 6 := by nlinarith
  linear_combination main + 3 * γ * up + rawHull k (ν * κ) S A * c₁ +
    ν * κ * (exc B (h.emb A) / γ + (γ + γ ^ 2) / 2 * exc N A + γ * exc (h.emb S) B) * c₂ + ν * κ * γ / 2 * (exc N A * g1.le + exc (h.emb S) B * c₃)

theorem eventually_flat (h : Height k F) (r : k.Rich) (e : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ {X V b D κ t}, V.Over k F → 0 < b → 0 < D → 0 < κ →
    h.Block X b (δ * b) t δ → h.Even V D (δ * b) δ → Flat k (X * V) (κ * D) δ → Flat k X (κ * b) ε := by
  obtain ⟨θ, θ0, θ1, θε⟩ := exists_small ((small (ε := 1) id).and (small (ε := ε) (2 * ·)))
  obtain ⟨γ, g, g1, g2⟩ := exists_small ((small (ε := 1 / 2) id).and (small (ε := θ ^ 2 / 2) (8 * · * (1 + θ))))
  dsimp at θ1 g1
  filter_upwards [self_mem_nhdsWithin, small (ε := γ ^ 3 / 2) id, small (ε := γ * (γ / 2)) id,
    small (ε := θ ^ 2 / 2) (· * (2 + (1 + θ) * (1 / γ + 4 * γ)))] with δ (d0 : 0 < δ) (d₁ : δ ≤ _) d₂ d₃ X V b D κ t v b0 D0 κ0 bl ev f
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, a, pos⟩ := Sys.over_sys.1 bl.over
  have m := isMinimiser (Λ := (1 + θ) * b * κ) n (by positivity) A
  generalize minimiser k _ N A = K at m
  obtain ⟨B, bB, lB, -, eB⟩ := exists_tiltHt (Λ := (1 + θ) * b * (1 / γ + 4 * γ)) (by positivity) (h.neutral m.mem) (inf_le_left (b := h.emb A))
  have cas := castelnuovo (ν := (1 + θ) * b) r bl.over v g (by linarith) (by positivity) κ0 D0
    (ev.mono (mul_le_mul d₁ (by nlinarith) b0.le (by positivity)) d₁) (f.mono (by positivity) d₂) K B m.mem m.le bB lB
  rw [m.unnormalisedHull_self (by positivity) le_rfl le_rfl, mul_comm _ κ, mul_assoc κ, mul_le_mul_iff_right₀ κ0] at cas
  have tl := bl.tilt_sub (Sys.isSub_sys m.mem m.le A) (Λ := (1 + θ) * b * (1 / γ + 4 * γ)) (by positivity)
  rw [Sys.rank_sys, Sys.rank_sys, h.excess_mul_tilt_eq_tiltHt m.mem a (by positivity), ← eB, abs_of_pos b0] at tl
  have e₁ : exc B (h.emb A) ≤ dist B (h.emb K ⊓ h.emb A) := (excess_mono₃ le_rfl inf_le_right).trans (excess_le_dist₂ ..)
  have e₂ : exc (h.emb K) B ≤ exc K A + dist B (h.emb K ⊓ h.emb A) := (excess_triangle₄ _ (h.emb K ⊓ h.emb A) _).trans
    (add_le_add (by rw [Hulls.excess_self_inf₃, h.emb.exc_apply_apply (h.le m.mem) a]) ((excess_le_dist₂ ..).trans_eq (dist_comm ..)))
  have e₃ : exc K A ≤ exc N A := excess_mono₃ m.le le_rfl
  have sh : exc K A ≤ θ * exc N A := le_of_mul_le_mul_left (a := θ * b)
    (by linear_combination cas + tl + (1 + θ) * b * (e₁ / γ + 4 * γ * (e₂ + e₃)) + b * exc N A * (g2 + d₃)) (by positivity)
  have t₁ := m.tangent (Λ' := 2 * (κ * b)) (by positivity)
  have t₂ := price_rawHull_le_add_sub_mul_excess (A := A) (Λ := κ * b) (Λ' := (1 + θ) * b * κ) n (by positivity) (by nlinarith [mul_pos κ0 b0])
  rw [Flat, Sys.hull_sys, Sys.hull_sys, div_add' _ _ _ pos.ne', div_le_div_iff_of_pos_right pos]
  linear_combination t₁ + t₂ + κ * b * (sh + exc N A * θε + θ * exc_nonneg K A)

end RankTwoForms.Slopes
