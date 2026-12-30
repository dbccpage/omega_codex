import Gln.GaussianModel.RankTwo.BaseChange.Slopes.AuxiliarySystemsOfHeight

noncomputable section
namespace RankTwoForms.Slopes
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

theorem le_ht_twist {L : Lin} [World L] {M B G : L.Sub Unit} (m : Bdl M) (b : Bdl B) (i : Indep M B) (g : Bdl G) (l : B ≤ G) (u v x : ℝ) :
    (1 - rk B) * (x * (1 - rk M) + ht M - h0 M ⊤ (-u) - h1 ⊥ M v) - h1 B ⊤ (-x) + (x - v) * exc (M ⊔ B) G ≤ ht G + (u + x) * exc G (M ⊔ B) := by
  have p := adds_quot_quot m b i
  have q : Adds ⊥ M B ⊤ B (M ⊔ B) := by simpa using adds_sup_pow (X' := ⊥) ⟨Class.bot _, m, bot_le⟩ b
  have mb := Bdl.sup m b
  have p₁ := (le_h0 p.isSubbundlePair_tensor (Bdl.sup g mb) le_sup_right le_top _).trans (p.h0_le_add u (-u - x))
  have q₁ := (le_h0 q.isSubbundlePair_tensor (Bdl.inf mb g) (le_inf le_sup_right l) inf_le_left _).trans (q.h0_le_add (-v) (v - x))
  have s := ht_sup_add_inf g mb
  have e₁ := h0_sub_h1 B ⊤ (-x)
  have e₂ := h0_sub_h1 ⊥ M v
  rw [inf_comm] at s
  rw [show u + (-u - x) = -x by ring] at p₁
  rw [show -v + (v - x) = -x by ring] at q₁
  simp only [rk_top, Nat.card_unique, Nat.cast_one, rk_bot, ht_top, ht_bot, neg_neg] at p₁ q₁ e₁ e₂
  rw [excess_eq_rank_sub_rank_inf₂ (M ⊔ B), exc]
  linear_combination p₁ + q₁ + s + e₁ + (1 - rk B) * e₂ + (x - v) * i.rk_sup

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} (h : Height k F) {x u v ε ν γ Λ : ℝ} {Y : Ω.Sub Unit} {M : h.L.Sub Unit}

theorem good_moved (x0 : 0 < x) (y : F Y) (M : h.L.Sub Unit) (e : 0 < ε) : ∀ᶠ P in good h x, ∃ B, Bdl B ∧ Indep M B ∧ dist B (h.emb P.A) ≤ ε * P.r ∧
    |1 - rk B - P.r| ≤ ε * P.r ∧ dist (M ⊔ B) (h.emb (Y ⊔ P.A)) ≤ (ε + dist M (h.emb Y)) * P.r ∧ h1 B ⊤ (-x) ≤ ε * P.r ∧ ht B ≤ (x + ε) * P.r ∧
      ∀ S, k S → ht (h.emb S ⊔ B) ≤ exc ⊤ S / P.κ + ε * P.r := by
  obtain ⟨γ, g, g1, g2⟩ := exists_small ((small (ε := 1 / 2) id).and (small (ε := ε / 2) (8 * x * ·)))
  obtain ⟨η, η0, η₁, η₂, η₃⟩ := exists_small ((small (ε := ε) id).and <| (small (ε := ε) (· * (1 + x))).and
    (small (ε := ε / 2) (· * (2 + x + x * (1 / γ + 4 * γ)))))
  dsimp at g1 η₁
  have f := isFrame h x
  filter_upwards [f.mem, f.even η0, f.full η0, f.bound (Class.bot _) x0 g (by linarith), good_indep_emb h x M, good_indep_emb h x (h.emb Y)]
    with P a ⟨B', b', _, d', _, ev⟩ full cas i j
  have r0 := P.r_pos
  have κ0 := P.κ_pos
  obtain ⟨σ, fix, ind⟩ := exists_away i.symm B'
  have b : Bdl (perm σ B') := (subbundle_perm_iff σ).2 b'
  have s : IsSubbundlePair B' ⊤ := ⟨b', Class.top _, le_top⟩
  have er : exc ⊤ (h.emb P.A) = P.r := by rw [excess_top_unit, h.emb.rk_eq a, Pad.r]
  rw [top_inf_eq, er, ← (perm σ).dist_eq, fix] at d'
  rw [← h0_perm σ s, ← h1_perm σ s, Lax.map_top, er] at ev
  generalize perm σ B' = B at *
  replace s : IsSubbundlePair B ⊤ := ⟨b, Class.top _, le_top⟩
  have rB : |1 - rk B - P.r| ≤ η * P.r := by
    rw [← er, excess_top_unit, sub_sub_sub_cancel_left, abs_sub_comm, ← excess_top_unit, er]; exact (abs_rk_sub_le ..).trans d'
  have up := (abs_le.1 rB).2
  have hB : ht B ≤ (x + η * (1 + x)) * P.r := by
    have := h0_sub_h1 B ⊤ (-x)
    simp only [rk_top, Nat.card_unique, Nat.cast_one, ht_top] at this
    linear_combination ev - this + 2 * h1_nonneg s (-x) + x * up
  have le : η * P.r ≤ ε * P.r := by gcongr
  refine ⟨B, b, ind.symm, d'.trans le, rB.trans le, ?_, by linarith [h0_nonneg s (-x)], hB.trans (by gcongr), fun S c => ?_⟩
  · have := dist_sup_pow i j
    simp only [pow_unit, ← excess_top_unit, er] at this
    rw [h.emb.map_sup y a]
    linarith [dist_triangle (M ⊔ B) (M ⊔ h.emb P.A) (h.emb Y ⊔ h.emb P.A), dist_sup_sup M B M (h.emb P.A), dist_self M]
  have n := h.neutral c
  specialize cas S _ c le_top (Bdl.inf n.1 b) inf_le_left
  simp only [Pad.cost, pow_unit, bot_sup_eq, le_div_iff₀ (mul_pos κ0 r0)] at full
  rw [bot_sup_eq, Hulls.excess_self_inf₃, excess_top_unit, ← Pad.r] at cas
  have e₁ : exc (h.emb S ⊓ B) (h.emb P.A) ≤ η * P.r := (excess_mono₃ inf_le_right le_rfl).trans ((excess_le_dist₂ ..).trans d')
  have e₂ : exc (h.emb S) B ≤ 1 - rk B := excess_top_unit B ▸ excess_mono₃ le_top le_rfl
  have sub := ht_sup_add_inf n.1 b
  rw [← sub_le_iff_le_add, le_div_iff₀ κ0]
  linear_combination full + cas + rawHull_le_add_excess (k := k) (mul_pos x0 κ0).le ⊤ S P.A +
    P.κ * (sub + n.2 + hB + x * (e₁ / γ + 4 * γ * (e₂ + up)) + P.r * (g2 + η₃))

variable {h}

theorem good_lower (x0 : 0 < x) (y : F Y) (m : Bdl M) (u0 : 0 ≤ u) (l : v ≤ x) (e : 0 < ε) : ∀ᶠ P in good h x, ∀ S, k S →
    P.r * (x * (1 - rk M) + ht M - h0 M ⊤ (-u) - h1 ⊥ M v - (u + 2 * x - v) * dist M (h.emb Y) - ε) + (x - v) * exc (Y ⊔ P.A) (S ⊔ P.A) ≤
      exc ⊤ S / P.κ + (u + x) * exc S (Y ⊔ P.A) := by
  generalize hc : x * (1 - rk M) + ht M - h0 M ⊤ (-u) - h1 ⊥ M v = c
  obtain ⟨δ, δ0, δ₁⟩ := exists_small (small (ε := ε) (· * (|c| + 2 + (u + x) + 2 * (x - v))))
  filter_upwards [good_moved h x0 y M δ0, (isFrame h x).mem] with P ⟨B, b, i, d, rB, d', ev, _, H⟩ a S s
  have tw := hc ▸ le_ht_twist m b i (Bdl.sup (h.neutral s).1 b) le_sup_right u v x
  have fs := h.le s
  have l' := sub_nonneg.2 l
  have e₀ : -(δ * P.r * |c|) ≤ (1 - rk B - P.r) * c := (abs_le.1 (by rw [abs_mul]; gcongr)).1
  have e₁ := excess_sup_le₂ (h.emb S) B (M ⊔ B)
  have e₂ := excess_triangle₄ (h.emb S) (h.emb (Y ⊔ P.A)) (M ⊔ B)
  have e₃ := (excess_le_dist₂ (h.emb (Y ⊔ P.A)) (M ⊔ B)).trans (dist_comm (M ⊔ B) _ ▸ d')
  have e₄ := excess_triangle₄ (h.emb (Y ⊔ P.A)) (M ⊔ B) (h.emb (S ⊔ P.A))
  have e₅ := excess_triangle₄ (M ⊔ B) (h.emb S ⊔ B) (h.emb (S ⊔ P.A))
  have e₆ : exc (h.emb S ⊔ B) (h.emb (S ⊔ P.A)) ≤ δ * P.r := by
    rw [h.emb.map_sup fs a]; exact (excess_sup_sup ..).trans (by simpa using (excess_le_dist₂ ..).trans d)
  rw [excess_eq_zero₂.2 (le_sup_right (b := B))] at e₁
  rw [h.emb.exc_apply_apply fs (Class.sup _ y a)] at e₂
  rw [h.emb.exc_apply_apply (Class.sup _ y a) (Class.sup _ fs a)] at e₄
  linear_combination tw + e₀ + ev + H S s + (u + x) * (e₁ + e₂ + e₃) + (x - v) * (e₃ + e₄ + e₅ + e₆) + mul_le_mul_of_nonneg_left δ₁ P.r_pos.le

theorem good_upper (x0 : 0 < x) (y : F Y) (m : Bdl M) (ν0 : 0 < ν) (g : 0 < γ) (g1 : γ < 1) (e : 0 < ε) : ∀ᶠ P in good h x,
    P.cost k ν Y ≤ x * (1 - rk M) + ht M + ν * (exc M (h.emb Y) / γ + 4 * γ * (1 - rk M + (1 - rk Y))) + ε := by
  obtain ⟨δ, δ0, δ₁⟩ := exists_small (small (ε := ε) (· * (ht M + (1 - rk M) + ν * (1 / γ + 4 * γ * (1 - rk M)))))
  filter_upwards [good_moved h x0 y M δ0, (isFrame h x).mem, (isFrame h x).bound y ν0 g g1, good_indep h x Y, good_indep_emb h x M]
    with P ⟨B, b, i, d, rB, _, _, hB, _⟩ a cas j j'
  specialize cas ⊤ _ k.top le_rfl (Bdl.sup m b) (by simp)
  have e₁ := excess_sup_pow₂ j' (h.indep y a j)
  have e₂ := excess_triangle₄ (M ⊔ B) (M ⊔ h.emb P.A) (h.emb Y ⊔ h.emb P.A)
  have e₃ : exc (M ⊔ B) (M ⊔ h.emb P.A) ≤ δ * P.r := (excess_sup_sup ..).trans (by simpa using (excess_le_dist₂ ..).trans d)
  have r0 := P.r_pos; have κ0 := P.κ_pos; have := ht_nonneg m; have := sub_nonneg.2 (rk_le_one M)
  rw [pow_unit, h.emb.rk_eq a, ← Pad.r] at e₁
  rw [h.emb.map_top, excess_top_unit, excess_top_unit, i.rk_sup, j.rk_sup, i.ht_sup m b, h.emb.map_sup y a, ← Pad.r] at cas
  rw [Pad.cost, pow_unit, div_le_iff₀ (mul_pos κ0 r0)]
  linear_combination cas + P.κ * ((ht M + 4 * ν * γ * (1 - rk M)) * (abs_le.1 rB).2 + (1 - rk M) * hB + ν / γ * (e₁ + e₂ + e₃) + P.r * δ₁)

variable (h) in
def Tight (Y : Ω.Sub Unit) (d u v η : ℝ) : Prop := ∃ M, Bdl M ∧ dist M (h.emb Y) ≤ η ∧ |ht M - d| ≤ η ∧ h0 M ⊤ (-u) ≤ η ∧ h1 ⊥ M v ≤ η

theorem Tight.mono {d η η' v' : ℝ} (t : Tight h Y d u v η) (l : v ≤ v') (e : η ≤ η') : Tight h Y d u v' η' :=
  t.imp fun _ ⟨m, a, b, c, d⟩ => ⟨m, a.trans e, b.trans e, c.trans e, (h1_anti ⟨Class.bot _, m, bot_le⟩ l).trans (d.trans e)⟩

variable (h)

theorem tight_upper (x0 : 0 < x) (ν0 : 0 < ν) (e : 0 < ε) : ∀ᶠ η in 𝓝[>] 0, ∀ {Y d ρ}, F Y → 0 < ρ → 1 - rk Y ≤ ρ → Tight h Y d u v (η * ρ) →
    ∀ᶠ P in good h x, P.cost k ν Y ≤ x * (1 - rk Y) + d + ε * ρ := by
  obtain ⟨γ, g, g1, g2⟩ := exists_small ((small (ε := 1 / 2) id).and (small (ε := ε / 3) (8 * ν * ·)))
  filter_upwards [small (ε := ε / 3) (· * (1 + x + ν * (1 / γ + 4 * γ)))] with η η₁ Y d ρ y ρ0 l ⟨M, m, near, hM, _⟩
  filter_upwards [good_upper (ε := ε / 3 * ρ) x0 y m ν0 g (g1.trans_lt one_half_lt_one) (by positivity)] with P H
  have := (abs_le.1 ((abs_rk_sub_le ..).trans near)).1
  rw [h.emb.rk_eq y] at this
  linear_combination H + (x + 4 * ν * γ) * this + (abs_le.1 hM).2 + ν / γ * (excess_le_dist₂ ..).trans near + 8 * ν * γ * l + ρ * (g2 + η₁)

variable [Complete Ω]

theorem tight (u0 : 0 ≤ u) (x0 : 0 < x) (l : v < x) (big : x + u ≤ Λ) (e : 0 < ε) : ∀ᶠ η in 𝓝[>] 0, ∀ {Y d ρ}, F Y → 0 < ρ → 1 - rk Y ≤ ρ →
    Tight h Y d u v (η * ρ) → ∀ᶠ P in good h x, |P.cost k Λ Y - x * (1 - rk Y) - d| ≤ ε * ρ ∧ P.Generates k (ε * ρ) Y := by
  have l' := sub_pos.2 l
  have L0 : 0 < Λ := by linarith
  obtain ⟨δ, δ0, δ₁, δ₂⟩ := exists_small ((small (ε := ε) (2 * ·)).and (small (ε := (x - v) * ε) (3 * ·) (by simpa using mul_pos l' e)))
  filter_upwards [tight_upper h (u := u) (v := v) x0 (add_pos L0 l') δ0, small (ε := δ) (· * (3 + x + (u + x + (x - v))))] with η up η₁ Y d ρ y ρ0 le t
  have ⟨M, m, near, hM, a₀, a₁⟩ := t
  filter_upwards [up y ρ0 le t, good_lower x0 y m u0 l.le (mul_pos δ0 ρ0)] with P up lo
  have r0 := P.r_pos; have κ0 := P.κ_pos
  have rM := (abs_le.1 ((abs_rk_sub_le ..).trans near)).2
  rw [h.emb.rk_eq y] at rM
  have key (c : ℝ) (c0 : 0 ≤ c) : ∃ S, k S ∧ c * exc S (Y ⊔ P.A) + (x - v) * exc (Y ⊔ P.A) (S ⊔ P.A) ≤
      P.r * (P.cost k (Λ + c) Y - x * (1 - rk Y) - d + 2 * δ * ρ) := by
    have s := isMinimiser (Λ := (Λ + c) * P.κ) (k.top (ι := Unit)) (by positivity) (Y ⊔ P.A)
    generalize minimiser k _ _ (Y ⊔ P.A) = S at s
    have eq : P.r * P.cost k (Λ + c) Y = exc ⊤ S / P.κ + (Λ + c) * exc S (Y ⊔ P.A) := by rw [Pad.cost, pow_unit, s.eq]; field_simp
    have := exc_nonneg S (Y ⊔ P.A)
    exact ⟨S, s.mem, by linear_combination lo S s.mem - eq + exc S (Y ⊔ P.A) * big +
      P.r * (x * rM + (abs_le.1 hM).1 + a₀ + a₁ + (u + x + (x - v)) * near + ρ * η₁)⟩
  constructor
  · obtain ⟨S, -, H⟩ := key 0 le_rfl
    rw [zero_mul, zero_add, add_zero] at H
    have := nonneg_of_mul_nonneg_right ((mul_nonneg l'.le (exc_nonneg ..)).trans H) r0
    have mono : P.cost k Λ Y ≤ P.cost k (Λ + (x - v)) Y := by unfold Pad.cost; gcongr; linarith
    exact abs_le.2 ⟨by linear_combination this + ρ * δ₁, by linear_combination mono + up + ρ * (δ₁ + δ0.le)⟩
  obtain ⟨S, s, H⟩ := key _ l'.le
  refine ⟨S, s, le_of_mul_le_mul_left ?_ l'⟩
  have := excess_sup_le₂ S P.A (Y ⊔ P.A)
  rw [excess_eq_zero₂.2 (le_sup_right (b := P.A))] at this
  rw [pow_unit, dist_eq_excess_add_excess]
  linear_combination H + (x - v) * this + P.r * (up + ρ * δ₂)

end RankTwoForms.Slopes
