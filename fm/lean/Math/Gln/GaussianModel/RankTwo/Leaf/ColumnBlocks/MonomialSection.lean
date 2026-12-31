import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.SubmoduleValues

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Finset

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {A E : P → K.Sub Unit} {C J M N Y Z Z' σ : K.Mod Unit} {X : K.Sub Unit}
  {S : Set Site} {a e h p q s t x y H : ℝ}

structure Monomial (w : Weight P) (E : P → K.Sub Unit) (y H a q : ℝ) (σ : K.Mod Unit) : Prop where
  le : σ ≤ ball 0
  rk_eq : rk (span σ) = y
  above : gap w E σ (ball a) ≤ q * y
  below : gap w E (ball a) (σ ⊔ ball H) ≤ q * y

theorem len_le_lead (m : M ≤ Z') (z : Z ≤ Z') (b : Z' ≤ ball 0) (h₀ : 0 ≤ h) (s₀ : 0 ≤ s) (l : s ≤ t - h) :
    len M (twist (-h) (Z ⊔ ball t) ⊔ twist s M) ≤ s * (rk (lead t Z') - rk (lead h Z)) := by
  obtain ⟨B, i, r⟩ := exists_lat_le_lead h Z
  have m₀ := m.trans b
  have i : lat B ≤ twist (-h) Z := twist_le_iff.1 i
  have e {Y : K.Mod Unit} (l : Y ≤ ball 0) : (Y ⊔ sub B) ⊓ ball 0 = Y ⊔ lat B := sup_inf_assoc_of_le _ l
  have v : val (t - h) M B ≤ rk (lead t Z') - rk (lead h Z) := by
    rw [val_eq, ← r, red.rk_eq, ← lead_inf_ball _ (s₀.trans l), e m₀]
    grw [i, z, m.trans (le_twist Z' (neg_nonpos.2 h₀))]; simp
  have d := (len_sub_len m₀ (sub_nonneg.2 l) (sub_le_self _ s₀) B).2
  have k := len_eq_of_le_left (twist_le M s₀) (ball (t - h) ⊔ sub B)
  rw [len_twist_left s M (ball (t - h) ⊔ sub B), ← sup_assoc, ← len_inf_of_le (Z := twist s M ⊔ _ ⊔ _) m₀,
    e (sup_le ((twist_le M s₀).trans m₀) (ball_le_ball (s₀.trans l)))] at k
  simp only [Hom.map_sup, twist_ball, twist_sub, neg_add_eq_sub] at k ⊢
  refine (len_mono_right (Z := twist s M ⊔ ball (t - h) ⊔ lat B) M (by grw [i]; order)).trans ?_
  nlinarith

theorem exists_cut (c : S.Countable) (o : On S X) (l : Lies Sᶜ σ) (s₀ : σ ≤ ball 0) (y₀ : 0 < rk (span σ)) (m : lat X * σ ≤ Z') (z : Z ≤ Z')
    (b : Z' ≤ ball 0) (h₀ : 0 ≤ h) (lt : h < t) : ∃ Y : K.Sub Unit, rk (span σ) * (rk X - rk Y) ≤ rk (lead t Z') - rk (lead h Z) ∧
      ∀ s a, 0 ≤ s → On S a → rk (span σ) * len (lat Y) (ball s ⊔ sub a) ≤ len (σ ⊓ twist (-h) (Z ⊔ ball t)) (twist s σ ⊔ sub a) := by
  obtain ⟨Y, y, e⟩ := Column.exists_cancel (Y := σ ⊓ twist (-h) (Z ⊔ ball t)) c (lies_ball S 0) l (by rintro rfl; simp at y₀) .rfl s₀.within (by simp)
  simp only [ball_mul_eq, twist_zero, twist_ball, add_zero] at e
  obtain ⟨B, i, r⟩ := exists_lat_le Y
  refine ⟨B, ?_, fun s a p o => by rw [← (e s a p o).1]; gcongr⟩
  rw [← red.rk_eq B, r]
  refine le_of_tendsto (((tendsto_len_div y).const_sub _).const_mul _) (mem_of_superset (Ioo_mem_nhdsGT (sub_pos.2 lt)) fun s ⟨p, u⟩ => ?_)
  have e := (e s ⊥ p.le (Class.bot _)).1
  have k := len_le_lead m z b h₀ p.le u.le
  generalize twist (-h) (Z ⊔ ball t) = W at *
  have n : len (lat X * σ) (twist s σ) = s * rk X * rk (span σ) := by
    rw [← ball_mul_eq, len_mul_left (lat X) (ball s) σ, len_lat_ball _ p.le, fibreRank_eq₂ σ]
  have j : lat X * σ ≤ σ := by rw [lat_mul]; exact inf_le_right
  generalize lat X * σ = M at *
  have a := len_triangle M (W ⊓ M ⊔ twist s M) (twist s σ)
  rw [len_inf_sup_twist _ _ p.le, len_sup_of_le ((twist s).mono j)] at a
  have := len_mono_left (show W ⊓ M ≤ σ ⊓ W by order) (twist s σ)
  simp only [Lax.map_bot, sup_bot_eq] at e
  simp only [Set.mem_ofPred_eq]
  field_simp; linarith

theorem exists_cut_sum {σ : ℕ → K.Mod Unit} {n : ℕ} (c : S.Countable) (o : On S X) (l : ∀ j, Lies Sᶜ (σ j)) (s : ∀ j, σ j ≤ ball 0 ∧ rk (span (σ j)) = y)
    (y₀ : 0 < y) (n₀ : 0 < n) (j₀ : J ≤ lat X) (h₀ : 0 ≤ h) (lt : h < t) {Z : ℕ → K.Mod Unit} (e : ∀ j, Z j = J ⊔ lat X * (Ioc j n).sup σ)
    (k : ∑ j ∈ range n, rk (lead t (Z j)) - ∑ j ∈ range n, rk (lead h (Z j)) + (rk X - rk (fib J)) ≤ n * (y * q)) :
    ∃ j ≤ n, ∃ Y : K.Sub Unit, rk X - rk Y ≤ q ∧
      ∀ s a, 0 ≤ s → On S a → y * len (lat Y) (ball s ⊔ sub a) ≤ len (σ j ⊓ twist (-h) (Z j ⊔ ball t)) (twist s (σ j) ⊔ sub a) := by
  have e (j) : Z j = J ⊔ (Ioc j n).sup fun i => lat X * σ i := by rw [e, mul_finsetSup]
  have b (j) : Z j ≤ lat X := e j ▸ sup_le j₀ (Finset.sup_le fun i _ => have := l i; (mul_le_inf (lat_le_ball X) (s i).1).trans inf_le_left)
  obtain ⟨j, m, d⟩ := exists_le_of_sum_le (f := fun j => rk (lead t (Z j)) - rk (lead h (Z (j + 1)))) (g := fun _ => y * q)
    (nonempty_range_iff.2 n₀.ne') <| by
      have u := sum_range_sub (fun j => rk (lead h (Z j))) n
      have v : rk (fib J) ≤ rk (lead h (Z n)) := by rw [← lead_zero, e]; gcongr; exact le_sup_left
      have := (rk_lead_le h (Z 0)).trans (rk_mono (le_lat_iff.1 (b 0)).1)
      simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at u ⊢; linarith
  obtain ⟨Y, r, v⟩ := exists_cut (Z := Z (j + 1)) (Z' := Z j) c o (l (j + 1)) (s _).1 (by rwa [(s _).2])
    (e j ▸ le_sup_of_le_right (le_sup (f := fun i => lat X * σ i) (by grind))) (by rw [e, e]; exact sup_le_sup_left (sup_mono (by grind)) _)
    ((b j).trans (lat_le_ball X)) h₀ lt
  rw [(s _).2] at r v
  exact ⟨j + 1, by grind, Y, le_of_mul_le_mul_left (r.trans d) y₀, v⟩

theorem Monomial.cancel (m : Monomial w E y H a q σ) (u : Target w A x) (v : Target w E y) (o : ∀ z, On Sᶜ (A z)) (o' : ∀ z, On S (E z))
    (l : Lies S σ) (c : C ≤ σ) (s₀ : 0 ≤ s) (le : a + s ≤ H) :
    gap w A C (twist s σ) ≤ gap w (fun z => E z ⊔ A z) C (ball (a + s)) + 2 * q * (y * x) := by
  have σ₀ := m.le
  set B := ball (a + s) ⊔ twist s σ with hB
  have w₁ : ball (a + s) ≤ B := le_sup_left
  have w₂ : twist s σ ≤ B := le_sup_right
  have h₁ : gap w A C (twist s σ) + gap w (fun z => E z ⊔ A z) σ B ≤ gap w (fun z => E z ⊔ A z) C B + gap w A σ (twist s σ) := by
    simp only [gap, ← w.map_add]
    refine w.mono (fun z => ?_) ((bdd_len A C (twist s σ)).add (bdd_len _ σ B)) ((bdd_len _ C B).add (bdd_len A σ (twist s σ)))
    rw [len_eq_of_le_left c (B ⊔ _), len_eq_of_le_left c (twist s σ ⊔ _)]
    have : len σ (C ⊔ (B ⊔ sub (E z ⊔ A z))) ≤ len σ (C ⊔ (twist s σ ⊔ sub (A z))) := by gcongr; exact le_sup_right
    linarith
  have h₂ : gap w A σ (twist s σ) = x * (s * (w.mass * y)) := by
    simpa [gap, len_twist_self σ s₀, m.rk_eq] using u.gap_sup (E := fun _ => ⊥) o (fun _ => Class.bot _) l (Lies.twist l s)
  have h₃ : gap w E (ball a) (ball (a + s)) ≤ q * y + (gap w E σ B + q * y) := by
    grw [gap_triangle w E (ball a) (σ ⊔ ball H) (ball (a + s)), m.below, gap_sup_of_le (ball_le_ball le), gap_triangle w E σ B (ball (a + s))]
    gcongr
    rw [hB, sup_comm, gap_sup_of_le le_rfl, add_comm, ← twist_ball, gap_twist s σ (ball a)]; exact m.above
  rw [u.gap_sup o o' l (by rw [hB]; sites) (by within)] at h₁
  rw [v.ball (by simpa)] at h₃
  nlinarith [u.pos, gap_mono (w := w) (A := fun z => E z ⊔ A z) (le_refl C) w₁]

theorem Monomial.gap_cut (m : Monomial w E y H a q σ) (u : Target w A x) (v : Target w E y) (o : ∀ z, On Sᶜ (A z)) (o' : ∀ z, On S (E z))
    (l : Lies S σ) (n : Lies S N) (l' : Lies Sᶜ Y) (b : J ⊔ Y ⊔ N ≲ ball 0) (s₀ : 0 ≤ s + e) (le : a + (s + e) ≤ min H t) (h₀ : h ∈ Set.Icc 0 q)
    (hY : gap w A Y (ball s) ≤ p * x) (hN : gap w E N (ball (a + e)) ≤ q * y) (hJ : gap w (fun z => E z ⊔ A z) J (ball (a + (s + e))) ≤ q * (y * x)) :
    gap w A (σ ⊓ twist (-h) (J ⊔ Y * N ⊔ ball t)) (twist (s + e) σ) ≤ y * ((p + 5 * q) * x) := by
  have k := u.gap_mul o o' v N (ball (a + e)) Y (ball s)
  rw [ball_mul_eq, twist_ball, add_assoc, add_comm e, mul_comm N] at k
  have c : Y * N ≲ ball 0 := by simpa using Within.mul (I := Y) (J := N) (I' := ball 0) (J' := ball 0) (by within) (by within)
  have t := (u.sup o o' v).ball_le (show -h + (a + (s + e)) ≤ a + (s + e) by linarith [h₀.1])
  have le := le_min_iff.1 le
  have := u.pos; have := v.pos
  generalize Y * N = M at *
  refine (m.cancel u v o o' l inf_le_left s₀ le.1).trans ?_
  grw [gap_mono inf_le_right le_rfl (by within), gap_triangle _ _ _ (twist (-h) (ball (a + (s + e)))) _ (by within) (by within), gap_twist _ _ _ (by within),
    twist_ball, t, gap_sup_of_le (ball_le_ball le.2), gap_sup_le _ _ _ (by within), hJ, k, hY, hN]
  nlinarith [mul_le_mul_of_nonneg_right h₀.2 (mul_pos v.pos u.pos).le]

end RankTwoForms.Leaf.Near
