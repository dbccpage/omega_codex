import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Product.ConstantSubbundle

noncomputable section
namespace SteinbergRankThree.Descent.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology RankTwoForms.Slopes
variable {L : Lin} [Tensor L] [Degrees L] [Complete L] {k : SubField L} [Plenty k] {X Y A : L.Sub Unit} {c s t w δ ε : ℝ} {R : Set Site}

def Tail (δ c : ℝ) (Y : L.Sub Unit) : Prop := ∀ t, rk Y - rk (step ⊥ Y (-t)) ≤ Real.exp ((c - t) / δ)

theorem Tail.le_ht (h : Tail δ c Y) (y : Bdl Y) (d : 0 < δ) (p : 0 ≤ t) : ht Y - (2 * δ + t) * Real.exp ((c - t) / δ) ≤ ht (step ⊥ Y (-t)) := by
  have s := subquotient_bot_of_bdl y
  have key (n : ℕ) (t) : h1 ⊥ Y t - 2 * δ * Real.exp ((c - t) / δ) ≤ h1 ⊥ Y (t + n * δ) := by
    induction n generalizing t with
    | zero => simp; positivity
    | succ n ih =>
      have : 2 * Real.exp ((c - (t + δ)) / δ) ≤ Real.exp ((c - t) / δ) := by
        grw [show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1], ← Real.exp_add]; gcongr; field_simp; linarith
      rw [show t + (n + 1 : ℕ) * δ = t + δ + n * δ by push_cast; ring]
      have e := h1_step s (-t)
      rw [neg_neg] at e
      linear_combination ih (t + δ) + δ * (this + h t) + e + le_h1 s (bundle_step s (-t)) bot_le (step_le s _) (t + δ)
  have lim := ge_of_tendsto' ((tendsto_h1 s).comp (tendsto_atTop_add_const_left _ t (tendsto_natCast_atTop_atTop.atTop_mul_const d))) (key · t)
  linear_combination lim + le_h1 s (bundle_step s (-t)) bot_le (step_le s _) t + t * h t

namespace Padded
variable (H : Padded k)
include H

theorem tail_inf (h : Tail δ c Y) (y : Bdl Y) (a : Bdl A) (o : On R Y) (oA : On Rᶜ A) (g : SlopesGe 0 ⊥ A (-s)) (s0 : 0 < s) (l : 2 * s ≤ δ) :
    Tail δ (c + (1 + 2 * s / δ) * ht A) (Y ⊓ A) := fun t => by
  have := H.invariant
  have d : 0 < δ := by linarith
  have q := subquotient_bot_of_bdl y; have q' := subquotient_bot_of_bdl (Bdl.inf y a)
  have E := Real.exp_pos ((c - t) / δ)
  have := sum_layers (d := Real.exp ((c - t) / δ)) (c := Real.exp ((c - t) / δ) * (1 + 2 * s / δ) / δ) (fun B => exc (Y ⊓ B) (step ⊥ (Y ⊓ A) (-t)))
    a oA g s0 (by positivity) fun B' B u b o₁ o₂ le g u0 u1 => by
      have o' := on_step q (Class.bot _) o (-(t - u)); have sub := step_le q (-(t - u))
      have ge := H.ge_pow (subquotient_left_step q _) b.2 (Class.bot _) o' o₂ (slopesGe_step q _) g u0
      have tail := h (t - u); have x := bundle_step q (-(t - u))
      generalize step ⊥ Y (-(t - u)) = X at *
      have inside : X ⊓ B ≤ step ⊥ (Y ⊓ A) (-t) :=
        SlopesGe.le_step q' (X' := ⊥) (by simpa using ge) (subquotient_bot_of_bdl (Bdl.inf x b.2)) bot_le (inf_le_inf sub le)
      have e := rk_sup_add_inf (X ⊓ B) (Y ⊓ B')
      rw [inf_inf_inf_comm, inf_of_le_left sub, inf_of_le_right b.le, (On.indep_compl o' o₁).rk_inf, (On.indep_compl o' o₂).rk_inf, (On.indep_compl o o₁).rk_inf] at e
      have tri := excess_triangle₄ (Y ⊓ B) (X ⊓ B ⊔ Y ⊓ B') (step ⊥ (Y ⊓ A) (-t))
      grw [excess_sup_le₂, excess_eq_zero₂.2 inside, excess_of_ge₂ (sup_le (inf_le_inf_right B sub) (inf_le_inf_left Y b.le)), (On.indep_compl o o₂).rk_inf] at tri
      have exp : Real.exp (u / δ) ≤ 1 + (1 + 2 * s / δ) * (u / δ) := by
        have p : 0 < u / δ := by positivity
        linear_combination (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := u / δ) (by rw [abs_of_pos p, div_le_one d]; linarith))).2 + u / δ / δ * u1
      grw [show (c - (t - u)) / δ = (c - t) / δ + u / δ by ring, Real.exp_add, exp] at tail
      have := sub_nonneg.2 (rk_mono b.le)
      linear_combination tri - e + (rk B - rk B') * tail
  rw [excess_of_ge₂ (step_le q' _), excess_eq_zero₂.2 (inf_le_right.trans bot_le)] at this
  grw [show (c + (1 + 2 * s / δ) * ht A - t) / δ = (c - t) / δ + (1 + 2 * s / δ) * ht A / δ by ring, Real.exp_add, ← Real.add_one_le_exp (_ * _ / δ)]
  linear_combination this + Real.exp ((c - t) / δ) * rk_le_one A

theorem exists_power (a : Bdl A) (g : SlopesGe 0 ⊥ A (-s)) (s0 : 0 < s) (l : 2 * s ≤ δ) (n : ℕ) :
    ∃ Y : L.Sub Unit, Bdl Y ∧ Tail δ ((1 + 2 * s / δ) * (n * ht A)) Y ∧ 1 - n * (1 - rk A) ≤ rk Y ∧ n * ht A * (1 - n * (1 - rk A)) ≤ ht Y := by
  have := H.invariant
  induction n with
  | zero =>
    refine ⟨⊤, Class.top _, fun t => (le_total t 0).elim (fun p => ?_) fun p => ?_, by simp, by simp⟩
    · exact ((sub_le_self _ (rk_nonneg _)).trans (rk_le_one _)).trans (Real.one_le_exp (div_nonneg (by simpa) (by linarith)))
    rw [(step_eq_right (subquotient_bot_of_bdl (Class.top _))).2 ((slopesGe_top _).mono (by simpa)), sub_self]; positivity
  | succ n ih =>
    obtain ⟨Y, y, tail, r, h⟩ := ih
    obtain ⟨R, c, o⟩ := Site.exists_large (eventually_on Y)
    obtain ⟨σ, oA⟩ := exists_on_compl c A
    have a' := (subbundle_perm_iff σ).2 a
    replace g : SlopesGe 0 ⊥ (perm σ A) (-s) := by simpa using (alike_perm σ (subquotient_bot_of_bdl a)).ge g
    have tail := H.tail_inf tail y a' o oA g s0 l
    have le : rk A * ht Y + rk Y * ht A ≤ ht (Y ⊓ perm σ A) := by simpa [ht_perm σ a] using H.le_ht_inf y a' (On.indep_compl o oA) g s0
    have := rk_nonneg A; have := ht_nonneg a
    push_cast
    refine ⟨_, Bdl.inf y a', by convert tail using 1; rw [ht_perm σ a]; ring, ?_, ?_⟩
    · rw [(On.indep_compl o oA).rk_inf, Emb.rk_eq]; linear_combination rk A * r + (n : ℝ) * sq_nonneg (1 - rk A)
    linear_combination le + rk A * h + ht A * (r + rk_le_one A + sq_nonneg (n * (1 - rk A)))

theorem ht_sup_sub (h : IsSubbundlePair X Y) (a : Bdl A) (x : On R X) (y : On R Y) (o : On Rᶜ A) : ht (Y ⊔ A) - ht (X ⊔ A) ≤ (1 - rk A) * (ht Y - ht X) := by
  obtain ⟨E, e, j, c, r⟩ := exists_compl k (On.indep_compl (Class.prod _ x y) o).symm
  have i : Indep X E := by simpa using Class.map (Apart E) (f := .fst) j.symm |> Indep.of_apart
  have i' : Indep Y E := by simpa using Class.map (Apart E) (f := .snd) j.symm |> Indep.of_apart
  have meet : (X ⊔ A) ⊓ E = X ⊓ E := by simpa using sup_pow_inf (On.indep_compl x o) i c.inf_eq_bot
  have join : Y = Y ⊓ A ⊔ Y ⊓ E := by simpa [c.sup_eq_top] using inf_pow_sup (On.indep_compl y o) i'
  have s := ht_sup_add_inf (Bdl.sup h.1 a) (Bdl.inf h.2 (H.neutral e).1)
  have l := h.le
  rw [inf_left_comm, meet, inf_of_le_right (inf_le_left.trans l), show X ⊔ A ⊔ Y ⊓ E = Y ⊔ A by order,
    show ht (X ⊓ E) = (1 - rk A) * ht X by simpa [r] using H.ht_inf_const h.1 e i,
    show ht (Y ⊓ E) = (1 - rk A) * ht Y by simpa [r] using H.ht_inf_const h.2 e i'] at s
  linarith

theorem exists_sum {F} (f : Fine F) (y : Y ∈ F) (h : IsSubbundlePair X Y) (g : SlopesGe 0 ⊥ X c) (n : ℕ) : ∃ B ∈ F, ∃ A, IsSubbundlePair A B ∧ SlopesGe 0 ⊥ A c ∧
    1 - rk A = (1 - rk X) ^ (n + 1) ∧ 1 - rk B = (1 - rk Y) ^ (n + 1) ∧ ht B = (n + 1) * (1 - rk Y) ^ n * ht Y ∧
      ht B - ht A ≤ (n + 1) * (1 - rk X) ^ n * |ht Y - ht X| := by
  have := H.invariant
  induction n with
  | zero => exact ⟨Y, y, X, h, g, by simp, by simp, by simp, by simpa using le_abs_self (ht Y - ht X)⟩
  | succ n ih =>
    obtain ⟨B, b, A, q, ge, rA, rB, eq, le⟩ := ih
    obtain ⟨R, cR, oA, oB⟩ := Site.exists_large ((eventually_on A).and (eventually_on B))
    obtain ⟨σ, o⟩ := exists_on_compl cR (X.prod Y)
    obtain ⟨oX, oY⟩ : On Rᶜ (perm σ X) ∧ On Rᶜ (perm σ Y) := class_prod_iff.1 (by simpa using o)
    have h' := (alike_perm σ h).target
    have g' : SlopesGe 0 ⊥ (perm σ X) c := by simpa using (alike_perm σ (subquotient_bot_of_bdl h.1)).ge g
    have r {A X : L.Sub Unit} (a : On R A) (x : On Rᶜ (perm σ X)) : 1 - rk (A ⊔ perm σ X) = (1 - rk A) * (1 - rk X) := by
      have := rk_sup_add_inf A (perm σ X); rw [(On.indep_compl a x).rk_inf, Emb.rk_eq] at this; linarith
    have s := subquotient_bot_of_bdl q.1; have s' := subquotient_bot_of_bdl h'.1
    refine ⟨_, f.sup b (f.perm σ y), A ⊔ perm σ X, ⟨Bdl.sup q.1 h'.1, Bdl.sup q.2 h'.2, sup_le_sup q.le h'.le⟩,
      (slopesGe_iff (subquotient_bot_of_bdl (Bdl.sup q.1 h'.1))).2 ?_, by rw [r oA oX, rA]; ring, by rw [r oB oY, rB]; ring, ?_, ?_⟩
    · simpa using (h1_sup_sup s s' (-c)).trans (add_nonpos ((slopesGe_iff s).1 ge) ((slopesGe_iff s').1 g'))
    · rw [f.ht_sup b (f.perm σ y) (On.indep_compl oB oY), eq, rB, Emb.rk_eq, ht_perm σ h.2]; push_cast; ring
    have p₁ := H.ht_sup_sub q h'.2 oA oB oY
    have p₂ := H.ht_sup_sub h' q.1 oX oY (by rwa [compl_compl])
    rw [Emb.rk_eq] at p₁
    rw [sup_comm _ A, sup_comm _ A, ht_perm σ h.1, ht_perm σ h.2, rA] at p₂
    have := sub_nonneg.2 (rk_le_one X); have := sub_nonneg.2 (rk_le_one Y)
    push_cast
    linear_combination p₁ + p₂ + (1 - rk Y) * le + (1 - rk X) ^ (n + 1) * le_abs_self (ht Y - ht X) + (n + 1) * (1 - rk X) ^ n * |ht Y - ht X| * rk_mono h.le

theorem exists_blade (s0 : 0 < s) (e : 0 < ε) : ∃ A : L.Sub Unit, Bdl A ∧ SlopesGe 0 ⊥ A (-s) ∧ 0 < ht A ∧ 1 - rk A ≤ ε * ht A := by
  obtain ⟨F, f⟩ := H.fine
  obtain ⟨δ, d, d₁, d₂⟩ := exists_small ((small (ε := 1) (8 * ·)).and (small (ε := s * ε) (16 * ·)))
  obtain ⟨Y, y, pos, h⟩ := f.small (half_pos s0) d
  have s' := subquotient_bot_of_bdl (f.bdl y)
  have q := subquotient_step_right s' (-s); have g := slopesGe_step s' (-s); have up := ht_step_le_right s' (-s)
  generalize step ⊥ Y (-s) = X at *
  replace h := h X q.le q.1
  rw [excess_of_ge₂ q.le] at h
  have le := rk_mono q.le
  have r0 : 0 < 1 - rk Y := sub_pos.2 <| lt_of_not_ge fun l => by simp [eq_of_le_of_rk_le (le_top (a := Y)) (by simpa)] at pos
  have q0 : 0 < 1 - rk X := by linarith
  have gap : rk Y - rk X ≤ ε * ht Y / 8 := le_of_mul_le_mul_left (by linear_combination 2 * (h + up) + ht Y / 8 * d₂) s0
  have diff : |ht Y - ht X| ≤ ht Y / 4 := abs_le.2 ⟨by nlinarith, by linear_combination 2 * h + up + ht Y / 4 * d₁⟩
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, n * (ε * ht Y) ≤ 4 * (1 - rk X) ∧ 4 * (1 - rk X) ≤ (n + 1) * (ε * ht Y) :=
    have p := mul_pos e pos
    ⟨_, (le_div_iff₀ p).1 (Nat.floor_le (by positivity)), (div_le_iff₀ p).1 (Nat.lt_floor_add_one _).le⟩
  have half : (1 - rk X) ^ n / 2 ≤ (1 - rk Y) ^ n := by
    have := one_add_mul_sub_le_pow (a := (1 - rk Y) / (1 - rk X)) (le_trans (by simp) (div_pos r0 q0).le) n
    rw [div_pow, le_div_iff₀ (by positivity)] at this
    refine le_trans ?_ this
    field_simp; linear_combination 2 * (n : ℝ) * gap + lo / 4
  obtain ⟨B, -, A, q, g, r, -, eq, le⟩ := H.exists_sum f y q g n
  have : 1 - rk A ≤ ε * ht A := by
    linear_combination r + ε * (le - eq + (n + 1) * (1 - rk X) ^ n * diff + (n + 1) * ht Y * half) + (1 - rk X) ^ n / 4 * hi
  exact ⟨A, q.1, g, pos_of_mul_pos_right ((r ▸ pow_pos q0 _).trans_le this) e.le, this⟩

theorem exists_knife (w0 : 0 < w) (e : 0 < ε) : ∃ K : L.Sub Unit, Bdl K ∧ SlopesGe 0 ⊥ K (-(w + 2 * ε)) ∧ w - 3 * ε ≤ ht K := by
  obtain ⟨δ, d, d₁⟩ := exists_small (small (ε := ε) fun δ => (2 * δ + (w + 2 * ε)) * (δ / ε))
  obtain ⟨s, s0, s₁, s₂, s₃, s₄⟩ := exists_small <| (small (ε := δ) (2 * ·)).and <| (small (·) e).and <|
    (small (ε := ε) (2 * · / δ * w)).and (small (ε := ε) (· * w ^ 2))
  obtain ⟨A, a, g, pos, r⟩ := H.exists_blade s0 s0
  have le : ht A ≤ s := by
    have := slopesGe_zero.1 g ⊥ (Class.bot _) le_rfl bot_le
    rw [rk_bot, ht_bot] at this
    linear_combination this + s * rk_le_one A
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, n * ht A ≤ w ∧ w ≤ (n + 1) * ht A :=
    ⟨_, (le_div_iff₀ pos).1 (Nat.floor_le (by positivity)), (div_le_iff₀ pos).1 (Nat.lt_floor_add_one _).le⟩
  obtain ⟨Y, y, tail, -, h⟩ := H.exists_power a g s0 s₁ n
  refine ⟨_, bundle_step (subquotient_bot_of_bdl y) _, slopesGe_step (subquotient_bot_of_bdl y) _, le_trans ?_ (tail.le_ht y d (by positivity))⟩
  have : Real.exp (((1 + 2 * s / δ) * (n * ht A) - (w + 2 * ε)) / δ) ≤ δ / ε := calc
    _ ≤ Real.exp (-ε / δ) := by gcongr; linear_combination (1 + 2 * s / δ) * lo + s₃
    _ ≤ _ := by rw [neg_div, Real.exp_neg, ← inv_div ε δ]; gcongr; linarith [Real.add_one_le_exp (ε / δ)]
  have sq : (n * ht A) ^ 2 ≤ w ^ 2 := by gcongr
  linear_combination (2 * δ + (w + 2 * ε)) * this + d₁ + h + hi + le + s₂ + s₄ + s * sq + n ^ 2 * ht A * r

end Padded
end SteinbergRankThree.Descent.Heights
