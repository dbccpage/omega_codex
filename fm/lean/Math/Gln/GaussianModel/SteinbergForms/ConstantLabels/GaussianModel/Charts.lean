import Gln.GaussianModel.SteinbergForms.ConstantLabels.GaussianModel.Codes

noncomputable section

namespace SteinbergForms.Labels

open RamanujanBound RamanujanBound.Entropy RamanujanBound.Gauss Real Finset Filter Topology Function

variable {Ω E : Type} (A : Type) [Fintype Ω] [Fintype E] [Fintype A] {e : E → Inc Ω}

def bits : ℝ := logb 2 (Fintype.card A)

def digits (c : ℕ) (i : Inc Ω) : ℕ := ⌊i.H / bits A * c⌋₊

variable [Nontrivial A]

theorem bits_pos : 0 < bits A := logb_pos one_lt_two (Nat.one_lt_cast.2 Fintype.one_lt_card)

theorem digits_le (c : ℕ) (i : Inc Ω) : bits A * digits A c i ≤ c * i.H := by
  have := bits_pos A; have := i.H_nonneg
  grw [digits, Nat.floor_le (by positivity)]; exact le_of_eq (by field_simp)

theorem tendsto_digits (i : Inc Ω) : Tendsto (fun c : ℕ => bits A / c * digits A c i) atTop (𝓝 i.H) := by
  have := bits_pos A
  convert ((tendsto_nat_floor_mul_div_atTop (div_nonneg i.H_nonneg this.le)).comp tendsto_natCast_atTop_atTop).const_mul (bits A) using 2
  · simp only [comp_apply, digits]; ring
  · field_simp

variable [Nonempty Ω] [AddCommGroup A]

theorem eventually_chart (h : IsFrame e ⊤) {δ : ℝ} (pos : 0 < δ) : ∀ᶠ c : ℕ in atTop, ∀ (τ : Type) [Fintype τ] [DecidableEq τ]
    (j : (Σ k, Fin (digits A c (e k))) ↪ τ), Fintype.card (Fin c → Ω) = Fintype.card (τ → A) → ∃ γ : (Fin c → Ω) ≃ (τ → A),
      ∀ s P, Builds (e '' s) P → gap (fun x (p : {p : Σ k, Fin (digits A c (e k)) // p.1 ∈ s}) => γ x (j p)) (fun x i => P.val (x i)) ≤ δ * c := by
  classical
  have := Fintype.ofFinite (Var Ω)
  have b := bits_pos A
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt pos (4 * (Fintype.card (Inc Ω) * bits A + bits Ω))
  obtain ⟨m, many⟩ := exists_lt_nsmul (pow_pos ε0 2) 1
  let B (c : ℕ) (i : Inc Ω) := (Fin (digits A c i) → A) × (Fin (⌈ε * c⌉₊ + 1) → A)
  have rare := tendsto_finsetSum univ fun (i : Inc Ω) _ => tendsto_unlikely i.1.val i.2.val (r := i.H + ε * bits A)
    (by rw [Var.given_eq, Var.of_val, Var.of_val, sup_comm]; exact lt_add_of_pos_right i.H (by positivity)) (N := fun c => Fintype.card (B c i)) fun c => by
      rw [← le_logb_iff_rpow_le one_lt_two (by positivity)]
      simp only [B, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add, Nat.cast_pow, logb_pow, ← bits.eq_1]; push_cast
      have : i.H / bits A * c + ε * c ≤ digits A c i + (⌈ε * c⌉₊ + 1) := by unfold digits; linarith [Nat.le_ceil (ε * c), Nat.lt_floor_add_one (i.H / bits A * c)]
      exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_right this b.le)
  filter_upwards [rare.eventually_le_const (u := ε) (by simpa), (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 small)).eventually_ge_atTop
    (8 * (Fintype.card (Inc Ω) * bits A) + 2 * logb 2 (m + 1) + 6 * √(ε + ε))] with c rare large τ _ _ j card
  choose d code using fun i : Inc Ω => exists_code (fun (x : Fin c → Ω) n => i.1.val (x n)) (fun x n => i.2.val (x n)) (B c i)
  let bad (x : Fin c → Ω) := ∃ i : Inc Ω, Unlikely (fun (x : Fin c → Ω) n => i.1.val (x n)) (fun x n => i.2.val (x n)) (Fintype.card (B c i)) x
  have builds {s P x y} (h : Builds s P) (a : ¬bad x) (b : ¬bad y) : (∀ i ∈ s, d i x = d i y) ↔ ∀ n, P.val (x n) = P.val (y n) := by
    induction h with
    | empty => simp
    | insert i _ l ih =>
      simp only [Var.val_sup, forall_and]
      rw [Set.forall_mem_insert, ih, and_comm]
      exact and_congr_right fun k => (code i x y (not_exists.1 a i) (not_exists.1 b i) (funext fun n => Var.le_def.1 l _ _ (k n))).trans funext_iff
  let D (x) : τ → A := extend j (fun p => (d (e p.1) x).1 p.2) 0
  have key {s P x y} (h : Builds (e '' s) P) (a : ¬bad x) (b : ¬bad y) (k : (fun i => (d i x).2) = fun i => (d i y).2) :
      (∀ p : Σ k, Fin (digits A c (e k)), p.1 ∈ s → D x (j p) = D y (j p)) ↔ ∀ n, P.val (x n) = P.val (y n) := by
    rw [← builds h a b, Set.forall_mem_image]; simp only [D, j.injective.extend_apply]
    exact ⟨fun h i m => Prod.ext (funext fun n => h ⟨i, n⟩ m) (congrFun k _), fun h p m => by rw [h m]⟩
  obtain ⟨γ, near⟩ := exists_repair card (D := D) (extra := fun x i => (d i x).2) (bad := bad) (fun x y a b k l =>
    funext fun n => Var.val_top.1 ((key (s := .univ) (by simpa using h.builds) a b l).1 (fun _ _ => congrFun k _) n)) ε0 (m := m)
    (by simpa using many) ((probability_exists_le_sum _).trans rare)
  refine ⟨γ, fun s P h => (near (.mk' (fun z (p : {p : Σ k, Fin (digits A c (e k)) // p.1 ∈ s}) => z (j p)) fun _ _ => rfl) _ fun x y a b k =>
    (funext_iff.trans Subtype.forall).trans ((key h a b k).trans funext_iff.symm)).trans ?_⟩
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, logb_pow, ← bits.eq_1, Nat.cast_add, Nat.cast_one]
  grw [Nat.ceil_lt_add_one (by positivity)]; linarith

end SteinbergForms.Labels
