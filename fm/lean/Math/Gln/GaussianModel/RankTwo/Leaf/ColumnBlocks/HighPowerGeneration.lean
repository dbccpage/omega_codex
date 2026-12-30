import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.SubmoduleValues

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Real

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {A : P → K.Sub Unit} {G : P → ℝ} {Y Y' Z W : K.Mod Unit} {a b : K.Sub Unit}
  {S : Set Site} {k : ℕ} {e h h' s x ε θ : ℝ}

def HasFlag (w : Weight P) (A : P → K.Sub Unit) (k : ℕ) (e h ε : ℝ) (G : P → ℝ) : Prop := ∃ Y : ℕ → K.Mod Unit, Antitone Y ∧ Y 0 = ball 0 ∧
  Y (k + 1) = ⊥ ∧ (∀ l : ℕ, gap w A (Y l) (ball (l * e)) ≤ ε) ∧ G = fun z => ∑ l ∈ range k, val h (Y (l + 1)) (A z)

theorem HasFlag.bdd (f : HasFlag w A k e h ε G) : Bdd G := by obtain ⟨_, -, -, -, -, rfl⟩ := f; fun_prop

theorem HasFlag.mem (f : HasFlag w A k e h ε G) (z) : G z ∈ Set.Icc 0 (k * exc ⊤ (A z)) := by
  obtain ⟨_, -, -, -, -, rfl⟩ := f
  exact ⟨sum_nonneg fun _ _ => exc_nonneg _ _, (sum_le_card_nsmul _ _ _ fun _ _ => val_le ..).trans (by simp)⟩

abbrev omitted (h : ℝ) (Y : K.Mod Unit) (a : K.Sub Unit) : ℝ := exc ⊤ (lead h (Y ⊔ sub a))

theorem omitted_eq (h Y) (a : K.Sub Unit) : omitted h Y a = exc ⊤ a - val h Y a := by rw [val_eq]; simp [exc]

theorem omitted_move (g Y) : omitted h (move g Y) (perm g a) = omitted h Y a := by
  rw [omitted, ← move_sub, ← Hom.map_sup, lead_move]; simp [omitted, exc]

theorem len_le_omitted (Y) (a : K.Sub Unit) (h₀ : 0 ≤ h) (s₀ : 0 ≤ s) : len (ball 0) (Y ⊔ ball s ⊔ sub a) ≤ h * exc ⊤ a + s * omitted h Y a := by
  refine (len_triangle (ball 0) (ball h ⊔ sub a) (Y ⊔ ball s ⊔ sub a)).trans (add_le_add (by simpa using (Column.len_twist_values (ball 0) a h₀).le) ?_)
  rw [len_sup_of_le le_sup_right, sup_right_comm]
  refine (len_mono_right _ (sup_le_sup_left (ball_le_ball (le_add_of_nonneg_right h₀)) _)).trans ?_
  simpa [gens_ball, omitted, exc] using len_sup_twist_le (ball h) (Y ⊔ sub a) s₀

theorem excess_lead_sub_le (l : Y' ≤ Y) (y : Lies S (Y.prod Y')) (z : Lies Sᶜ Z) (o : On S a) (o' : On Sᶜ b) (i : Y * Z ≤ W) :
    exc (lead h (Y ⊔ sub a)) (lead (h + h') (W ⊔ sub (a ⊔ b))) - exc (lead h (Y' ⊔ sub a)) (lead (h + h') (W ⊔ sub (a ⊔ b))) ≤
      (val h Y a - val h Y' a) * omitted h' Z b := by
  have m := inf_le_lead_mul (I := Y ⊔ sub a) (J := Z ⊔ sub b) h h'
  grw [sup_sub_mul_sup_sub, inf_le_left (a := Y * Z ⊔ _), i] at m
  have l : lead h (Y' ⊔ sub a) ≤ lead h (Y ⊔ sub a) := by gcongr
  have p : Indep (lead h (Y ⊔ sub a)) (lead h' (Z ⊔ sub b)) := by sites
  have q : Indep (lead h (Y' ⊔ sub a)) (lead h' (Z ⊔ sub b)) := by sites
  rw [val_eq, val_eq, omitted]
  generalize lead h (Y ⊔ sub a) = V, lead h (Y' ⊔ sub a) = V', lead h' (Z ⊔ sub b) = U, lead (h + h') (W ⊔ sub (a ⊔ b)) = B at *
  have c := rk_sup_add_inf V (V' ⊔ B); have d := rk_sup_add_inf V' (V ⊓ U)
  rw [← sup_assoc, sup_of_le_left l] at c
  rw [← inf_assoc, inf_of_le_left l, p.rk_inf, q.rk_inf] at d
  have := rk_mono (show V' ⊔ V ⊓ U ≤ V ⊓ (V' ⊔ B) by order)
  simp [exc]; linarith

theorem HasFlag.pow [HasLim A] (f : HasFlag w A k e h (ε * x) G) (u : Target w A x) (ε₀ : 0 ≤ ε) (e₀ : 0 ≤ e) (θ₀ : 0 ≤ θ) (θ₁ : θ * k ≤ 1) (h₀ : 0 ≤ h) (m : ℕ) :
    ∃ (E : _) (_ : HasLim E), sampledSystem₂ ⊤ E = sampledSystem₂ ⊤ A ^ m ∧ Target w E (x ^ m) ∧ ∀ s, ∃ Z ≤ ball 0,
      gap w E Z (ball (s * e)) ≤ (2 * k + 2) ^ m * ε * x ^ m ∧ ∀ z, omitted (m * h) Z (E z) ≤ exp (θ * s) * (exc ⊤ (A z) - θ * (1 - θ * k) * G z) ^ m := by
  have x₀ := u.pos
  induction m with
  | zero =>
    refine ⟨fun _ => ⊥, inferInstance, rfl, ⟨by simp, u.mass, by simp⟩, fun s => ?_⟩
    obtain l | l := le_total s 0
    exacts [⟨ball 0, le_rfl, by simpa [gap_of_le (ball_le_ball (mul_nonpos_of_nonpos_of_nonneg l e₀))], by simp [omitted, (exp_pos _).le]⟩,
      ⟨⊥, bot_le, by simpa, by simp [omitted, mul_nonneg θ₀ l]⟩]
  | succ m ih =>
    obtain ⟨⟨Y, anti, y₀, y₁, v, rfl⟩, E, _, eq, t, ih⟩ := And.intro f ih
    obtain ⟨g, S, c, o, y, o', -, eq'⟩ := exists_apart A E Y Y
    have b (l) : Y l ≤ ball 0 := y₀ ▸ anti l.zero_le
    refine ⟨_, inferInstance, by rw [eq', eq, pow_succ'], pow_succ' x m ▸ (t.copy g).sup o' o u, fun s => ?_⟩
    have (l : ℕ) : ∃ Z ≤ ball 0, Lies Sᶜ Z ∧ gap w (fun z => perm g (E z)) Z (ball ((s - l) * e)) ≤ (2 * k + 2) ^ m * ε * x ^ m ∧
        ∀ z, omitted (m * h) Z (perm g (E z)) ≤ exp (θ * (s - l)) * (exc ⊤ (A z) - θ * (1 - θ * k) * ∑ l ∈ range k, val h (Y (l + 1)) (A z)) ^ m := by
      obtain ⟨Z, i, p, q⟩ := ih (s - l)
      obtain ⟨f, e, d⟩ := exists_move_off c o' fun _ : Unit => move g Z
      refine ⟨_, by simpa, d (), by rwa [gap_fixed e, gap_move_ball], fun z => (q z).trans_eq' ?_⟩
      rw [← e, omitted_move, omitted_move]
    choose Z i z p q using this
    have i (l) : Y l * Z l ≤ ball 0 := by have := y l; have := z l; simpa using mul_le_ball (b l) (i l)
    refine ⟨(range (k + 1)).sup fun l => Y l * Z l, Finset.sup_le fun l _ => i l, ?_, fun a => ?_⟩
    · refine (gap_finsetSup_le (x := 2 * ((2 * k + 2) ^ m * ε * x ^ (m + 1))) i fun l _ => ?_).trans_eq (by simp; ring)
      have r := (t.copy g).gap_mul o' o u (Y l) (ball (l * e)) (Z l) (ball ((s - l) * e)) (by sites [y l]) (by sites [z l]) (by within [b l]) (by within [‹∀ l, Z l ≤ _› l])
      rw [ball_mul_eq, twist_ball, ← add_mul, add_sub_cancel] at r
      have := le_mul_of_one_le_left (show 0 ≤ ε * x ^ (m + 1) by positivity) (one_le_pow₀ (n := m) (show (1 : ℝ) ≤ 2 * k + 2 by norm_cast; omega))
      grw [r, p, v]; rw [pow_succ] at this ⊢; linarith
    have c₀ := (exc_nonneg _ _).trans (q 0 a)
    rw [Nat.cast_zero, sub_zero] at c₀
    rw [pow_succ, ← mul_assoc, Nat.cast_succ, add_one_mul, add_comm _ h]
    set c := exp (θ * s) * _ ^ m
    let d (l) := exc (lead h (Y l ⊔ sub (A a))) (lead (h + m * h) ((range (k + 1)).sup (fun l => Y l * Z l) ⊔ sub (A a ⊔ perm g (E a))))
    have step (l) (le : l ≤ k) : d l - d (l + 1) ≤ (val h (Y l) (A a) - val h (Y (l + 1)) (A a)) * (c * (1 - θ * (1 - θ * k) * l)) := by
      refine (excess_lead_sub_le (anti l.le_succ) (by sites [y l, y (l + 1)]) (z l) (o a) (o' a) (le_sup (f := fun l => Y l * Z l) (by grind))).trans
        (mul_le_mul_of_nonneg_left ((q l a).trans ?_) (sub_nonneg.2 (val_mono le_rfl (anti l.le_succ) _)))
      rw [mul_sub θ s, sub_eq_add_neg (θ * s), exp_add, mul_right_comm]
      have n : 0 ≤ θ * l := by positivity
      have : θ * l ≤ θ * k := by gcongr
      have := le_of_abs_le (abs_exp_sub_one_sub_id_le (x := -(θ * l)) (by rw [abs_neg, abs_of_nonneg n]; linarith))
      exact mul_le_mul_of_nonneg_left (by nlinarith) c₀
    have sum (j) (le : j ≤ k) : d 0 - d (j + 1) ≤ c * (val h (Y 0) (A a) - θ * (1 - θ * k) * ∑ l ∈ range j, val h (Y (l + 1)) (A a) -
        val h (Y (j + 1)) (A a) * (1 - θ * (1 - θ * k) * j)) := by
      induction j with
      | zero => simpa [mul_comm] using step 0 le
      | succ j ih => have := step _ le; rw [sum_range_succ]; push_cast at this ⊢; linarith [ih (by omega)]
    have : d (k + 1) = 0 := by simp only [d, y₁, bot_sup_eq, lead_sub]; exact excess_eq_zero₂.2 ((red.mono le_sup_left).trans (red_le_lead ..))
    have t : lead h (Y 0 ⊔ sub (A a)) = ⊤ := lead_eq_top.2 (y₀ ▸ le_sup_of_le_left (ball_le_ball h₀))
    have sum := sum k le_rfl
    rw [this] at sum
    simpa [d, t, y₁, val, omitted, show exc ⊤ (red (A a)) = exc ⊤ (A a) by simp [exc]] using sum

theorem Target.pow (u : Target w A x) {f} (b : Bdd f) : ∀ m : ℕ, (w fun z => exc ⊤ (A z) ^ m * f z) = x ^ m * w f
  | 0 => by simp
  | m + 1 => by simp only [pow_succ', mul_assoc]; rw [u.mul (by fun_prop), pow u b m]

theorem Target.mean_le (u : Target w A x) {f : P → ℝ} {c g γ : ℝ} {m : ℕ} (b : Bdd f) (b' : Bdd G) (γ₀ : 0 < γ) (c₀ : 0 ≤ c) (θ₀ : 0 ≤ θ)
    (θ₁ : θ * g ≤ 1) (p : ∀ z, θ * G z ≤ exc ⊤ (A z)) (l : ∀ z, f z ≤ exc ⊤ (A z) ^ m) (k : ∀ z, f z ≤ c * (exc ⊤ (A z) - θ * G z) ^ m)
    (q : (w fun z => ((g + γ) * exc ⊤ (A z) - G z)⁺) ≤ ε * γ * x) : w f ≤ (c * (1 - θ * g) ^ m + ε) * x ^ m := by
  have x₀ := u.pos
  have := w.mono (f := fun z => exc ⊤ (A z) * f z) (g := fun z => exc ⊤ (A z) ^ m * (c * (1 - θ * g) ^ m * exc ⊤ (A z) + ((g + γ) * exc ⊤ (A z) - G z)⁺ / γ))
    fun z => by
      have r := exc_nonneg ⊤ (A z); have := sub_nonneg.2 θ₁; have := sub_nonneg.2 (p z)
      obtain h | h := le_total (G z) (g * exc ⊤ (A z))
      · grw [l z, mul_comm]; gcongr
        exact le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ γ₀).2 ((le_posPart _).trans' (by linarith)))
      · grw [k z, show exc ⊤ (A z) - θ * G z ≤ exc ⊤ (A z) * (1 - θ * g) by nlinarith, ← posPart_nonneg, mul_pow]; apply le_of_eq; ring
  rw [u.mul b, u.pow (by fun_prop), w.map_add, w.const_mul, w.div_const, u.mean] at this
  have t := sub_nonneg.2 θ₁
  grw [q, u.mass] at this
  exact le_of_mul_le_mul_left (this.trans_eq (by field_simp)) x₀

end RankTwoForms.Leaf.Near
