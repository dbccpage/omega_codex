import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Defs

noncomputable section
namespace RankTwoForms.Planes.Acts
open GaussianFoundations Maass Filter Polynomial Topology
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {κ κ' κ'' : Type} [Finite κ] [Finite κ'] [Finite κ''] {L : Lin} (𝒜 : Acts Q R L)
  {a b m : ℝ} {k n : τ → ℕ} {S T : τ → Qbar[X] → Qbar[X]} {f g : τ → Qbar[X]} {x : κ → L.M} {Γ Γ' : L.Sub κ}

variable (κ κ') in
abbrev times (f : τ → Qbar[X]) : L.Map κ κ' := 𝒜.oper κ κ' fun i p => f i * p

theorem mem_deep : x ∈ 𝒜.deep κ a ↔ 𝒜.cut κ a x = 0 := by simp [deep]

theorem ratio_sub_len (z : 0 ≤ a) (l : a ≤ b) : Q.Ratio (fun i => Q.len b i - Q.len a i) (b - a) := by
  simpa [Width.Ratio, Nat.cast_sub (Q.len_mono l _), sub_div] using (Q.ratio_len (z.trans l)).sub (Q.ratio_len z)

variable [PolyClosed R] [Q.Linear] [Ranked L]

@[gcongr] theorem deep_anti (l : a ≤ b) : 𝒜.deep κ b ≤ 𝒜.deep κ a := fun x h => by
  rw [mem_deep] at h ⊢; rw [← min_eq_left l, ← cut_cut, h, map_zero]

@[simp] theorem deep_zero : 𝒜.deep κ 0 = ⊤ := top_unique fun x _ => by
  rw [mem_deep, ← Lin.Sub.mem_bot, ← 𝒜.polys_zero]; exact 𝒜.jet_mem_polys .zero ..

theorem deep_eq_bot (l : Nat.card κ ≤ a) : 𝒜.deep κ a = ⊥ := bot_unique fun x h => by
  rwa [mem_deep, 𝒜.mem_polys.1 (by simp [𝒜.polys_eq_top l]), ← Lin.Sub.mem_bot] at h

theorem rk_deep (z : 0 ≤ a) : rk (𝒜.deep κ a) = Nat.card κ - min a (Nat.card κ) :=
  eq_sub_of_add_eq (𝒜.rk_polys_eq_min (κ := κ) z ▸ Lin.Map.rk_ker_add_range _)

theorem sub_cut_mem (a x) : x - 𝒜.cut κ a x ∈ 𝒜.deep κ a := by simp [mem_deep, cut_cut]

theorem cut_oper_congr (h : IsOper R T) (h' : IsOper R S) (r : Q.Ratio n a) (d : ∀ᶠ i in τ.𝒰, ∀ p, X ^ n i ∣ T i p - S i p) (x) :
    𝒜.cut κ' a (𝒜.oper κ κ' T x) = 𝒜.cut κ' a (𝒜.oper κ κ' S x) := by
  rw [← 𝒜.rem_X_pow r, rem, 𝒜.oper_oper_cut (.cut n) h, 𝒜.oper_oper_cut (.cut n) h']
  refine DFunLike.congr_fun (𝒜.oper_congr ((IsOper.cut n).comp ((IsOper.cut _).comp h)) (d.mono fun i d p => ?_)) x
  rw [cut_cut_eq, cut_cut_eq]
  exact modByMonic_eq_of_dvd_sub (monic_X_pow _) ((pow_dvd_pow _ (min_le_left ..)).trans (d p))

theorem times_mem_deep (p : IsPoly R f) (r : Q.Ratio n a) (d : ∀ i, X ^ n i ∣ f i) (z : 0 ≤ b) (h : x ∈ 𝒜.deep κ b) :
    𝒜.times κ κ' f x ∈ 𝒜.deep κ' (a + b) := by
  rw [mem_deep] at h ⊢
  rw [𝒜.cut_oper_congr (.mul p) ((IsOper.mul p).comp (.cut (Q.len b))) (Q.ratio_add r (Q.ratio_len z)) (.of_forall fun i p => by
    rw [← _root_.mul_sub, pow_add]; exact mul_dvd_mul (d i) (dvd_sub_comm.1 (dvd_modByMonic_sub ..))),
    ← 𝒜.oper_rem_X_pow (.mul p), ← cut_eq, h, map_zero, map_zero]

theorem times_mem_deep' (p : IsPoly R f) (z : 0 ≤ b) (h : x ∈ 𝒜.deep κ b) : 𝒜.times κ κ' f x ∈ 𝒜.deep κ' b := by
  simpa using 𝒜.times_mem_deep (κ' := κ') p (Q.ratio_const 0) (by simp) z h

theorem times_times_sub (p : IsPoly R f) (q : IsPoly R g) (r : Q.Ratio n a) (d : ∀ i, X ^ n i ∣ f i) (x) :
    𝒜.times κ' κ'' f (𝒜.times κ κ' g x) - 𝒜.times κ κ'' (fun i => f i * g i) x ∈ 𝒜.deep κ'' (a + Nat.card κ') := by
  rw [mem_deep, _root_.map_sub, sub_eq_zero, 𝒜.oper_oper_cut (.mul p) (.mul q)]
  refine 𝒜.cut_oper_congr ((IsOper.mul p).comp ((IsOper.cut _).comp (.mul q))) (.mul (p.mul q)) (Q.ratio_add r (Q.ratio_len (Nat.cast_nonneg _)))
    (.of_forall fun i p => ?_) x
  rw [mul_assoc, ← _root_.mul_sub, pow_add, Q.len_nat]; exact mul_dvd_mul (d i) (dvd_modByMonic_sub ..)

theorem times_times_sub' (p : IsPoly R f) (q : IsPoly R g) (x) :
    𝒜.times κ' κ'' f (𝒜.times κ κ' g x) - 𝒜.times κ κ'' (fun i => f i * g i) x ∈ 𝒜.deep κ'' (Nat.card κ') := by
  simpa using 𝒜.times_times_sub (κ' := κ') (κ'' := κ'') p q (Q.ratio_const 0) (by simp) x

theorem raise_mem_deep (z : 0 ≤ a) (z' : 0 ≤ b) (h : x ∈ 𝒜.deep κ b) : 𝒜.raise κ κ' a x ∈ 𝒜.deep κ' (a + b) :=
  𝒜.times_mem_deep (.X_pow (Q.short_len a)) (Q.ratio_len z) (fun _ => dvd_rfl) z' h

theorem range_raise_sup (z : 0 ≤ a) (z' : 0 ≤ m) (l : m ≤ Nat.card κ) : (𝒜.raise κ κ' a).range ⊔ 𝒜.deep κ' (a + m) = 𝒜.deep κ' a := by
  refine le_antisymm (sup_le (Lin.Map.image_le_iff.2 fun x _ => ?_) (𝒜.deep_anti (by linarith))) fun x h => ?_
  · simpa using 𝒜.raise_mem_deep (κ' := κ') (x := x) z le_rfl (by simp)
  have q := IsMonic.X_pow (R := R) (Q.ratio_len z)
  refine Lin.Sub.mem_sup.2 ⟨_, Lin.Map.mem_image.2 ⟨𝒜.oper κ' κ (fun i p => p /ₘ X ^ Q.len a i) x, trivial, rfl⟩, _,
    𝒜.deep_anti (add_le_add_right l a) ?_, add_sub_cancel _ x⟩
  have e : 𝒜.oper κ' κ' (fun i p => p - p %ₘ X ^ Q.len a i) x = x := by
    rw [𝒜.oper_sub .id (.cut _), oper_id, ← rem, ← cut_eq]; simp [𝒜.mem_deep.1 h]
  rw [mem_deep, _root_.map_sub, sub_eq_zero, raise, 𝒜.oper_oper_cut (.mul q.poly) q.quo]
  refine ((𝒜.cut_oper_congr ((IsOper.mul q.poly).comp ((IsOper.cut _).comp q.quo)) (IsOper.id.sub (.cut (Q.len a)))
    (Q.ratio_add (Q.ratio_len z) (Q.ratio_len (Nat.cast_nonneg _))) (.of_forall fun i p => ?_) x).trans (congrArg _ e)).symm
  rw [modByMonic_eq_sub_mul_div p, sub_sub_cancel, ← _root_.mul_sub, pow_add, Q.len_nat]; exact mul_dvd_mul_left _ (dvd_modByMonic_sub ..)

variable {𝒜} in
omit [PolyClosed R] [Q.Linear] [Ranked L] in
theorem IsIdeal.sup (h : 𝒜.IsIdeal Γ) (h' : 𝒜.IsIdeal Γ') : 𝒜.IsIdeal (Γ ⊔ Γ') := fun _ p _ m => by
  obtain ⟨x, a, y, b, rfl⟩ := Lin.Sub.mem_sup.1 m
  exact Lin.Sub.mem_sup.2 ⟨_, h p x a, _, h' p y b, (map_add ..).symm⟩

variable {𝒜} in
omit [PolyClosed R] [Q.Linear] [Ranked L] in
theorem IsIdeal.inf (h : 𝒜.IsIdeal Γ) (h' : 𝒜.IsIdeal Γ') : 𝒜.IsIdeal (Γ ⊓ Γ') := fun _ p x m => ⟨h p x m.1, h' p x m.2⟩

theorem isIdeal_deep (z : 0 ≤ a) : 𝒜.IsIdeal (𝒜.deep κ a) := fun _ p _ => 𝒜.times_mem_deep' p z

omit [PolyClosed R] [Q.Linear] in
theorem isClosed_isIdeal : IsClosed {Γ : L.Sub κ | 𝒜.IsIdeal Γ} := by
  convert isClosed_iInter fun f => isClosed_iInter fun _ : IsPoly R f => isClosed_le continuous_id (𝒜.mul κ f).continuous_preimage
  ext; simp [IsIdeal, SetLike.le_def]

omit [PolyClosed R] [Q.Linear] in
theorem count_eq (Γ : L.Sub κ) (a) : 𝒜.count Γ a = Nat.card κ - rk (Γ ⊔ 𝒜.deep κ a) := by rw [count, excess_of_ge₂ le_top, rk_top]

@[simp] theorem count_zero (Γ : L.Sub κ) : 𝒜.count Γ 0 = 0 := by simp [count]

@[gcongr] theorem count_mono (h : Γ' ≤ Γ) (l : a ≤ b) : 𝒜.count Γ a ≤ 𝒜.count Γ' b := by unfold count; gcongr

omit [PolyClosed R] [Q.Linear] in
theorem count_le_add (Γ Γ' : L.Sub κ) (a) : 𝒜.count Γ a ≤ 𝒜.count Γ' a + exc Γ' Γ :=
  (excess_triangle₄ _ (Γ' ⊔ 𝒜.deep κ a) _).trans (add_le_add_right (excess_sup_right_le ..) _)

omit [PolyClosed R] [Q.Linear] [Ranked L] in
@[gcongr] theorem window_mono (h : Γ ≤ Γ') : 𝒜.window κ' Γ a m ≤ 𝒜.window κ' Γ' a m := by unfold window; gcongr

theorem deep_le_window (z : 0 ≤ a) (z' : 0 ≤ m) : 𝒜.deep κ' m ≤ 𝒜.window κ' Γ a m := fun _ h =>
  Lin.Map.mem_preimage.2 (le_sup_right (a := Γ) (𝒜.raise_mem_deep z z' h))

theorem rk_window (Γ : L.Sub κ) (z : 0 ≤ a) (z' : 0 ≤ m) (l : m ≤ Nat.card κ') :
    rk (𝒜.window κ' Γ a m) = Nat.card κ' - (𝒜.count Γ (a + m) - 𝒜.count Γ a) := by
  rw [window, Lin.Map.rk_preimage, exc, sup_left_comm, 𝒜.range_raise_sup z z' l, count_eq, count_eq]; ring

theorem window_sup_deep (z : 0 ≤ a) (z' : 0 ≤ b) (l : b ≤ m) (l' : m ≤ Nat.card κ') : 𝒜.window κ' Γ a m ⊔ 𝒜.deep κ' b = 𝒜.window κ' Γ a b := by
  refine le_antisymm (sup_le (by unfold window; gcongr) (𝒜.deep_le_window z z')) fun y h => ?_
  obtain ⟨g, hg, d, hd, e⟩ := Lin.Sub.mem_sup.1 (Lin.Map.mem_preimage.1 h)
  have r := Q.ratio_add (Q.ratio_len z) (Q.ratio_len z')
  have q := IsMonic.X_pow (R := R) r
  have p := IsPoly.X_pow (R := R) (Q.short_len a)
  have o := (IsOper.mul (.X_pow (Q.short_len b))).comp q.quo
  refine Lin.Sub.mem_sup.2 ⟨_, Lin.Map.mem_preimage.2 ?_, 𝒜.oper κ κ' (fun i p => X ^ Q.len b i * (p /ₘ X ^ (Q.len a i + Q.len b i))) d, ?_, sub_add_cancel y _⟩
  · rw [_root_.map_sub, ← e, add_sub_assoc]
    refine Lin.Sub.mem_sup.2 ⟨g, hg, _, 𝒜.deep_anti (add_le_add_right l' a) ?_, rfl⟩
    have e : 𝒜.oper κ κ (fun i p => p - p %ₘ X ^ (Q.len a i + Q.len b i)) d = d := by
      rw [𝒜.oper_sub .id (.cut _), oper_id, ← rem, 𝒜.rem_X_pow r]; simp [𝒜.mem_deep.1 hd]
    rw [mem_deep, _root_.map_sub, sub_eq_zero, raise, 𝒜.oper_oper_cut (.mul p) o]
    refine ((𝒜.cut_oper_congr ((IsOper.mul p).comp ((IsOper.cut _).comp o)) (IsOper.id.sub (.cut _))
      (Q.ratio_add (Q.ratio_len z) (Q.ratio_len (Nat.cast_nonneg _))) (.of_forall fun i p => ?_) d).trans (congrArg _ e)).symm
    rw [modByMonic_eq_sub_mul_div p, sub_sub_cancel, pow_add X _ (Q.len b i), mul_assoc, ← _root_.mul_sub, pow_add, Q.len_nat]
    exact mul_dvd_mul_left _ (dvd_modByMonic_sub ..)
  · rw [mem_deep, 𝒜.cut_oper_congr o .zero (Q.ratio_len z') (.of_forall (by simp))]; simp

theorem count_window (Γ : L.Sub κ) (z : 0 ≤ a) (z' : 0 ≤ b) (l : b ≤ m) (l' : m ≤ Nat.card κ') :
    𝒜.count (𝒜.window κ' Γ a m) b = 𝒜.count Γ (a + b) - 𝒜.count Γ a := by
  rw [count_eq, 𝒜.window_sup_deep z z' l l', 𝒜.rk_window Γ z z' (l.trans l'), sub_sub_cancel]

theorem times_mem_window {μ μ' : Type} [Finite μ] [Finite μ'] {Γ' : L.Sub κ'} {y} (h : ∀ ⦃f⦄, IsPoly R f → ∀ x ∈ Γ, 𝒜.times κ κ' f x ∈ Γ')
    (d : 𝒜.deep κ' (Nat.card κ) ≤ Γ') (z : 0 ≤ a) (l : a ≤ b) (z' : 0 ≤ m) (l' : m ≤ Nat.card μ') (p : IsPoly R f) (w : y ∈ 𝒜.window μ Γ a m) :
    𝒜.times μ μ' f y ∈ 𝒜.window μ' Γ' b m := by
  obtain ⟨g, hg, u, hu, e⟩ := Lin.Sub.mem_sup.1 (Lin.Map.mem_preimage.1 w)
  have r := ratio_sub_len (Q := Q) z l
  have q := (IsPoly.X_pow (Q.short_of_ratio r)).mul p
  have h₁ := le_sup_right (a := Γ') (𝒜.deep_anti (add_le_add_right l' b)
    (𝒜.times_times_sub (κ' := μ') (.X_pow (Q.short_len b)) p (Q.ratio_len (z.trans l)) (fun _ => dvd_rfl) y))
  have h₂ := le_sup_left (b := 𝒜.deep κ' (b + m)) (d (𝒜.times_times_sub' q (.X_pow (Q.short_len a)) y))
  have h₃ := le_sup_left (b := 𝒜.deep κ' (b + m)) (h q g hg)
  have h₄ := le_sup_right (a := Γ') (𝒜.deep_anti (a := b + m) (by linarith) (𝒜.times_mem_deep q r (fun _ => dvd_mul_right ..) (by positivity) hu))
  simp only [mul_right_comm _ (f _) (X ^ _), pow_sub_mul_pow _ (Q.len_mono l _)] at h₂
  rw [show 𝒜.times μ κ (fun i => X ^ Q.len a i) y = g + u from e.symm, map_add] at h₂
  rw [window, Lin.Map.mem_preimage]
  convert add_mem (sub_mem h₁ h₂) (add_mem h₃ h₄) using 1
  unfold raise times; abel

variable {𝒜}
namespace IsIdeal
variable (h : 𝒜.IsIdeal Γ)
include h

theorem window (z : 0 ≤ a) (z' : 0 ≤ m) (l : m ≤ Nat.card κ') : 𝒜.IsIdeal (𝒜.window κ' Γ a m) := fun _ p _ =>
  𝒜.times_mem_window h (by simp [𝒜.deep_eq_bot]) z le_rfl z' l p

theorem window_le (z : 0 ≤ a) (l : a ≤ b) (z' : 0 ≤ m) (l' : m ≤ Nat.card κ') : 𝒜.window κ' Γ a m ≤ 𝒜.window κ' Γ b m := fun _ w => by
  simpa [times] using 𝒜.times_mem_window (Γ' := Γ) h (by simp [𝒜.deep_eq_bot]) z l z' l' .one w

theorem count_sub_le (z : 0 ≤ a) (l : a ≤ b) (z' : 0 ≤ m) : 𝒜.count Γ (b + m) - 𝒜.count Γ b ≤ 𝒜.count Γ (a + m) - 𝒜.count Γ a := by
  have l' : m ≤ Nat.card (Fin ⌈m⌉₊) := by simpa using Nat.le_ceil m
  linarith [rk_mono (h.window_le z l z' l'), 𝒜.rk_window Γ z z' l', 𝒜.rk_window Γ (z.trans l) z' l']

end IsIdeal
end RankTwoForms.Planes.Acts
