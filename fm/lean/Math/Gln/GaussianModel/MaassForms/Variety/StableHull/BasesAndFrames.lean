import Gln.GaussianModel.MaassForms.Variety.StableHull.Existence

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι} {X T V : ∀ n, Sys (Ω n)}
  {a b d : ι → ℝ} {κ : I → ℝ} {c ε Λ : ℝ} {α : Type}

namespace Stable

theorem tendsto_inv {k : I → ℕ} (t : Tendsto k 𝓕.𝒰 atTop) : Tendsto (fun n => 1 / (k n + 1 : ℝ)) 𝓕.𝒰 (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.comp t

theorem tendsto_diag {f : ℕ → I → ℝ} {g : ℕ → ℝ} (h : ∀ m, Tendsto (f m) 𝓕.𝒰 (𝓝 (g m))) (t : Tendsto g atTop (𝓝 c)) :
    ∀ᶠ k in 𝓕.slow, Tendsto (fun n => f (k n) n) 𝓕.𝒰 (𝓝 c) := by
  filter_upwards [slow_tendsto, slow_of_eventually (.of_forall fun m => Metric.tendsto_nhds.1 (h m) (1 / (m + 1)) (by positivity))] with k tk h
  exact (t.comp tk).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) (h.mono fun _ h => (dist_comm ..).trans_le h.le) (tendsto_inv tk))

theorem box_diag {X : ℕ → ∀ n, Sys (Ω n)} {a : ℕ → ι → ℝ} (h : ∀ᶠ m in atTop, 𝓕.Box (X m) (a m)) (t : ∀ i, Tendsto (a · i) atTop (𝓝 (b i))) :
    ∀ᶠ k in 𝓕.slow, 𝓕.Box (fun n => X (k n) n) b := by
  classical
  filter_upwards [slow_tendsto, slow_of_eventually (h.mono fun m h => h (1 / (m + 1)) (by positivity))] with k tk h
  obtain ⟨V, v⟩ := Filter.skolem.1 h
  refine box_of_factors (even_of_isBox (V := V) (d := fun n => a (k n)) (fun i => (t i).comp tk) fun ε e => ?_) (v.mono fun _ h => h.2)
  filter_upwards [v, (tendsto_inv tk).eventually_le_const e] with n v l using v.1.mono (mul_le_mul_of_nonneg_right l (𝓕.unit_pos n).le) l

theorem absorbed_diag {X : ℕ → ∀ n, Sys (Ω n)} {κ : ℕ → I → ℝ} (h : ∀ m, 𝓕.Absorbed (X m) (κ m)) (p : ∀ m n, 0 < κ m n) :
    ∀ᶠ k in 𝓕.slow, 𝓕.Absorbed (fun n => X (k n) n) fun n => κ (k n) n := by
  filter_upwards [slow_tendsto, slow_of_eventually (.of_forall fun m => h m (1 / (m + 1)) (by positivity))] with k tk h ε e
  filter_upwards [h, (tendsto_inv tk).eventually_le_const e] with n ⟨V, t, t0, v, h⟩ l
  have := mul_pos (p (k n) n) (Finset.prod_pos (s := .univ) fun i _ => t0 i)
  exact ⟨V, t, t0, v.mono (mul_le_mul_of_nonneg_right l (𝓕.unit_pos n).le) l, h.trans (by gcongr ?_ + ?_ * _; rfl)⟩

theorem box_pow (v : 𝓕.Box V a) (m : ℕ) : 𝓕.Box (V ^ m) fun i => m * a i := by
  induction m with
  | zero => simpa [Pi.zero_def] using Box.one
  | succ m h => simpa [pow_succ, add_mul, Pi.add_def] using h.mul v

theorem exists_roots (𝓕 : Varieties Ω ι) (p : ∀ i, 0 < a i) :
    ∃ B : ℕ → ∀ n, Sys (Ω n), ∀ j, 𝓕.Box (B j) (fun i => a i / 2 ^ j) ∧ ∀ᶠ n in 𝓕.𝒰, B 0 n = B j n ^ 2 ^ j := by
  choose W w using fun m : ℕ => 𝓕.exists_box (a := fun i => a i / 2 ^ m) fun i => div_nonneg (p i).le (by positivity)
  have h (j : ℕ) : ∀ᶠ m in atTop, 𝓕.Box (W m ^ 2 ^ (m - j)) fun i => a i / 2 ^ j := by
    filter_upwards [eventually_ge_atTop j] with m l
    obtain ⟨m, rfl⟩ := exists_add_of_le l
    convert box_pow (w _) _ using 2
    simp [pow_add]; field_simp
  obtain ⟨k, tk, h⟩ := (slow_tendsto.and (eventually_countable_forall.2 fun j => box_diag (h j) fun _ => tendsto_const_nhds)).exists
  refine ⟨_, fun j => ⟨h j, (tk.eventually_ge_atTop j).mono fun n l => ?_⟩⟩
  simp [← pow_mul, ← pow_add, l]

theorem exists_terms (v : 𝓕.Box V a) : ∃ W : ∀ n, ι → Sys (Ω n), (∀ᶠ n in 𝓕.𝒰, ∏ i, W n i = V n) ∧
    ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Height.IsBox (𝓕.term n).height (W n) (fun i => a i * 𝓕.unit n) (ε * 𝓕.unit n) ε := by
  obtain ⟨W, w⟩ := exists_diagonal_pos v fun {_ _ n _} _ l h => ⟨h.1.mono (mul_le_mul_of_nonneg_right l (𝓕.unit_pos n).le) l, h.2⟩
  exact ⟨W, (w 1 one_pos).mono fun _ h => h.2, fun ε e => (w ε e).mono fun _ h => h.1⟩

variable [∀ n, Complete (Ω n)]

theorem le_hullIn_mul (t : 𝓕.IsPad T κ a) (v : 𝓕.Box V b) (p : ∀ i, 0 < b i) (e : ∀ᶠ n in 𝓕.𝒰, T n * V n = X n) (x : 𝓕.Even X d)
    (h : 𝓕.Absorbed X κ) : ∏ i, b i ≤ 𝓕.hullIn X κ (∏ i, d i) := by
  obtain ⟨W, e', w⟩ := exists_terms v
  have a0 := Finset.prod_pos (s := .univ) fun i _ => t.pos i
  have r := Finset.prod_pos (s := .univ) fun i _ => div_pos (p i) (t.pos i)
  refine le_of_forall_pos_le_add fun ε e0 => ?_
  obtain ⟨Λ, l, y⟩ := yomdin .univ (t := fun _ => b) t.box.even.over t.unit_pos a0 t.full (fun i _ => t.pos i) (fun i _ => t.box.even.tilt_le i)
    (fun _ i _ => p i) w (div_pos e0 r)
  rw [hullIn_congr (Y := X) (by filter_upwards [e, e'] with n e e'; rw [e', e]) (.of_forall fun _ => rfl), hullIn_unit x.over t.unit_pos r l.le,
    le_div_iff₀ r, sub_mul, div_mul_cancel₀ _ r.ne'] at y
  have := (hullIn_mono x.over t.unit_pos (mul_pos l r).le (le_max_left _ _)).trans_eq (h.even t.unit_pos x (le_max_right _ _))
  have := y.trans this
  rw [Finset.prod_div_distrib, mul_div_cancel₀ _ a0.ne'] at this
  linarith

end Stable
open Stable
variable [∀ n, Complete (Ω n)]

theorem exists_base [Countable α] {X : α → ∀ n, Sys (Ω n)} (x : ∀ j, 𝓕.Over (X j)) :
    ∃ O κ, 𝓕.Box O 0 ∧ (∀ n, 0 < κ n) ∧ (∀ j, 𝓕.Absorbed (O * X j) κ) ∧ ∀ j a, 𝓕.Box (X j) a → (∀ i, 0 < a i) → 𝓕.IsPad (O * X j) κ a := by
  choose T κ t h using fun m : ℕ => exists_isPad x (a := fun _ => 1 / (m + 1)) fun _ => by positivity
  have p m := (t m).unit_pos
  have full (j) (a) (v : 𝓕.Box (X j) a) (a0 : ∀ i, 0 < a i) :
      ∀ᶠ k in 𝓕.slow, 𝓕.hullIn (fun n => T (k n) n * X j n) (fun n => κ (k n) n) (∏ i, a i) = ∏ i, a i := by
    have o m := (t m).box.even.over.mul (x j)
    have l := Finset.prod_nonneg (s := .univ) fun i _ => (a0 i).le
    refine (tendsto_diag (fun m => tendsto_hullIn (o m) (p m) l) ?_).mono fun _ => 𝓕.lim_eq
    have : Tendsto (fun m : ℕ => ∏ i, a i + ∏ i, a i - ∏ i, (1 / (m + 1) + a i)) atTop (𝓝 (∏ i, a i + ∏ i, a i - ∏ i, (0 + a i))) :=
      (tendsto_finsetProd _ fun i _ => tendsto_one_div_add_atTop_nhds_zero_nat.add_const _).const_sub _
    simp only [zero_add, add_sub_cancel_right] at this
    refine this.squeeze tendsto_const_nhds (fun m => ?_) fun m => hullIn_le (o m) (p m) l
    have h₁ := le_hullIn_mul (t m) v a0 (.of_forall fun _ => rfl) ((t m).box.mul v).even (h m j).1
    have h₂ := hullIn_le_add (o m) (p m) l (Λ' := ∏ i, (1 / (m + 1) + a i))
      (by gcongr with i; exacts [fun i _ => (a0 i).le, le_add_of_nonneg_left (by positivity)])
    simp only [Pi.add_apply, Pi.mul_def] at h₁ h₂ ⊢
    linarith
  obtain ⟨k, b, ab, f⟩ := ((box_diag (b := 0) (.of_forall fun m => (t m).box) fun _ => tendsto_one_div_add_atTop_nhds_zero_nat).and
    ((eventually_countable_forall.2 fun j => absorbed_diag (fun m => (h m j).1) p).and (eventually_countable_forall.2 fun j =>
      eventually_imp_distrib_left.2 fun v => eventually_imp_distrib_left.2 (full j (𝓕.deg (X j)) v)))).exists
  refine ⟨_, _, b, fun n => p (k n) n, ab, fun j a v a0 => ?_⟩
  obtain rfl := v.even.deg_eq
  exact ⟨a0, fun n => p _ n, by simpa using b.mul v, f j v a0, ab j⟩

theorem exists_pad [Countable α] {X : α → ∀ n, Sys (Ω n)} (x : ∀ j, 𝓕.Over (X j)) (p : ∀ i, 0 < a i) :
    ∃ T : 𝓕.Pad, T.width = a ∧ ∀ j, 𝓕.Absorbed (T.sys * X j) T.κ := by
  choose B b e using exists_roots 𝓕 p
  obtain ⟨O, κ, -, k, ab, h⟩ := exists_base (X := Sum.elim B fun j => B 0 * X j)
    (Sum.rec (fun j => (b j).even.over) fun j => (b 0).even.over.mul (x j))
  have t (j) : 𝓕.IsPad (O * B j) κ fun i => a i / 2 ^ j := h (.inl j) _ (b j) fun i => div_pos (p i) (by positivity)
  have t0 : 𝓕.IsPad (O * B 0) κ a := by simpa using t 0
  refine ⟨⟨_, κ, a, t0, fun {V c} v h => ?_⟩, rfl, fun j => by simpa [mul_assoc] using ab (.inr j)⟩
  have q (i) : 0 < a i + c i := add_pos_of_pos_of_nonneg (p i) (v.even.nonneg i)
  have w := t0.box.mul v
  refine ⟨q, k, w, (hullIn_le w.even.over k (Finset.prod_nonneg fun i _ => (q i).le)).antisymm ?_, h⟩
  have : Tendsto (fun j : ℕ => ∏ i, (a i + c i - a i / 2 ^ j)) atTop (𝓝 (∏ i, (a i + c i - 0))) :=
    tendsto_finsetProd _ fun i _ => (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_sub _
  simp only [sub_zero] at this
  refine le_of_tendsto this ((eventually_ne_atTop 0).mono fun j j0 => le_hullIn_mul (V := B j ^ (2 ^ j - 1) * V) (t j) ?_ (fun i => ?_) ?_ w.even h)
  · convert (box_pow (b j) _).mul v using 2
    simp; field_simp; ring
  · linarith [div_lt_self (p i) (one_lt_pow₀ one_lt_two j0), v.even.nonneg i]
  · filter_upwards [e j] with n e
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [e, ← mul_assoc, mul_assoc (O n), mul_pow_sub_one (by positivity)]

end
end Maass.Varieties
