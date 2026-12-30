import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Defs

noncomputable section

namespace SteinbergRankThree.Hodge.Family
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hulls

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓢} (𝓕 : Family V 𝓢) {f g : ℕ → ℝ} {a b σ τ Λ : ℝ} {k k' : ℕ → ℕ}
  {X Y X' Y' Z K K' : ℕ → Sys Ω} {N A A' C : ℕ → Ω.Sub Unit}

theorem lim_eq (h : Tendsto f 𝓕.𝒰 (𝓝 a)) : 𝓕.lim f = a := h.limUnder_eq

@[simp] theorem lim_const (a : ℝ) : 𝓕.lim (fun _ => a) = a := 𝓕.lim_eq tendsto_const_nhds

theorem tendsto_lim (h : ∀ᶠ n in 𝓕.𝒰, f n ∈ Set.Icc a b) : Tendsto f 𝓕.𝒰 (𝓝 (𝓕.lim f)) := by
  obtain ⟨x, -, t⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝓕.𝒰.map f) h
  exact tendsto_nhds_limUnder ⟨x, t⟩

theorem lim_mem (h : ∀ᶠ n in 𝓕.𝒰, f n ∈ Set.Icc a b) : 𝓕.lim f ∈ Set.Icc a b := isClosed_Icc.mem_of_tendsto (𝓕.tendsto_lim h) h

theorem lim_congr (h : ∀ᶠ n in 𝓕.𝒰, f n = g n) : 𝓕.lim f = 𝓕.lim g := congrArg Filter.lim (map_congr h)

@[simps] def ofUnit (V : Variety Ω) (u : ℕ → ℝ) (p : ∀ n, 0 < u n) (t : Tendsto u atTop atTop) : Family V :=
  ⟨hyperfilter ℕ, u, p, t.mono_left Nat.hyperfilter_le_atTop, Nat.hyperfilter_le_atTop, Nat.hyperfilter_le_atTop (t.eventually_ge_atTop 1), inferInstance⟩

@[simps] def single (sharp : V.IsSharp) : Family V (𝓟 (.Ioi 0)) :=
  ⟨hyperfilter ℕ, fun _ => 1, fun _ => one_pos, by simp, Nat.hyperfilter_le_atTop, by simp, ⟨.inr ⟨sharp, rfl⟩⟩⟩

theorem unit_scale (p : ∀ n, 0 < k n) (n) : (𝓕.scale k).unit n = 𝓕.unit n * k n := by
  rw [scale_unit, max_eq_left (Nat.one_le_cast.2 (p n))]

theorem unit_le_scale (k n) : 𝓕.unit n ≤ (𝓕.scale k).unit n := le_mul_of_one_le_right (𝓕.unit_pos n).le (le_max_right ..)

@[simp] theorem scale_one : 𝓕.scale 1 = 𝓕 := by simp [scale]

theorem scale_scale (p : ∀ n, 0 < k n) (p' : ∀ n, 0 < k' n) : (𝓕.scale k).scale k' = 𝓕.scale (k * k') := by
  have : ((𝓕.scale k).scale k').unit = (𝓕.scale (k * k')).unit := funext fun n => by
    rw [unit_scale _ p', unit_scale _ p, unit_scale (k := k * k') _ fun n => Nat.mul_pos (p n) (p' n)]; simp [mul_assoc]
  unfold scale at this ⊢
  congr 1

def Sourced (X : ℕ → Sys Ω) : Prop := ∀ᶠ n in 𝓕.𝒰, V.const (X n).source

variable {𝓕}

@[simp] theorem slow_scale : (𝓕.scale k).slow = 𝓕.slow := rfl
@[simp] theorem over_scale : (𝓕.scale k).Over X ↔ 𝓕.Over X := .rfl
@[simp] theorem covers_scale : (𝓕.scale k).Covers X Y ↔ 𝓕.Covers X Y := .rfl
@[simp] theorem incl_scale : (𝓕.scale k).Incl X Y ↔ 𝓕.Incl X Y := .rfl
@[simp] theorem positivePartCovers_scale {α : Type} {s : Finset α} {c X} : (𝓕.scale k).PositivePartCovers s c X ↔ 𝓕.PositivePartCovers s c X := .rfl
@[simp] theorem hasShare_scale : (𝓕.scale k).HasShare K X σ ↔ 𝓕.HasShare K X σ := ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

@[simp] theorem Over.one : 𝓕.Over 1 := .of_forall fun _ => .one
theorem Over.mul (x : 𝓕.Over X) (y : 𝓕.Over Y) : 𝓕.Over (X * Y) := (x.and y).mono fun _ h => h.1.mul h.2
theorem Over.pows (x : 𝓕.Over X) (k : ℕ → ℕ) : 𝓕.Over fun n => X n ^ k n := Eventually.mono x fun _ h => h.pow _
theorem Over.pow (x : 𝓕.Over X) (m : ℕ) : 𝓕.Over (X ^ m) := x.pows fun _ => m
theorem Over.congr (x : 𝓕.Over X) (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.Over Y := (x.and e).mono fun _ h => h.2 ▸ h.1
theorem Over.sourced (x : 𝓕.Over X) : 𝓕.Sourced X := Eventually.mono x fun _ h => h.source

theorem Over.prod {α : Type*} {s : Finset α} {X : α → ℕ → Sys Ω} (h : ∀ a ∈ s, 𝓕.Over (X a)) : 𝓕.Over (∏ a ∈ s, X a) :=
  Finset.prod_induction _ 𝓕.Over (fun _ _ => .mul) .one h

theorem Over.mix {α : Type} [Fintype α] {Y : α → ℕ → Sys Ω} {w : ℕ → α → ℝ} (h : ∀ᶠ n in 𝓕.𝒰, (X n).IsMix V.const (w n) (Y · n))
    (y : ∀ a, 𝓕.Over (Y a)) : 𝓕.Over X := by filter_upwards [h, eventually_all.2 y] with n h using h.over V.le

theorem Over.diagonal {X : ℕ → ℕ → Sys Ω} (x : ∀ᶠ j in atTop, 𝓕.Over (X j)) : ∀ᶠ k in 𝓕.slow, 𝓕.Over fun n => X (k n) n :=
  slow_of_eventually (p := fun j n => (X j n).Over V.const V.field) x

theorem Sourced.mul (x : 𝓕.Sourced X) (y : 𝓕.Sourced Y) : 𝓕.Sourced (X * Y) := (x.and y).mono fun _ h => Sys.source_mem_mul h.1 h.2

theorem sourced_sys : (𝓕.Sourced fun n => sys (N n) (A n)) ↔ ∀ᶠ n in 𝓕.𝒰, V.const (N n) := by simp [Sourced]

theorem exists_hasShare (h : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub V.const (X n)) : ∃ σ, 𝓕.HasShare K X σ := ⟨_, h, 𝓕.tendsto_lim (a := 0) (b := 1)
  (h.mono fun _ h => ⟨div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _), div_le_one_of_le₀ h.rank_le (Sys.rank_nonneg _)⟩)⟩

theorem hasShare_sys (c : ∀ᶠ n in 𝓕.𝒰, V.const (C n) ∧ C n ≤ N n) (share : Tendsto (fun n => exc (C n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ)) :
    𝓕.HasShare (fun n => sys (C n) (A n)) (fun n => sys (N n) (A n)) σ := ⟨c.mono fun n c => Sys.isSub_sys c.1 c.2 (A n), by simpa⟩

namespace HasShare

theorem refl (x : 𝓕.Over X) : 𝓕.HasShare X X 1 :=
  ⟨Eventually.mono x fun _ h => .refl h.source, tendsto_const_nhds.congr' (Eventually.mono x fun _ h => (div_self h.pos.ne').symm)⟩

variable (h : 𝓕.HasShare K X σ)
include h

theorem sourced : 𝓕.Sourced K := h.sub.mono fun _ h => h.source
theorem nonneg : 0 ≤ σ := ge_of_tendsto' h.share fun _ => div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _)
theorem le_one : σ ≤ 1 := le_of_tendsto h.share (h.sub.mono fun _ h => div_le_one_of_le₀ h.rank_le (Sys.rank_nonneg _))

theorem «over» (x : 𝓕.Over X) (p : 0 < σ) : 𝓕.Over K := by
  filter_upwards [h.sub, x, h.share.eventually_const_lt p] with n h x p using h.over x ((div_pos_iff_of_pos_right x.pos).1 p)

theorem trans (h' : 𝓕.HasShare X Y τ) : 𝓕.HasShare K Y (σ * τ) :=
  ⟨(h.sub.and h'.sub).mono fun _ h => h.1.trans h.2, (h.share.mul h'.share).congr' (h.sub.mono fun n h => by
    dsimp only
    rw [← mul_div_assoc, div_mul_cancel_of_imp fun e => (e ▸ h.rank_le).antisymm (Sys.rank_nonneg _)])⟩

theorem mul_right (z : 𝓕.Over Z) : 𝓕.HasShare (K * Z) (X * Z) σ :=
  ⟨(h.sub.and z).mono fun _ h => h.1.mul_right h.2.source, h.share.congr' (Eventually.mono z fun n z => by simp [mul_div_mul_right _ _ z.pos.ne'])⟩

theorem mul_left (z : 𝓕.Over Z) : 𝓕.HasShare (Z * K) (Z * X) σ := by simpa only [mul_comm Z] using h.mul_right z

theorem mul (h' : 𝓕.HasShare K' Y τ) (x : 𝓕.Over X) : 𝓕.HasShare (K * K') (X * Y) (σ * τ) :=
  ⟨by filter_upwards [h.sub, h'.sub, x] with n h h' x using h.mul h' x.source, by simpa [mul_div_mul_comm] using h.share.mul h'.share⟩

theorem pow (x : 𝓕.Over X) (m : ℕ) : 𝓕.HasShare (K ^ m) (X ^ m) (σ ^ m) :=
  ⟨(h.sub.and x).mono fun _ h => h.1.pow h.2.source m, by simpa [div_pow] using h.share.pow m⟩

end HasShare

theorem covers_of_zero (h : ∀ᶠ n in 𝓕.𝒰, Sys.Covers V.const 0 (X n) (Y n)) : 𝓕.Covers X Y := fun _ e => h.mono fun _ h => h.mono e.le

theorem Covers.refl (X) : 𝓕.Covers X X := covers_of_zero (.of_forall fun _ => .refl _ _)

theorem covers_of_eq (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.Covers X Y := covers_of_zero (e.mono fun _ e => e ▸ .refl _ _)

theorem Covers.trans (h : 𝓕.Covers X Y) (h' : 𝓕.Covers Y Z) : 𝓕.Covers X Z := fun ε e => by
  filter_upwards [h _ (half_pos e), h' _ (half_pos e)] with n h h' using (h.trans h').mono (by simp)

theorem Covers.mul_right (h : 𝓕.Covers X Y) (z : 𝓕.Over Z) : 𝓕.Covers (X * Z) (Y * Z) := fun ε e => by
  filter_upwards [h ε e, z] with n h z using h.mul_right z

theorem Covers.mul_left (h : 𝓕.Covers X Y) (z : 𝓕.Over Z) : 𝓕.Covers (Z * X) (Z * Y) := by simpa only [mul_comm Z] using h.mul_right z

theorem Covers.mul (h : 𝓕.Covers X Y) (h' : 𝓕.Covers X' Y') (x : 𝓕.Over X') (y : 𝓕.Over Y) : 𝓕.Covers (X * X') (Y * Y') :=
  (h.mul_right x).trans (h'.mul_left y)

theorem Covers.pow (h : 𝓕.Covers X Y) (x : 𝓕.Over X) (y : 𝓕.Over Y) (m : ℕ) : 𝓕.Covers (X ^ m) (Y ^ m) := by
  induction m with
  | zero => simpa using .refl 1
  | succ m e => simpa only [pow_succ] using e.mul h x (y.pow m)

theorem Covers.diagonal {X Y : ℕ → ℕ → Sys Ω} (h : ∀ᶠ j in atTop, 𝓕.Covers (X j) (Y j)) :
    ∀ᶠ k in 𝓕.slow, 𝓕.Covers (fun n => X (k n) n) fun n => Y (k n) n :=
  slow_forall_pos (fun ε e => slow_of_eventually (p := fun m n => Sys.Covers V.const ε (X m n) (Y m n)) (h.mono fun _ h => h ε e))
    fun _ _ _ _ l h => h.mono fun _ h => h.mono l

theorem Covers.slow (h : 𝓕.Covers X Y) (x : 𝓕.Over X) (y : 𝓕.Over Y) : ∀ᶠ k in 𝓕.slow, 𝓕.Covers (fun n => X n ^ k n) fun n => Y n ^ k n :=
  diagonal (X := (X ^ ·)) (Y := (Y ^ ·)) (.of_forall (h.pow x y))

theorem incl_of_zero (h : ∀ᶠ n in 𝓕.𝒰, Sys.Incl V.const 0 (X n) (Y n)) : 𝓕.Incl X Y := fun _ e => h.mono fun _ h => h.mono e.le

theorem Incl.refl (X) : 𝓕.Incl X X := incl_of_zero (.of_forall fun _ => .refl ..)

theorem Incl.trans (h : 𝓕.Incl X Y) (h' : 𝓕.Incl Y Z) : 𝓕.Incl X Z := fun ε e => by
  filter_upwards [h (ε / 4) (by positivity), h' (min 1 (ε / 4)) (by positivity)] with n h h'
  exact (h.trans h' (by positivity)).mono (by nlinarith [min_le_left 1 (ε / 4), min_le_right 1 (ε / 4)])

theorem Incl.mul_right (h : 𝓕.Incl X Y) (Z) : 𝓕.Incl (X * Z) (Y * Z) := fun ε e => (h ε e).mono fun _ h => h.mul_right _
theorem Incl.mul_left (h : 𝓕.Incl X Y) (Z) : 𝓕.Incl (Z * X) (Z * Y) := fun ε e => (h ε e).mono fun _ h => h.mul_left _
theorem Incl.mul (h : 𝓕.Incl X Y) (h' : 𝓕.Incl X' Y') : 𝓕.Incl (X * X') (Y * Y') := (h.mul_right _).trans (h'.mul_left _)

theorem Incl.pow (h : 𝓕.Incl X Y) (m : ℕ) : 𝓕.Incl (X ^ m) (Y ^ m) := by
  induction m with
  | zero => simpa using .refl 1
  | succ m e => simpa only [pow_succ] using e.mul h

theorem Incl.diagonal {X Y : ℕ → ℕ → Sys Ω} (h : ∀ᶠ j in atTop, 𝓕.Incl (X j) (Y j)) :
    ∀ᶠ k in 𝓕.slow, 𝓕.Incl (fun n => X (k n) n) fun n => Y (k n) n :=
  slow_forall_pos (fun ε e => slow_of_eventually (p := fun m n => Sys.Incl V.const ε (X m n) (Y m n)) (h.mono fun _ h => h ε e))
    fun _ _ _ _ l h => h.mono fun _ h => h.mono l

theorem Incl.slow (h : 𝓕.Incl X Y) : ∀ᶠ k in 𝓕.slow, 𝓕.Incl (fun n => X n ^ k n) fun n => Y n ^ k n :=
  diagonal (X := (X ^ ·)) (Y := (Y ^ ·)) (.of_forall h.pow)

theorem incl_sys (l : ∀ᶠ n in 𝓕.𝒰, C n ≤ N n) (o : 𝓕.Over fun n => sys (N n) (A n))
    (move : Tendsto (fun n => dist (C n ⊓ A' n) (C n ⊓ A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 0))
    (share : Tendsto (fun n => exc (C n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 1)) :
    𝓕.Incl (fun n => sys (C n) (A' n)) fun n => sys (N n) (A n) := fun ε e => by
  filter_upwards [l, o, move.eventually_le_const e, share.eventually_const_le (sub_lt_self 1 e)] with n l o m s
  have p := (Sys.over_sys.1 o).2.2
  exact Sys.incl_sys l ((div_le_iff₀ p).1 m) (by linarith [(le_div_iff₀ p).1 s])

theorem HasShare.incl (h : 𝓕.HasShare K X 1) : 𝓕.Incl K X := fun ε e => by
  filter_upwards [h.sub, h.share.eventually_const_le (sub_lt_self 1 e)] with n ⟨C, N, A, _, l, c, x⟩ s
  rw [← c, ← x] at s ⊢
  simp only [Sys.rank_sys] at s
  exact Sys.incl_sys l (by simpa using mul_nonneg e.le (exc_nonneg N A)) (by linarith [mul_le_of_le_div₀ (exc_nonneg C A) (exc_nonneg N A) s])

section
variable {α : Type} {s : Finset α} {c c' : α → ℝ} {W : α → ℕ → Sys Ω}

theorem positivePartCovers_of_tendsto {w : ℕ → α → ℝ} (x : ∀ a ∈ s, 𝓕.Sourced (W a)) (t : ∀ a ∈ s, Tendsto (w · a) 𝓕.𝒰 (𝓝 (c a))) (z : ∑ a ∈ s, c a = 0)
    (h : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∀ M : Sys Ω, M.Over V.const ⊤ → ∀ Λ, 0 ≤ Λ → -(ε * Λ) ≤ ∑ a ∈ s, w n a * (W a n * M).hull V.const Λ) :
    𝓕.PositivePartCovers s c W := by
  refine ⟨z, fun ε e => ?_⟩
  have := tendsto_finsetSum s fun a m => ((t a m).sub_const (c a)).abs
  filter_upwards [h _ (half_pos e), (eventually_all_finset s).2 x, this.eventually_le_const (u := ε / 2) (by simpa)] with n h x d M m Λ l
  have : ∑ a ∈ s, (w n a - c a) * (W a n * M).hull V.const Λ ≤ ∑ a ∈ s, |w n a - c a| * Λ := Finset.sum_le_sum fun a i =>
    mul_le_mul (le_abs_self _) (Sys.hull_le (Sys.source_mem_mul (x a i) m.source) l) (Sys.hull_nonneg l) (abs_nonneg _)
  simp only [← Finset.sum_mul, sub_mul, Finset.sum_sub_distrib] at this
  linear_combination h M m Λ l + this + Λ * d

theorem PositivePartCovers.mul_right (h : 𝓕.PositivePartCovers s c W) (z : 𝓕.Over Z) : 𝓕.PositivePartCovers s c fun a => W a * Z := ⟨h.1, fun ε e => by
  filter_upwards [h.2 ε e, z] with n h z M m
  simpa only [Pi.mul_apply, mul_assoc] using h _ (z.top.mul m)⟩

theorem PositivePartCovers.add (h : 𝓕.PositivePartCovers s c W) (h' : 𝓕.PositivePartCovers s c' W) : 𝓕.PositivePartCovers s (c + c') W := by
  refine ⟨by simp [Finset.sum_add_distrib, h.1, h'.1], fun ε e => ?_⟩
  filter_upwards [h.2 _ (half_pos e), h'.2 _ (half_pos e)] with n h h' M m Λ l
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  linear_combination h M m Λ l + h' M m Λ l

theorem PositivePartCovers.smul (h : 𝓕.PositivePartCovers s c W) (p : 0 ≤ τ) : 𝓕.PositivePartCovers s (τ • c) W := by
  refine ⟨by simp [← Finset.mul_sum, h.1], fun ε e => ?_⟩
  obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt e τ
  filter_upwards [h.2 δ d] with n h M m Λ l
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc τ, ← Finset.mul_sum]
  linear_combination τ * h M m Λ l + Λ * lt.le

end

theorem Covers.outweighs (h : 𝓕.Covers X Y) : 𝓕.PositivePartCovers .univ ![1, -1] ![X, Y] :=
  ⟨by simp, fun ε e => (h ε e).mono fun n h M m Λ l => by have := h M m Λ l; simp; linarith⟩

theorem positivePartCovers_pieces (x : 𝓕.Over fun n => sys (N n) (A n)) (c : ∀ᶠ n in 𝓕.𝒰, V.const (C n) ∧ C n ≤ N n)
    (share : Tendsto (fun n => exc (C n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ)) :
    𝓕.PositivePartCovers .univ ![1, -σ, σ - 1] ![fun n => sys (N n) (A n), fun n => sys (C n) (A n), fun n => sys (N n) (A n ⊔ C n)] := by
  refine positivePartCovers_of_tendsto (w := fun n => ![1, -(exc (C n) (A n) / exc (N n) (A n)), exc (C n) (A n) / exc (N n) (A n) - 1])
    (fun a _ => ?_) (fun a _ => ?_) (by simp [Fin.sum_univ_three]; ring) fun ε e => ?_
  · fin_cases a
    exacts [x.sourced, sourced_sys.2 (c.mono fun _ h => h.1), sourced_sys.2 (sourced_sys.1 x.sourced)]
  · fin_cases a
    exacts [tendsto_const_nhds, share.neg, share.sub_const 1]
  filter_upwards [x, c] with n x c M m Λ l
  have ⟨k, _, r⟩ := Sys.over_sys.1 x
  simp only [Fin.sum_univ_three, Matrix.cons_val]
  have h := Sys.hull_mul_add_quot c.1 k m l c.2 (A n)
  rw [exc_sup_eq_sub_of_le c.2] at h
  linear_combination (norm := (apply le_of_eq; field)) h / exc (N n) (A n) + Λ * e.le

variable [Complete Ω]

theorem covers_mul (x : 𝓕.Over X) (y : 𝓕.Over Y) : 𝓕.Covers (X * Y) X :=
  covers_of_zero (by filter_upwards [x, y] with n using Sys.covers_mul V.polarised_const_rich)

theorem covers_pow (x : 𝓕.Over X) {i j : ℕ} (l : i ≤ j) : 𝓕.Covers (X ^ j) (X ^ i) := by
  simpa only [pow_mul_pow_sub X l] using covers_mul (x.pow i) (x.pow (j - i))

theorem incl_mul (X) (y : 𝓕.Over Y) : 𝓕.Incl X (X * Y) := incl_of_zero (Eventually.mono y fun _ => Sys.incl_mul V.polarised_const_rich V.swaps _)

theorem exists_mix {α : Type} [Fintype α] {Y : α → ℕ → Sys Ω} {p : α → ℝ} (y : ∀ a, 𝓕.Over (Y a)) (p0 : ∀ a, 0 ≤ p a) (p1 : ∑ a, p a = 1) :
    ∃ X : ℕ → Sys Ω, ∀ᶠ n in 𝓕.𝒰, (X n).IsMix V.const p (Y · n) :=
  Filter.skolem.1 ((eventually_all.2 y).mono fun _ y => Sys.exists_isMix V.packings (fun a => (y a).pos) p0 p1)

theorem positivePartCovers_mix {α : Type} [Fintype α] {Y : α → ℕ → Sys Ω} {w : ℕ → α → ℝ} {q : α → ℝ} (h : ∀ᶠ n in 𝓕.𝒰, (X n).IsMix V.const (w n) (Y · n))
    (y : ∀ a, 𝓕.Over (Y a)) (t : ∀ a, Tendsto (w · a) 𝓕.𝒰 (𝓝 (q a))) (τ : ℝ) :
    𝓕.PositivePartCovers .univ (fun a : Option α => a.elim τ (-τ * q ·)) (·.elim X Y) := by
  have x := Over.mix h y
  have : ∑ a, q a = 1 := tendsto_nhds_unique (tendsto_finsetSum _ fun a _ => t a)
    (tendsto_const_nhds.congr' ((h.and x).mono fun _ h => (h.1.sum_eq h.2.pos).symm))
  refine positivePartCovers_of_tendsto (w := fun n a => a.elim τ (-τ * w n ·)) ?_ ?_ (by simp [← Finset.mul_sum, this]) fun ε e => ?_
  · rintro (_ | a) -
    exacts [x.sourced, (y a).sourced]
  · rintro (_ | a) -
    exacts [tendsto_const_nhds, (t a).const_mul _]
  filter_upwards [h, eventually_all.2 y] with n h y M m Λ l
  simpa [h.hull_mul V.polarised_const_rich y m l, mul_assoc, ← Finset.mul_sum] using mul_nonneg e.le l

end SteinbergRankThree.Hodge.Family
