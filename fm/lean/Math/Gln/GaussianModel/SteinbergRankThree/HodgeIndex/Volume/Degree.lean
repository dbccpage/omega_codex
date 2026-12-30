import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Limits

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω]

namespace Polarised
variable {V : Polarised Ω} {X Y : Sys Ω} {w w' δ δ' η : ℝ}

variable (V) in
theorem pad_over (w : 0 < η) : ∀ᶠ p in V.pads η, p.1.Over V.const V.field ∧ 0 < p.2 :=
  (V.pad_width.choose_spec η w).mono fun _ h => ⟨V.width_over h.1, h.2⟩

namespace Narrow

theorem of_width (h : V.Width X w) (d : 0 ≤ δ) : V.Narrow X w δ := ⟨V.width_over h, X, h, (Sys.Covers.refl _ _).mono d⟩
theorem one (p : 0 ≤ w) (d : 0 ≤ δ) : V.Narrow 1 w δ := of_width (V.width_mono V.width_one p) d

theorem mono (h : V.Narrow X w δ) (l : w ≤ w') (l' : δ ≤ δ') : V.Narrow X w' δ' := let ⟨x, G, g, c⟩ := h; ⟨x, G, V.width_mono g l, c.mono l'⟩

theorem mul (h : V.Narrow X w δ) (h' : V.Narrow Y w' δ') : V.Narrow (X * Y) (w + w') (δ + δ') :=
  let ⟨x, _, g, c⟩ := h; let ⟨y, _, g', c'⟩ := h'; ⟨x.mul y, _, V.width_mul g g', c.mul c' (V.width_over g') x⟩

theorem pow (h : V.Narrow X w δ) (m : ℕ) : V.Narrow (X ^ m) (m * w) (m * δ) := by
  induction m with
  | zero => simpa using one le_rfl le_rfl
  | succ m i => simpa [pow_succ, add_mul] using i.mul h

theorem covers (h : V.Narrow X w δ) (c : Sys.Covers V.const δ' X Y) (y : Y.Over V.const V.field) : V.Narrow Y w (δ + δ') :=
  let ⟨_, G, g, c'⟩ := h; ⟨y, G, g, c'.trans c⟩

theorem of_mul [Complete Ω] (h : V.Narrow (X * Y) w δ) (x : X.Over V.const V.field) (y : Y.Over V.const V.field) : V.Narrow X w δ := by
  simpa using h.covers (Sys.covers_mul V.polarised_const_rich x y) x

end Narrow
end Polarised

namespace Family
variable {V : Variety Ω} {𝓢} {𝓕 : Family V 𝓢} {X Y : ℕ → Sys Ω} {C ε : ℝ} {k : ℕ → ℕ}

theorem Rational.of_narrow (h : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, V.Narrow (X n) (C * 𝓕.unit n) ε) : 𝓕.Rational X :=
  ⟨(h 1 one_pos).mono fun _ h => h.1, fun ε e => ⟨C, .of_forall fun j => let ⟨δ, d, l⟩ := exists_pos_mul_lt e (j : ℝ)
    (h δ d).mono fun _ h => (h.pow j).mono (le_of_eq (by ring)) l.le⟩⟩

theorem Rational.of_width (h : ∀ᶠ n in 𝓕.𝒰, V.Width (X n) (C * 𝓕.unit n)) : 𝓕.Rational X :=
  .of_narrow fun _ e => h.mono fun _ h => .of_width h e.le

theorem Null.rational (x : 𝓕.Null X) : 𝓕.Rational X := .of_narrow (C := 1) fun ε e =>
  (x (min 1 ε) (by positivity)).mono fun n h => h.mono (mul_le_mul_of_nonneg_right (min_le_left ..) (𝓕.unit_pos n).le) (min_le_right ..)

theorem Null.over (x : 𝓕.Null X) : 𝓕.Over X := x.rational.over

theorem Null.of_width {w : ℕ → ℝ} (h : ∀ᶠ n in 𝓕.𝒰, V.Width (X n) (w n)) (t : Tendsto (fun n => w n / 𝓕.unit n) 𝓕.𝒰 (𝓝 0)) : 𝓕.Null X :=
  fun ε e => by filter_upwards [h, t.eventually_le_const e] with n h l using .of_width (V.width_mono h ((div_le_iff₀ (𝓕.unit_pos n)).1 l)) e.le

theorem Null.one : 𝓕.Null 1 := .of_width (w := 0) (.of_forall fun _ => V.width_one) (by simp)

theorem Null.mul (x : 𝓕.Null X) (y : 𝓕.Null Y) : 𝓕.Null (X * Y) := fun ε e => by
  filter_upwards [x _ (half_pos e), y _ (half_pos e)] with n x y using (x.mul y).mono (le_of_eq (by ring)) (by simp)

theorem Null.pow (x : 𝓕.Null X) (j : ℕ) : 𝓕.Null (X ^ j) := by
  induction j with
  | zero => simpa using .one
  | succ j i => simpa only [pow_succ] using i.mul x

theorem Null.prod {α : Type*} {s : Finset α} {X : α → ℕ → Sys Ω} (h : ∀ a ∈ s, 𝓕.Null (X a)) : 𝓕.Null (∏ a ∈ s, X a) :=
  Finset.prod_induction _ 𝓕.Null (fun _ _ => .mul) .one h

theorem Covers.null (h : 𝓕.Covers X Y) (x : 𝓕.Null X) (y : 𝓕.Over Y) : 𝓕.Null Y := fun ε e => by
  filter_upwards [x _ (half_pos e), h _ (half_pos e), y] with n x h y using (x.covers h y).mono (by nlinarith [𝓕.unit_pos n]) (by simp)

theorem Rational.one : 𝓕.Rational 1 := Null.one.rational

theorem Rational.mul (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : 𝓕.Rational (X * Y) := ⟨x.over.mul y.over, fun ε e => by
  obtain ⟨C, c⟩ := x.narrow _ (half_pos e)
  obtain ⟨D, d⟩ := y.narrow _ (half_pos e)
  use C + D
  filter_upwards [c, d] with j c d
  filter_upwards [c, d] with n c d
  simpa [mul_pow, add_mul] using c.mul d⟩

theorem Rational.pow (x : 𝓕.Rational X) (j : ℕ) : 𝓕.Rational (X ^ j) := by
  induction j with
  | zero => simpa using .one
  | succ j i => simpa only [pow_succ] using i.mul x

theorem Rational.prod {α : Type*} {s : Finset α} {X : α → ℕ → Sys Ω} (h : ∀ a ∈ s, 𝓕.Rational (X a)) : 𝓕.Rational (∏ a ∈ s, X a) :=
  Finset.prod_induction _ 𝓕.Rational (fun _ _ => .mul) .one h

theorem Covers.rational (h : 𝓕.Covers X Y) (x : 𝓕.Rational X) (y : 𝓕.Over Y) : 𝓕.Rational Y :=
  ⟨y, fun ε e => (x.narrow _ (half_pos e)).imp fun C c => c.mono fun j c => by
    filter_upwards [c, h.pow x.over y j _ (half_pos e), y.pow j] with n c h y using (c.covers h y).mono le_rfl (by simp)⟩

theorem Rational.congr (x : 𝓕.Rational X) (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.Rational Y := (covers_of_eq e).rational x (x.over.congr e)

theorem Null.scale (x : 𝓕.Null X) (k) : (𝓕.scale k).Null X :=
  fun ε e => (x ε e).mono fun n h => h.mono (mul_le_mul_of_nonneg_left (𝓕.unit_le_scale k n) e.le) le_rfl

theorem Null.diagonal {X : ℕ → ℕ → Sys Ω} (h : ∀ᶠ j in atTop, 𝓕.Null (X j)) : ∀ᶠ k in 𝓕.slow, 𝓕.Null fun n => X (k n) n :=
  slow_forall_pos (fun ε e => slow_of_eventually (p := fun m n => V.Narrow (X m n) (ε * 𝓕.unit n) ε) (h.mono fun _ h => h ε e))
    fun _ _ _ _ l h => h.mono fun n h => h.mono (mul_le_mul_of_nonneg_right l (𝓕.unit_pos n).le) l

theorem Null.slow (x : 𝓕.Null X) : ∀ᶠ k in 𝓕.slow, 𝓕.Null fun n => X n ^ k n := diagonal (X := (X ^ ·)) (.of_forall x.pow)

theorem Rational.up (x : 𝓕.Rational X) : ∀ᶠ k in 𝓕.slow, (𝓕.scale k).Rational fun n => X n ^ k n := by
  refine (slow_forall_pos (fun ε e => ?_) ?_).mono fun k => Rational.mk (𝓕 := 𝓕.scale k) (x.over.pows k)
  · obtain ⟨C, c⟩ := x.narrow ε e
    have (j : ℕ+) := slow_of_eventually ((tendsto_id.atTop_mul_const' j.pos).eventually c)
    filter_upwards [eventually_countable_forall.2 this, slow_pos] with k h p
    refine ⟨C, (eventually_gt_atTop 0).mono fun j z => (h ⟨j, z⟩).mono fun n h => ?_⟩
    rw [← pow_mul, unit_scale _ p]
    exact h.mono (le_of_eq (by simp; ring)) le_rfl
  · exact fun _ _ _ _ l => Exists.imp fun _ h => h.mono fun _ h => h.mono fun _ h => h.mono le_rfl l

variable [Complete Ω]

theorem Incl.covers (h : 𝓕.Incl X Y) (x : 𝓕.Over X) (y : 𝓕.Over Y) : 𝓕.Covers Y X := fun ε e => by
  filter_upwards [h _ (half_pos e), x, y] with n h x y using (h.covers V.polarised_const_rich x y).mono (by linarith)

theorem Rational.exists_narrow (x : 𝓕.Rational X) (e : 0 < ε) : ∃ C, ∀ᶠ n in 𝓕.𝒰, V.Narrow (X n) (C * 𝓕.unit n) ε := by
  obtain ⟨C, c⟩ := x.narrow ε e
  obtain ⟨j, c⟩ := ((tendsto_add_atTop_nat 1).eventually c).exists
  exact ⟨_, (c.and x.over).mono fun n h => .of_mul (pow_succ' (X n) j ▸ h.1) h.2 (h.2.pow j)⟩

theorem Rational.null_scale (x : 𝓕.Rational X) (t : Tendsto k 𝓕.𝒰 atTop) : (𝓕.scale k).Null X := fun ε e => by
  obtain ⟨C, c⟩ := x.exists_narrow e
  refine (c.and (((tendsto_natCast_atTop_atTop.comp t).const_mul_atTop e).eventually_ge_atTop C)).mono fun n ⟨c, l⟩ => c.mono ?_ le_rfl
  have := 𝓕.unit_pos n
  grw [scale_unit, ← le_max_left, l]
  exact le_of_eq (by simp; ring)

end Family
end SteinbergRankThree.Hodge
