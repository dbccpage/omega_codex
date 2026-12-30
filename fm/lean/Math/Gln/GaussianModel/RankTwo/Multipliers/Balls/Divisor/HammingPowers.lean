import Gln.GaussianModel.RankTwo.Multipliers.Balls.Divisor.Hamming

namespace RankTwoForms.SubsystemClass.Blocks
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {σ a b : ℝ} {q s : ℕ → ℕ}

theorem tendsto_floor (h : 0 ≤ a) : Tendsto (fun n : ℕ => (⌊a * n⌋₊ / n : ℝ)) atTop (𝓝 a) := (tendsto_nat_floor_mul_div_atTop h).comp tendsto_natCast_atTop_atTop

theorem tendsto_ceil (h : 0 ≤ a) : Tendsto (fun n : ℕ => (⌈a * n⌉₊ / n : ℝ)) atTop (𝓝 a) := (tendsto_nat_ceil_mul_div_atTop h).comp tendsto_natCast_atTop_atTop

theorem tendsto_self : Tendsto (fun n : ℕ => (n / n : ℝ)) atTop (𝓝 1) := by simpa using tendsto_ceil zero_le_one

theorem tendsto_top (p : 0 < a) (h : Tendsto (fun n => (q n / n : ℝ)) atTop (𝓝 a)) : Tendsto q atTop atTop :=
  tendsto_natCast_atTop_iff.1 (tendsto_natCast_atTop_atTop.num p h)

theorem tendsto_binTail (z : 0 ≤ σ) (o : σ ≤ 1) (p : 0 < a) (l : b < σ * a) (h : Tendsto (fun n => (q n / n : ℝ)) atTop (𝓝 a))
    (h' : Tendsto (fun n => (s n / n : ℝ)) atTop (𝓝 b)) : Tendsto (fun n => binTail σ (q n) (s n)) atTop (𝓝 1) := by
  obtain ⟨t, x, y⟩ := exists_between ((div_lt_iff₀ p).2 l)
  have t0 : 0 ≤ t := (div_nonneg (ge_of_tendsto' h' fun _ => by positivity) p.le).trans x.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ((tendsto_binTail_one (k := fun m => ⌈t * m⌉₊) z o y
    (.of_forall fun _ => (Nat.ceil_lt_add_one (by positivity)).le)).comp (tendsto_top p h)) tendsto_const_nhds ?_ (.of_forall fun _ => binTail_le_one z o ..)
  filter_upwards [h'.eventually_lt (h.const_mul t) ((div_lt_iff₀ p).1 x), eventually_gt_atTop 0] with n i _
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity)] at i
  exact binTail_antitone z o _ (Nat.lt_ceil.2 i).le

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {X : SubsystemClass Ω} {β γ : ℝ}

noncomputable abbrev term (X : SubsystemClass Ω) (β : ℝ) (n : ℕ) : SubsystemClass Ω := X.hamming n ⌈β * n⌉₊

variable (x : X.Over k F)
include x

theorem tendsto_share (p : 0 < a) (l : b < X.share * a) (h : Tendsto (fun n => (q n / n : ℝ)) atTop (𝓝 a))
    (h' : Tendsto (fun n => (s n / n : ℝ)) atTop (𝓝 b)) : Tendsto (fun n => (X.hamming (q n) (s n)).share) atTop (𝓝 1) := by
  simpa only [x.share_hamming] using tendsto_binTail X.share_nonneg x.share_le_one p l h h'

theorem tendsto_share_blocks {m : ℕ} (p : 0 < a) (g : 0 < γ) (z : 0 < m) (l : γ / a < X.share) :
    Tendsto (fun n : ℕ => (X.hamming ⌊a / m * n⌋₊ ⌊γ / m * n⌋₊).share) atTop (𝓝 1) :=
  tendsto_share x (by positivity) (by field_simp at l ⊢; linarith) (tendsto_floor (a := a / m) (by positivity)) (tendsto_floor (a := γ / m) (by positivity))

variable (z : 0 ≤ β) (l : β < X.share)
include z l

theorem tendsto_share_term : Tendsto (fun n => (term X β n).share) atTop (𝓝 1) := tendsto_share x one_pos (by simpa) tendsto_self (tendsto_ceil z)

theorem exists_blocks (g : γ ∈ Set.Ioo 0 1) : ∃ a > γ, ∀ m : ℕ, 0 < m → ∃ Y : ℕ → SubsystemClass Ω, (∀ n, (Y n).Over k F) ∧ Tendsto (fun n => (Y n).share) atTop (𝓝 1) ∧
    ∀ᶠ n : ℕ in atTop, (term X β m).hamming ⌊a / m * n⌋₊ ⌊γ / m * n⌋₊ * Y n ≤ term X β n := by
  obtain ⟨g0, g1⟩ := g
  obtain ⟨b, b₁, b₂⟩ := exists_between (mul_lt_mul_of_pos_right l (sub_pos.2 g1))
  have b0 : 0 ≤ b := by nlinarith
  obtain ⟨a, a₁, a₂⟩ := (ContinuousAt.eventually_lt (f := fun _ => b) (g := fun a => X.share * (1 - a)) (by fun_prop) (by fun_prop) b₂).exists_gt
  have a0 := g0.trans a₁
  have a1 : a < 1 := by nlinarith
  refine ⟨a, a₁, fun m m0 => ?_⟩
  have fits (n : ℕ) : ⌊a / m * n⌋₊ * m ≤ n := by
    rify; grw [Nat.floor_le (by positivity), a1]; field_simp; rfl
  refine ⟨_, fun _ => x.hamming .., tendsto_share x (q := fun n => n - ⌊a / m * n⌋₊ * m) (sub_pos.2 a1) a₂ ?_ (tendsto_ceil b0), ?_⟩
  · convert tendsto_self.sub ((tendsto_floor (a := a / m) (by positivity)).const_mul (m : ℝ)) using 2
    · simp [fits]; ring
    · field_simp
  filter_upwards [eventually_gt_atTop 0,
    (((tendsto_floor (a := γ / m) (by positivity)).const_mul (β * m)).add_const b).eventually_const_le (u := β) (by field_simp; linarith)] with n n0 i
  grw [term, hamming_hamming_le, hamming_mul_le, Nat.add_sub_cancel' (fits n)]
  refine hamming_anti _ _ (Nat.ceil_le.2 ?_)
  push_cast
  grw [← Nat.le_ceil, ← Nat.le_ceil]
  generalize ⌊γ / m * n⌋₊ = v at i
  field_simp at i
  linarith

variable [Complete Ω] (r : k.Rich) (g : γ ∈ Set.Ioo 0 1)
include r g

theorem eventually_covers : ∀ᶠ m : ℕ in atTop, 0 < (term X β m).share ∧ ∀ p < 1, ∀ᶠ n : ℕ in atTop,
    ∃ Y ≤ term X β n, Y.Over k F ∧ p < Y.share ∧ Sys.Covers k 0 Y.sub ((term X β m).sub ^ ⌊γ / m * n⌋₊) := by
  obtain ⟨a, i, h⟩ := exists_blocks x z l g
  have a0 := g.1.trans i
  filter_upwards [(tendsto_share_term x z l).eventually_const_lt ((div_lt_one a0).2 i), eventually_gt_atTop 0] with m σ m0
  have σ0 := (div_pos g.1 a0).trans σ
  refine ⟨σ0, fun p p1 => ?_⟩
  obtain ⟨Y, y, t', h⟩ := h m m0
  have t := tendsto_share_blocks (x.hamming ..) a0 g.1 m0 σ
  filter_upwards [h, (t.mul t').eventually_const_lt (u := p) (by simpa), t.eventually_const_lt one_pos, t'.eventually_const_lt one_pos] with n h s u v
  refine ⟨_, h, ((x.hamming ..).hamming ..).mul (y n), by simpa, ?_⟩
  simpa using (Sys.covers_mul r (over_sub ((x.hamming ..).hamming ..) u) (over_sub (y n) v)).trans ((x.hamming ..).covers_hamming r σ0 u)

theorem exists_covers_sup : ∃ a > γ, ∃ η > 0, ∀ m : ℕ, 0 < m → ∀ C Z N A, term X β m = subsystemClassMk C N A → (subsystemClassMk Z N A).Over k F → (subsystemClassMk Z N A).share < η →
    exc (C ⊔ Z) A = exc N A → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, Sys.Covers k ε (term X β n).sub (sys (C ⊔ Z) A ^ ⌊a / m * n⌋₊) := by
  obtain ⟨a, i, h⟩ := exists_blocks x z l g
  have g0 := g.1; have a0 := g0.trans i
  refine ⟨a, i, _, sub_pos.2 ((div_lt_one a0).2 i), fun m m0 C Z N A e o s f ε ε0 => ?_⟩
  obtain ⟨Y, y, t', h⟩ := h m m0
  have c : (subsystemClassMk C N A).Over k F := e ▸ x.hamming ..
  have t := tendsto_share_blocks c a0 g0 m0 <| (lt_sub_comm.1 s).trans_le <| by
    rw [sub_le_iff_le_add, share_subsys, share_subsys, ← add_div, one_le_div (over_subsystemClassMk.1 c).2.2.2.2, ← f]; exact excess_sup_le₂ ..
  have w := tendsto_binTail (σ := 1 - (subsystemClassMk Z N A).share) (sub_nonneg.2 o.share_le_one) (sub_le_self _ (share_nonneg _)) (by positivity)
    (by field_simp at s ⊢; linarith) (tendsto_floor (a := a / m) (by positivity)) (tendsto_floor (a := γ / m) (by positivity))
  filter_upwards [e ▸ h, ((t.mul t').add w).eventually_const_lt (u := 2 - ε) (by linarith), t.eventually_const_lt one_pos, t'.eventually_const_lt one_pos] with n h s u v
  have j : ⌊γ / m * n⌋₊ ≤ ⌊a / m * n⌋₊ + 1 := Nat.le_succ_of_le (by gcongr)
  refine ((covers_of_le ((c.hamming ..).mul (y n)) (x.hamming ..) h).trans <| sub_mul (Ω := Ω) .. ▸
    (Sys.covers_mul r (over_sub (c.hamming ..) u) (over_sub (y n) v)).trans (covers_sup_pow c o f (Nat.add_sub_cancel' j).le)).mono ?_
  rw [← sub_sub_cancel 1 (subsystemClassMk Z N A).share, ← one_sub_binTail, share_mul]
  linarith

end RankTwoForms.SubsystemClass.Blocks
