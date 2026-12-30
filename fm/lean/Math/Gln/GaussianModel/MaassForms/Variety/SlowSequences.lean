import Gln.GaussianModel.MaassForms.Variety.Defs

namespace Maass
open GaussianFoundations Filter Topology

section Slow
variable {I : Type*} {l : Filter I} [u : Unbounded l] {P : (I → ℕ) → Prop}

theorem eventually_slow : (∀ᶠ k in slow l, P k) ↔
    ∃ f : I → ℕ, Tendsto f l atTop ∧ ∀ k, (∀ n, 0 < k n) → Tendsto k l atTop → (∀ᶠ n in l, k n ≤ f n) → P k := .rfl

theorem slow_pos : ∀ᶠ k in slow l, ∀ n, 0 < k n := eventually_slow.2 (u.out.imp fun _ h => ⟨h, fun _ p _ _ => p⟩)
theorem slow_tendsto : ∀ᶠ k in slow l, Tendsto k l atTop := eventually_slow.2 (u.out.imp fun _ h => ⟨h, fun _ _ t _ => t⟩)
theorem slow_le {f : I → ℕ} (h : Tendsto f l atTop) : ∀ᶠ k in slow l, ∀ᶠ n in l, k n ≤ f n := eventually_slow.2 ⟨f, h, fun _ _ _ h => h⟩

instance : (slow l).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨f, t, h⟩ =>
  ⟨fun n => max (f n) 1, h _ (by simp) (tendsto_atTop_mono (by simp) t) ((t.eventually_ge_atTop 1).mono (by simp))⟩

theorem slow_forall_le {p : ℕ → I → Prop} (h : ∀ m, ∀ᶠ n in l, p m n) : ∀ᶠ k in slow l, ∀ᶠ n in l, ∀ m ≤ k n, p m n := by
  obtain ⟨f, t, e⟩ := exists_slow h
  filter_upwards [slow_le t] with k le
  filter_upwards [e, le] with n e le m h using e m (h.trans le)

theorem slow_of_eventually {p : ℕ → I → Prop} (h : ∀ᶠ m in atTop, ∀ᶠ n in l, p m n) : ∀ᶠ k in slow l, ∀ᶠ n in l, p (k n) n := by
  obtain ⟨a, h⟩ := eventually_atTop.1 h
  filter_upwards [slow_forall_le (l := l) (p := fun m n => a ≤ m → p m n) fun m => eventually_imp_distrib_left.2 (h m), slow_tendsto] with k e t
  filter_upwards [e, t.eventually_ge_atTop a] with n e using e _ le_rfl

instance : CountableInterFilter (slow l) := ⟨fun S c h => by
  obtain rfl | ne := S.eq_empty_or_nonempty
  · simp
  obtain ⟨s, rfl⟩ := c.exists_eq_range ne
  choose f t m using fun j => eventually_slow.1 (h (s j) ⟨j, rfl⟩)
  filter_upwards [slow_pos, slow_tendsto, slow_forall_le (l := l) (p := fun a n => ∀ j ∈ Finset.Iic a, a ≤ f j n)
    fun a => (eventually_all_finset _).2 fun j _ => (t j).eventually_ge_atTop a] with k p t e
  rintro _ ⟨j, rfl⟩
  exact m j k p t (by filter_upwards [e, t.eventually_ge_atTop j] with n e g using e _ le_rfl j (by simpa))⟩

theorem tendsto_comp_slow {φ : ℕ → ℕ} (p : ∀ m > 0, 0 < φ m) (t : Tendsto φ atTop atTop) : Tendsto (fun k n => φ (k n)) (slow l) (slow l) := by
  rintro s ⟨f, g, h⟩
  rw [mem_map]
  filter_upwards [slow_pos, slow_tendsto, slow_of_eventually (.of_forall fun m => g.eventually_ge_atTop (φ m))] with k a b c
  exact h _ (fun n => p _ (a n)) (t.comp b) c

theorem tendsto_mul_slow : Tendsto (fun p : (I → ℕ) × (I → ℕ) => p.1 * p.2) (slow l ×ˢ slow l) (slow l) := by
  rintro s ⟨f, g, h⟩
  have e := slow_pos.and (slow_tendsto.and (slow_of_eventually (.of_forall fun m => g.eventually_ge_atTop (m * m))))
  refine (e.prod_mk e).mono fun p ⟨⟨a, b, c⟩, a', _, c'⟩ => h _ (fun n => Nat.mul_pos (a n) (a' n))
    (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right _ (a' n)) b) ?_
  filter_upwards [c, c'] with n c c'
  obtain o | o := le_total (p.1 n) (p.2 n)
  exacts [(Nat.mul_le_mul_right _ o).trans c', (Nat.mul_le_mul_left _ o).trans c]

theorem slow_mul (h : ∀ᶠ k in slow l, P k) : ∀ᶠ k in slow l, ∀ᶠ k' in slow l, P (k * k') := (tendsto_mul_slow.eventually h).curry

theorem frequently_slow_of_mul (h : ∃ᶠ k in slow l, ∃ᶠ k' in slow l, P (k * k')) : ∃ᶠ k in slow l, P k :=
  fun n => h ((slow_mul n).mono fun _ a b => b a)

theorem slow_forall_pos {P : ℝ → (I → ℕ) → Prop} (h : ∀ ε > 0, ∀ᶠ k in slow l, P ε k) (mono : ∀ ⦃ε δ k⦄, 0 < ε → ε ≤ δ → P ε k → P δ k) :
    ∀ᶠ k in slow l, ∀ ε > 0, P ε k := by
  filter_upwards [eventually_countable_forall.2 fun m : ℕ => h (1 / (m + 1)) (by positivity)] with k h ε e
  obtain ⟨m, lt⟩ := exists_nat_one_div_lt e
  exact mono (by positivity) lt.le (h m)

theorem eventually_of_slow {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {p : ℕ → I → Prop} (h : ∀ᶠ k in slow (𝒰 : Filter I), ∀ᶠ n in 𝒰, p (k n) n) :
    ∀ᶠ m in atTop, ∀ᶠ n in 𝒰, p m n := by
  by_contra n
  choose φ le n using fun m => frequently_atTop.1 (not_eventually.1 n) m
  obtain ⟨k, a, b⟩ := (((tendsto_comp_slow (fun m p => p.trans_le (le m)) (tendsto_atTop_mono le tendsto_id)).eventually h).and
    (slow_of_eventually (.of_forall fun m => Ultrafilter.eventually_not.2 (n m)))).exists
  obtain ⟨_, a, b⟩ := (a.and b).exists
  exact b a

end Slow

theorem Variety.rich {Ω : Lin} [Tensor Ω] {ι : Type} [Fintype ι] (V : Variety Ω ι) : V.const.Rich := ⟨V.packings, V.swaps.mono le_rfl V.le⟩

namespace Varieties
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] (𝓕 : Varieties Ω ι) {f g : I → ℝ} {a b : ℝ} {k k' : I → ℕ}

theorem lim_eq (h : Tendsto f 𝓕.𝒰 (𝓝 a)) : 𝓕.lim f = a := h.limUnder_eq

@[simp] theorem lim_const (a : ℝ) : 𝓕.lim (fun _ => a) = a := 𝓕.lim_eq tendsto_const_nhds

theorem tendsto_lim (h : ∀ᶠ n in 𝓕.𝒰, f n ∈ Set.Icc a b) : Tendsto f 𝓕.𝒰 (𝓝 (𝓕.lim f)) := by
  obtain ⟨x, -, t⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝓕.𝒰.map f) h
  exact tendsto_nhds_limUnder ⟨x, t⟩

theorem lim_mem (h : ∀ᶠ n in 𝓕.𝒰, f n ∈ Set.Icc a b) : 𝓕.lim f ∈ Set.Icc a b := isClosed_Icc.mem_of_tendsto (𝓕.tendsto_lim h) h

theorem lim_congr (h : ∀ᶠ n in 𝓕.𝒰, f n = g n) : 𝓕.lim f = 𝓕.lim g := congrArg Filter.lim (map_congr h)

theorem unit_scale (p : ∀ n, 0 < k n) (n) : (𝓕.scale k).unit n = 𝓕.unit n * k n := by
  rw [scale_unit, max_eq_left (Nat.one_le_cast.2 (p n))]

@[simp] theorem scale_one : 𝓕.scale 1 = 𝓕 := by simp [scale]

theorem scale_scale (p : ∀ n, 0 < k n) (p' : ∀ n, 0 < k' n) : (𝓕.scale k).scale k' = 𝓕.scale (k * k') := by
  have : ((𝓕.scale k).scale k').unit = (𝓕.scale (k * k')).unit := funext fun n => by
    rw [unit_scale _ p', unit_scale _ p, unit_scale (k := k * k') _ fun n => Nat.mul_pos (p n) (p' n)]; simp [mul_assoc]
  unfold scale at this ⊢
  congr 1

variable {𝓕} {X Y : ∀ n, Sys (Ω n)}

@[simp] theorem over_scale : (𝓕.scale k).Over X ↔ 𝓕.Over X := .rfl
@[simp] theorem Over.one : 𝓕.Over 1 := .of_forall fun _ => .one
theorem Over.mul (x : 𝓕.Over X) (y : 𝓕.Over Y) : 𝓕.Over (X * Y) := (x.and y).mono fun _ h => h.1.mul h.2
theorem Over.pows (x : 𝓕.Over X) (k : I → ℕ) : 𝓕.Over fun n => X n ^ k n := Eventually.mono x fun _ h => h.pow _
theorem Over.pow (x : 𝓕.Over X) (m : ℕ) : 𝓕.Over (X ^ m) := x.pows fun _ => m

theorem Over.prod {α : Type*} {s : Finset α} {X : α → ∀ n, Sys (Ω n)} (h : ∀ a ∈ s, 𝓕.Over (X a)) : 𝓕.Over (∏ a ∈ s, X a) :=
  Finset.prod_induction _ 𝓕.Over (fun _ _ => .mul) .one h

end Varieties
end Maass
