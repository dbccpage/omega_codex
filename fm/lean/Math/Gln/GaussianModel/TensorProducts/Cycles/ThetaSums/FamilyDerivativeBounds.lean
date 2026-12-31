import Gln.GaussianModel.TensorProducts.Cycles.ThetaSums.Kernel
import Gln.GaussianModel.AllRanks.Limit.BoundedSums

namespace GaussianTensorProducts.Cycle.Sample
open Grand Grand.Limit Finset Filter Topology
open scoped ContDiff

variable {ι κ E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {R : ι → ℝ} {f f' : ι → E → F} {x : ι → E}

structure Mild (R : ι → ℝ) (f : ι → E → F) (x : ι → E) : Prop where
  smooth (i) : ContDiffAt ℝ ∞ (f i) (x i)
  le : ∃ C : ℕ, ∀ k, ∃ A, ∀ i, ‖iteratedFDeriv ℝ k (f i) (x i)‖ ≤ A * (big (R i) ^ C) ^ (k + 1)

theorem exists_open {f : E → F} {x} (d : ContDiffAt ℝ ∞ f x) (k : ℕ) {t} (m : t ∈ 𝓝 x) : ∃ s ⊆ t, IsOpen s ∧ x ∈ s ∧ ContDiffOn ℝ k f s :=
  let ⟨_, a, b⟩ := d.contDiffOn (m := k) (mod_cast le_top) (by simp)
  let ⟨s, l, o, h⟩ := mem_nhds_iff.1 (inter_mem a m); ⟨s, fun _ h => (l h).2, o, h, b.mono fun _ h => (l h).1⟩

namespace Mild

theorem power (h : Mild R f x) : ∀ᶠ C : ℕ in atTop, ∀ k, ∀ᶠ A in atTop, ∀ j ≤ k, ∀ i, ‖iteratedFDeriv ℝ j (f i) (x i)‖ ≤ A * (big (R i) ^ C) ^ (j + 1) := by
  obtain ⟨C, h⟩ := h.le
  filter_upwards [eventually_ge_atTop C] with D l k
  refine (Set.finite_Iic k).eventually_all.2 fun j _ => ?_
  obtain ⟨A, h⟩ := h j
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop 0] with B a b i
  have := one_le_big (R i)
  grw [h]; gcongr

theorem reindex (h : Mild R f x) (e : κ → ι) : Mild (fun k => R (e k)) (fun k => f (e k)) fun k => x (e k) :=
  ⟨fun _ => h.1 _, h.2.imp fun _ h k => (h k).imp fun _ h _ => h _⟩

theorem congr (h : Mild R f x) (e : ∀ i y, f i y = f' i y) : Mild R f' x := funext₂ e ▸ h

theorem affine {L : ι → E →L[ℝ] F} {a : ι → F} (b : Bounded R L) (c : Bounded R fun i => L i (x i) + a i) : Mild R (fun i y => L i y + a i) x := by
  obtain ⟨C, l⟩ := (b.norm.max c.norm).exists_le
  refine ⟨by fun_prop, C, fun k => ⟨1, fun i => ?_⟩⟩
  have : fderiv ℝ (fun y => L i y + a i) = fun _ => L i := by ext1; simp
  grw [one_mul, ← le_self_pow₀ (one_le_pow₀ (one_le_big _)) k.succ_ne_zero, ← l]
  obtain _ | _ | k := k
  · simp
  all_goals rw [← norm_iteratedFDeriv_fderiv, this]; simp [iteratedFDeriv_succ_const]

theorem const {a : ι → F} (b : Bounded R a) : Mild R (fun i _ => a i) x := by simpa using affine (R := R) (x := x) (a := a) (.const 0) (by simpa)

theorem comp {g : ι → F → G} (a : Mild R g fun i => f i (x i)) (b : Mild R f x) : Mild R (fun i y => g i (f i y)) x := by
  obtain ⟨C, p, q⟩ := (a.power.and b.power).exists
  refine ⟨fun i => (a.1 i).comp _ (b.1 i), C * 3, fun k => ?_⟩
  obtain ⟨A, one, p, q⟩ := ((eventually_ge_atTop 1).and ((p k).and (q k))).exists
  refine ⟨k.factorial * A * A ^ k, fun i => ?_⟩
  obtain ⟨t, -, o, m, d⟩ := exists_open (a.1 i) k univ_mem
  obtain ⟨s, l, o', m', d'⟩ := exists_open (b.1 i) k ((b.1 i).continuousAt (o.mem_nhds m))
  have z : 1 ≤ big (R i) ^ C := one_le_pow₀ (one_le_big _)
  rw [← iteratedFDerivWithin_of_isOpen k o' m', pow_mul]
  refine (norm_iteratedFDerivWithin_comp_le d d' le_rfl o.uniqueDiffOn o'.uniqueDiffOn l m' (C := A * (big (R i) ^ C) ^ (k + 3)) (D := A * (big (R i) ^ C) ^ 2)
    (fun j h => ?_) fun j pos h => ?_).trans_eq (by ring)
  · grw [iteratedFDerivWithin_of_isOpen j o m, p j h]; gcongr _ * _ ^ ?_; omega
  grw [iteratedFDerivWithin_of_isOpen j o' m', q j h, mul_pow, ← pow_mul _ 2]
  gcongr ?_ * _ ^ ?_; exacts [le_self_pow₀ one (by omega), by omega]

theorem map (h : Mild R f x) (L : F →L[ℝ] G) : Mild R (fun i y => L (f i y)) x := by
  obtain ⟨C, k⟩ := h.le
  obtain ⟨A, k⟩ := k 0
  simpa using (affine (a := 0) (.const L) (.of_le_mul_big (‖L‖ * A) C fun i => by simpa [mul_assoc] using L.le_opNorm_of_le (by simpa using k i))).comp h

theorem mul {K : Type} [RCLike K] {f g : ι → E → K} (a : Mild R f x) (b : Mild R g x) : Mild R (fun i y => f i y * g i y) x := by
  obtain ⟨C, p, q⟩ := (a.power.and b.power).exists
  refine ⟨fun i => (a.1 i).mul (b.1 i), C * 2, fun k => ?_⟩
  obtain ⟨A, one, p, q⟩ := ((eventually_ge_atTop 1).and ((p k).and (q k))).exists
  refine ⟨∑ j ∈ range (k + 1), k.choose j * A * A, fun i => ?_⟩
  obtain ⟨t, -, o, m, d⟩ := exists_open (a.1 i) k univ_mem
  obtain ⟨s, l, o, m, d'⟩ := exists_open (b.1 i) k (o.mem_nhds m)
  have z : 1 ≤ big (R i) ^ C := one_le_pow₀ (one_le_big _)
  rw [← iteratedFDerivWithin_of_isOpen k o m, sum_mul]
  refine (norm_iteratedFDerivWithin_mul_le (d.mono l) d' o.uniqueDiffOn m le_rfl).trans (sum_le_sum fun j h => ?_)
  rw [mem_range_succ_iff] at h
  grw [iteratedFDerivWithin_of_isOpen _ o m, iteratedFDerivWithin_of_isOpen _ o m, p j h, q _ (k.sub_le j),
    pow_le_pow_right₀ z (Nat.succ_le_succ h), pow_le_pow_right₀ z (Nat.succ_le_succ (k.sub_le j))]
  apply le_of_eq; rw [Nat.succ_eq_add_one]; ring

theorem sum_finset {s : ι → Finset κ} {f : ι → κ → E → F} (b : Bounded R fun i => (#(s i) : ℝ))
    (h : Mild (fun k : ι × κ => R k.1) (fun k => f k.1 k.2) fun k => x k.1) : Mild R (fun i y => ∑ k ∈ s i, f i k y) x := by
  obtain ⟨C, l⟩ := b.exists_le
  obtain ⟨D, p⟩ := h.power.exists
  refine ⟨fun i => .sum fun k _ => h.1 (i, k), C + D, fun k => ((eventually_ge_atTop 0).and (p k)).exists.imp fun A a i => ?_⟩
  have := one_le_big (R i)
  have z := a.1
  grw [iteratedFDeriv_fun_sum_apply fun j _ => (h.1 (i, j)).of_le (mod_cast le_top), norm_sum_le_of_le _ fun j _ => a.2 k le_rfl (i, j)]
  simp only [sum_const, nsmul_eq_mul]
  grw [(l i).trans (le_self_pow₀ (one_le_pow₀ this) k.succ_ne_zero)]
  apply le_of_eq; rw [Nat.succ_eq_add_one]; ring

theorem sum [Fintype κ] {f : κ → ι → E → F} (h : ∀ k, Mild R (f k) x) : Mild R (fun i y => ∑ k, f k i y) x :=
  sum_finset (s := fun _ => univ) (f := fun i k => f k i) (.const _) ⟨fun _ => (h _).1 _, (eventually_all.2 fun k => (h k).power).exists.imp fun _ h k =>
    (eventually_all.2 (h · k)).exists.imp fun _ h _ => h _ k le_rfl _⟩

theorem sub (a : Mild R f x) (b : Mild R f' x) : Mild R (fun i y => f i y - f' i y) x := by
  simpa [sub_eq_add_neg] using sum (f := ![f, fun i y => -f' i y]) (Fin.forall_fin_two.2 ⟨a, b.map (-.id ..)⟩)

theorem prod {f : κ → ι → E → ℝ} (h : ∀ k, Mild R (f k) x) (s : Finset κ) : Mild R (fun i y => ∏ k ∈ s, f k i y) x := by
  induction s using cons_induction with
  | empty => exact const (.const 1)
  | cons k s _ ih => simpa only [prod_cons] using (h k).mul ih

theorem bump {f : ι → E → ℝ} (h : Mild R f x) : Mild R (fun i y => Sample.bump (f i y)) x :=
  comp (g := fun _ => Sample.bump) ⟨fun _ => Sample.bump.contDiffAt, 0, fun k =>
    (((Sample.bump.contDiff (n := k)).continuous_iteratedFDeriv le_rfl).bounded_above_of_compact_support (Sample.bump.hasCompactSupport.iteratedFDeriv k)).imp
      fun _ h _ => by simpa using h _⟩ h

theorem of_support (p : ι → Prop) (h : Mild (fun i : Subtype p => R i) (f ·) (x ·)) (z : ∀ i, ¬p i → f i =ᶠ[𝓝 (x i)] fun _ => 0) : Mild R f x := by
  refine ⟨fun i => by_cases (fun a => h.1 ⟨i, a⟩) fun a => contDiffAt_const.congr_of_eventuallyEq (z i a), h.power.exists.imp fun C h k =>
    ((eventually_ge_atTop 0).and (h k)).exists.imp fun A l i => by_cases (fun a => l.2 k le_rfl ⟨i, a⟩) fun a => ?_⟩
  simpa [((z i a).iteratedFDeriv ℝ k).self_of_nhds] using mul_nonneg l.1 (pow_pos (pow_pos (big_pos _) _) _).le

end Mild
end GaussianTensorProducts.Cycle.Sample
