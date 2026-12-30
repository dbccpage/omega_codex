import Gln.GaussianModel.SteinbergRankThree.Lamination.Ideals.Sections
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ideals.StrictInequalities
import Gln.GaussianModel.SteinbergRankThree.Separation.DiagonalIdeals

noncomputable section

namespace SteinbergRankThree.Lam.Ideals

open GaussianFoundations Maass RankTwoForms Half Function Filter Topology Finset
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] {h : ι → Gt} {a b : ι}
  {ψ φ α β χ : Profile 𝔾} {w η : ℝ} {n : ℕ} {V : Set Gt} {u : Gt}

theorem exists_framings (F : Fin n → Frame K 𝔾 Point) {l} (A : Frame.Apart (frames K) (rate * w) l) (e : List.ofFn F = l := by simp) :
    ∃ (T : DisjointFramings K (Fin n)) (h : _), (∀ a, frame T h a = F a) ∧ ∀ a, w ≤ (T a).w := by
  subst e
  choose T h e using List.forall_mem_ofFn_iff.1 A.mem
  obtain rfl := funext e
  refine ⟨⟨T, fun a b n => ?_⟩, h, fun _ => rfl, fun a => le_of_mul_le_mul_left (List.forall_mem_ofFn_iff.1 A.wide a) rate_pos⟩
  exact n.lt_or_gt.elim (List.pairwise_ofFn.1 A.sites ·) fun l => (List.pairwise_ofFn.1 A.sites l).symm

theorem exists_framings_lt (F : Fin n → Frame K 𝔾 Point) {l} (A : Frame.Apart (frames K) (rate * (w + 1)) l) (e : List.ofFn F = l := by simp) :
    ∃ (T : DisjointFramings K (Fin n)) (h : _), (∀ a, frame T h a = F a) ∧ ∀ a, w < (T a).w :=
  let ⟨T, h, e, W⟩ := exists_framings F A e; ⟨T, h, e, fun a => (lt_add_one w).trans_le (W a)⟩

def steps (η : ℝ) (ψ : Profile 𝔾) (u : Gt) : ℕ := ⌈ψ u / η⌉₊

theorem le_steps (p : 0 < η) (ψ u) : ψ u ≤ steps η ψ u * η := (div_le_iff₀ p).1 (Nat.le_ceil _)

theorem steps_le (p : 0 < η) (ψ u) : steps η ψ u * η ≤ ψ u + η := (mul_comm ..).trans_le (above_lt_add p ψ u).le

theorem steps_eq_zero (l : tsupport ψ ⊆ V) (u) (n : u ∉ V) : steps η ψ u = 0 := by simp [steps, image_eq_zero_of_notMem_tsupport (mt (@l u) n)]

variable (s : Sparse graphSpread V)
include s

theorem fits {T : DisjointFramings K ι} (l : tsupport ψ ⊆ V) (W : ∀ a, w < (T a).w) (k : graphCostWidth * ψ.peak ≤ w := by simp) : Fits T ψ :=
  ⟨s.mono le_rfl ((subset_tsupport ψ).trans l), fun a => k.trans_lt (W a)⟩

theorem whole_steps (l : tsupport ψ ⊆ V) (p : 0 < η) (k : ψ.peak ≤ n * η) : Whole n (steps η ψ) :=
  ⟨fun u => Nat.ceil_le.2 ((div_le_iff₀ p).2 ((ψ.le_peak u).trans k)), (ψ.continuous.div_const η).measurable.nat_ceil, _, ψ.hasCompactSupport,
    s.mono le_rfl l, steps_eq_zero le_rfl⟩

omit s in
theorem sec_steps [DecidableEq ι] {T : DisjointFramings K ι} (f : Fits T ψ) (p : 0 < η) (d : a ≠ b := by decide) :
    sec T (fun g z => near h a b (steps η ψ ·) g z ^ η) ≤ (frame T h a).D (frame T h b) ψ :=
  sec_le_D f d fun _ _ => near_rpow_le p.le (le_steps p ψ)

theorem disjoint (k : tsupport ψ ⊆ V) (l : tsupport φ ⊆ V) (d : Disjoint (tsupport ψ) (tsupport φ)) :
    ∃ w, ∀ T T', Frame.Apart (frames K) w [T, T'] → T.space ⊓ T'.space ≤ T.D T' ψ ⊔ T.D T' φ := by
  obtain ⟨n, p⟩ := exists_nat_ge (ψ.peak ⊔ φ.peak)
  refine ⟨rate * (((n * graphCostWidth : ℕ) * 3 : ℝ) ⊔ (graphCostWidth * ψ.peak ⊔ graphCostWidth * φ.peak) + 1), fun T₀ T₁ A => ?_⟩
  obtain ⟨T, h, e, W⟩ := exists_framings_lt ![T₀, T₁] A
  obtain ⟨rfl, rfl⟩ : frame T h 0 = T₀ ∧ frame T h 1 = T₁ := ⟨e 0, e 1⟩
  have m : ∀ k, tsupport (![ψ, φ] k) ⊆ V := Fin.forall_fin_two.2 ⟨k, l⟩
  refine le_trans (by simp [sec_one, T.space_eq]) (sec_le (T := T) (x := 1) (t := 1) (w := 3)
    (fun k => (whole_steps (n := n) s (m k) one_pos ?_).isNefAfterTwistsCost_near h zero_ne_one) (by simp) (by norm_num) (fun a => le_sup_left.trans_lt (W a))
    (fun g z => ?_) fun k => (sec_steps (fits s (m k) W (by fin_cases k <;> simp)) one_pos).trans ?_)
  · fin_cases k <;> simp [sup_le_iff.1 p]
  · obtain ⟨u, r, -, e⟩ := exists_near s h 0 1 g z
    obtain ⟨k, n⟩ : ∃ k, u ∉ tsupport (![ψ, φ] k) := Fin.exists_fin_two.2 (not_or_of_imp (d.notMem_of_mem_left ·))
    exact ⟨k, by simp [e _ (steps_eq_zero (m k)), steps_eq_zero le_rfl u n]⟩
  · fin_cases k <;> simp

theorem triangle {T₀ T₁ T₂} (a : tsupport α ⊆ V) (b : tsupport β ⊆ V) (c : tsupport χ ⊆ V)
    (H : ∀ u ∈ tsupport α, ∀ v ∈ tsupport β, α u + β v < χ (v * u))
    (A : Frame.Apart (frames K) (rate * ((4 * graphCostWidth + 1) * (α.peak + β.peak + χ.peak))) [T₀, T₁, T₂]) :
    T₀.D T₂ χ ⊓ T₁.space ≤ T₀.D T₁ α ⊔ T₁.D T₂ β := by
  obtain ⟨T, h, e, W⟩ := exists_framings ![T₀, T₁, T₂] A
  obtain ⟨rfl, rfl, rfl⟩ : frame T h 0 = T₀ ∧ frame T h 1 = T₁ ∧ frame T h 2 = T₂ := ⟨e 0, e 1, e 2⟩
  clear e A
  have pa := α.peak_nonneg; have pb := β.peak_nonneg; have pc := χ.peak_nonneg
  generalize e : α.peak + β.peak + χ.peak = t at W
  have pt : 0 ≤ t := by linarith
  have W (a) : 4 * graphCostWidth * t < (T a).w := by obtain rfl | p := pt.eq_or_lt <;> linarith [W a, (T a).pos]
  have fit {ψ : Profile 𝔾} (l : tsupport ψ ⊆ V) (k : ψ.peak ≤ t) : Fits T ψ := fits s l W (by grw [k]; gcongr; norm_cast; omega)
  have W (a) : ∀ᶠ η : ℝ in 𝓝 0, 4 * graphCostWidth * (t + η) * (1 + η) < (T a).w :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using W a)
  obtain ⟨η, p, H, W⟩ := ((margin_triangle H).and (eventually_all.2 W)).exists_gt
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, t ≤ n * η ∧ n * η ≤ t + η := ⟨⌈t / η⌉₊, (div_le_iff₀ p).1 (Nat.le_ceil _), by
    grw [Nat.ceil_lt_add_one (by positivity)]; exact le_of_eq (by field)⟩
  have A := whole_steps (n := n) s a p (by linarith); have B := whole_steps (n := n) s b p (by linarith)
  let f (k m : ℕ) := if m = 0 then 0 else m + k - n
  have F {m} (w : Whole n m) (k : Fin (2 * n + 1)) : Whole (2 * n) fun u => f k (m u) :=
    ⟨fun u => by have := w.le u; simp only [f]; split <;> omega, (measurable_from_nat (f := f k)).comp w.measurable,
      w.out.imp fun _ w => ⟨w.1, w.2.1, fun u m => ite_eq_left (w.2.2 u m)⟩⟩
  refine le_trans ?_ ((D_le_sec (T := T) (h := h) (a := 0) (b := 2) (fit c (by linarith)) (by decide) p).trans <| skoda (w := η * (1 + η))
    (fun k => ((F A k).isNefAfterTwistsCost_near h (a := 0) (b := 1) (by decide)).mul ((F B k.rev).isNefAfterTwistsCost_near h (a := 1) (b := 2) (by decide))) p.le (by nlinarith)
    (fun a => (W a).trans_le' ?_) (fun g z => ?_) fun t o e => ?_)
  · rw [T.space_eq]; refine le_inf (le_iInf fun a => ?_) inf_le_left
    fin_cases a; exacts [inf_le_of_left_le (Frame.D_le_left ..), inf_le_right, inf_le_of_left_le (Frame.D_le_right ..)]
  · grw [← hi]; push_cast; exact le_of_eq (by ring)
  · obtain ⟨u, r, x, e⟩ := exists_near s h 0 1 g z; obtain ⟨v, q, y, e'⟩ := exists_near s h 1 2 g z
    simp only [Pi.mul_apply, fun k => e (fun u => f k (steps η α u)) fun u m => ite_eq_left (steps_eq_zero a u m),
      fun k => e' (fun u => f k (steps η β u)) fun u m => ite_eq_left (steps_eq_zero b u m), Fin.val_rev]
    have la := A.le u; have lb := B.le v
    by_cases i : steps η α u = 0
    · exact ⟨.last _, by simpa [f, i, lb] using near_le_one⟩
    by_cases j : steps η β v = 0
    · exact ⟨0, by simpa [f, j, la] using near_le_one⟩
    have := (x.trans y).le (ψ := χ.lower (3 * η)) (t := (steps η α u + steps η β v : ℕ) * (η * (1 + η))) (by positivity) <| by
      have := H (u, v) ⟨not_imp_comm.1 (steps_eq_zero le_rfl u) i, not_imp_comm.1 (steps_eq_zero le_rfl v) j⟩
      grw [← mul_assoc, Nat.cast_add, add_mul, steps_le p, steps_le p]; exact this.le
    rw [NNReal.rpow_natCast_mul] at this
    simp only [f, ite_eq_right i, ite_eq_right j]
    obtain l | l := le_total r q
    · refine ⟨⟨n - steps η α u, by omega⟩, this.trans_eq ?_⟩
      rw [sup_of_le_right l, ← one_mul (q ^ _), ← pow_zero r]; congr 3 <;> dsimp only <;> omega
    · refine ⟨⟨n + steps η β v, by omega⟩, this.trans_eq ?_⟩
      rw [sup_of_le_left l, ← mul_one (r ^ _), ← pow_zero q]; congr 3 <;> dsimp only <;> omega
  have key (ψ) (c : Fin (2 * n + 1) → ℕ) (l : n * η ≤ ∑ k, c k * t k) (a b g z) :
      ∏ k, near h a b (fun u => f (c k) (steps η ψ u)) g z ^ t k ≤ near h a b ψ g z := by
    refine prod_near_le ψ.nonneg (fun _ _ => Nat.cast_nonneg _) o fun u => (le_steps p ψ u).trans ?_
    by_cases i : steps η ψ u = 0
    · simp [f, i]
    have z (k) : (steps η ψ u + c k - n : ℝ) ≤ f (c k) (steps η ψ u) := by rw [sub_le_iff_le_add]; norm_cast; simp only [f, ite_eq_right i]; omega
    refine le_trans ?_ (sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (z k) (o k))
    simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum, e]; linarith
  have one (m : _ → Gt → ℕ) (a b g z) : ∏ k, near h a b (m k ·) g z ^ t k ≤ 1 := prod_le_one fun k _ => NNReal.rpow_le_one near_le_one (o k)
  have : ∑ k : Fin _, (k : ℕ) * t k + ∑ k : Fin _, (k.rev : ℕ) * t k = 2 * n * η := by
    rw [← sum_add_distrib, ← e, mul_sum]; congr 1 with k; rw [← add_mul]; congr 1; norm_cast; rw [Fin.val_rev]; omega
  simp only [Pi.mul_apply, NNReal.mul_rpow, prod_mul_distrib]
  obtain l | l := le_total (n * η) (∑ k : Fin _, (k : ℕ) * t k)
  · exact le_sup_of_le_left (sec_le_D (fit a (by linarith)) (by decide) fun g z => mul_le_of_le_of_le_one (key _ _ l ..) (one ..))
  · exact le_sup_of_le_right (sec_le_D (fit b (by linarith)) (by decide) fun g z => mul_le_of_le_one_of_le (one ..) (key _ _ (by linarith) ..))

end SteinbergRankThree.Lam.Ideals
