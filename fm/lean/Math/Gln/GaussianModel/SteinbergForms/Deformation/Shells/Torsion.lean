import Gln.GaussianModel.SteinbergForms.Deformation.Shells.PeriodicValuations

noncomputable section

namespace SteinbergForms.Deform.Shell

open SteinbergRankThree.Half Filter Topology IsUltrametricDist
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal

structure Stair (n d : ℕ) (s : ℤ → ℤ) : Prop where
  step (k) : s (k + 1) = s k ∨ s (k + 1) = s k + 1
  period (k : ℤ) : s (k + n) = s k + d
  pos : 0 < d

namespace Stair

variable {n d : ℕ} {s : ℤ → ℤ} (h : Stair n d s)
include h

theorem mono : Monotone s := monotone_int_of_le_succ fun k => by have := h.step k; omega

theorem rising : Rising n d fun k => s k := ⟨Int.cast_mono.comp h.mono, by simp [h.period], mod_cast h.pos⟩

theorem add_mul (k t : ℤ) : s (k + n * t) = s k + d * t := by
  induction t with
  | zero => simp
  | succ t e => simp only [mul_add_one, ← add_assoc, h.period, e]
  | pred t e => have := h.period (k + n * (-t - 1)); ring_nf at *; linarith

theorem exists_inverse : ∃ e : ℤ → ℤ, ∀ k ν, k ≤ e ν ↔ s k ≤ ν := by
  have p : (0 : ℤ) < d := mod_cast h.pos
  choose e a b using fun ν => Int.exists_greatest_of_bdd (P := (s · ≤ ν))
    ⟨0 + n * (|ν - s 0| + 1), fun k l => (h.mono.reflect_lt (by rw [h.add_mul]; nlinarith [le_abs_self (ν - s 0), abs_nonneg (ν - s 0)])).le⟩
    ⟨0 + n * -|ν - s 0|, by rw [h.add_mul]; nlinarith [neg_abs_le (ν - s 0), abs_nonneg (ν - s 0)]⟩
  exact ⟨e, fun k ν => ⟨fun l => (h.mono l).trans (a ν), b ν k⟩⟩

def inv : ℤ → ℤ := h.exists_inverse.choose

theorem le_inv {k ν} : k ≤ h.inv ν ↔ s k ≤ ν := h.exists_inverse.choose_spec k ν

theorem inv_lt {k ν} : h.inv ν < k ↔ ν < s k := lt_iff_lt_of_le_iff_le h.le_inv

set_option warning.simp.varHead false in
@[scoped simp] theorem apply_inv (ν) : s (h.inv ν) = ν ∧ s (h.inv ν + 1) = ν + 1 := by
  have := h.le_inv.1 (le_refl (h.inv ν)); have := h.inv_lt.1 (lt_add_one (h.inv ν)); have := h.step (h.inv ν); omega

theorem inv_period (ν : ℤ) : h.inv (ν + d) = h.inv ν + n := eq_of_forall_le_iff fun k => by
  rw [← sub_add_cancel k n, h.le_inv, h.period, add_le_add_iff_right, add_le_add_iff_right, h.le_inv]

theorem lt_inv {k ν} : k < h.inv ν ↔ s (k + 1) ≤ ν := h.le_inv

theorem inv_apply {k} (t : s (k + 1) ≠ s k) : h.inv (s k) = k :=
  (not_lt.1 (by have := h.step k; rw [h.lt_inv]; omega)).antisymm (h.le_inv.2 le_rfl)

variable [SteinbergRankThree.Datum]

theorem mean_le (k) : mean (s ·) k ≤ s k + 2 := h.rising.mean_le_add (fun k => by obtain e | e := h.step k <;> simp [e]) k

theorem lt_mean {k} (t : s (k + 1) ≠ s k) : s k + 1 < mean (s ·) k := by
  have a := h.rising.mean_succ k; have b := h.rising.lt_mean (k + 1)
  simp only [(h.step k).resolve_left t, Int.cast_add, Int.cast_one] at a b; nlinarith [two_le]

def model (ν : ℤ) : ℝ := polygon (s ·) (h.inv ν)

theorem model_apply (k) : ℓ ^ k * h.model (s k) = mean (s ·) k - s k := by rw [model, h.rising.polygon_congr (k := k) (by simp), mean]; ring

theorem model_sub (k ν : ℤ) : ℓ ^ k * (h.model ν - h.model (ν + 1)) = ℓ ^ (k - h.inv ν) := by
  rw [model, h.rising.polygon_eq, model, h.rising.polygon_congr (k := h.inv (ν + 1)) (by simp)]
  simp [zpow_sub₀ Shell.pos.ne', div_eq_mul_inv]

theorem model_anti : Antitone h.model := antitone_int_of_succ_le fun ν => sub_nonneg.1 (by simpa using (zpow_pos Shell.pos _).le.trans (h.model_sub 0 ν).ge)

theorem model_period (ν : ℤ) : ℓ ^ (n : ℤ) * h.model (ν + d) = h.model ν := by
  have := h.rising.mean_period (h.inv ν)
  simp only [mean, h.period, zpow_add₀ Shell.pos.ne', Int.cast_add, Int.cast_natCast] at this
  exact mul_left_cancel₀ (zpow_pos Shell.pos (h.inv ν)).ne' (by simp only [model, inv_period]; linarith)

theorem tendsto_model : Tendsto h.model atTop (𝓝 0) := by
  have t := tendsto_atTop_ciInf h.model_anti ⟨0, Set.forall_mem_range.2 fun _ => h.rising.polygon_nonneg _⟩
  have e := tendsto_nhds_unique (((t.comp (tendsto_atTop_add_const_right _ (d : ℤ) tendsto_id)).const_mul _).congr h.model_period) t
  rwa [eq_zero_of_mul_eq_self_left (one_lt_zpow₀ one_lt (mod_cast h.rising.n_pos)).ne' e] at t

end Stair

variable [SteinbergRankThree.Datum] {n d : ℕ} {top top' : ℤ → ℝ} {μ μ' : ℤ → Cl} {w : ℤ → ℤ → Cl} {k ν : ℤ} {v : ℝ}

structure Expansion (n d : ℕ) (top : ℤ → ℝ) (μ : ℤ → Cl) (w : ℤ → ℤ → Cl) : Prop where
  lt_one (ν k : ℤ) : ‖w ν k‖₊ < 1
  roots (ν : ℤ) : IsRoots (w ν)
  period (ν k : ℤ) : w (ν + d) (k + n) = w ν k
  lead {k : ℤ} {v : ℝ} (S : Finset ℤ) : v < top k → (∀ ν ∈ S, ‖ℓ ^ ν * w ν k‖₊ ≤ lev v) → (∀ ν ∉ S, ‖ℓ ^ ν * w ν k‖₊ < lev v) → ‖μ k - ∑ ν ∈ S, ℓ ^ ν * w ν k‖₊ < lev v

namespace Expansion

open scoped Stair

variable (E : Expansion n d top μ w)
include E

theorem congr (l : ∀ k, top' k ≤ top k) (h : ∀ k, ‖μ' k - μ k‖₊ ≤ lev (top' k)) : Expansion n d top' μ' w :=
  ⟨E.lt_one, E.roots, E.period, fun S t a b => by simpa using add_lt ((h _).trans_lt (lev_lt.2 t)) (E.lead S (t.trans_le (l _)) a b)⟩

theorem mono (l : ∀ k, top' k ≤ top k) : Expansion n d top' μ w := E.congr l (by simp)

theorem scale (t : ℤ) : Expansion n d (top · + t) (ℓ ^ t * μ ·) fun ν => w (ν - t) := by
  refine ⟨fun _ => E.lt_one _, fun _ => E.roots _, fun ν k => by rw [add_sub_right_comm, E.period], fun {k v} S l a b => ?_⟩
  have e (ν) : (ℓ : Cl) ^ ν * w (ν - t) k = ℓ ^ t * (ℓ ^ (ν - t) * w (ν - t) k) := by rw [← mul_assoc, ← zpow_add₀ (NeZero.ne _), add_sub_cancel]
  simp only [e, ← Finset.mul_sum, ← mul_sub, nnnorm_mul ((ℓ : Cl) ^ t), nnnorm_ell_zpow, lev_mul_le, lev_mul_lt] at a b ⊢
  have := E.lead (k := k) (v := v - t) (S.map (Equiv.subRight t).toEmbedding) (by linarith) (Finset.forall_mem_map.2 a)
    fun ν m => by simpa only [add_sub_cancel_right] using b (ν + t) (by simpa using m)
  rwa [Finset.sum_map] at this

theorem term_le (k) : ‖ℓ ^ ν * w ν k‖₊ ≤ lev (ν + ℓ ^ k * v) ↔ ‖w ν 0‖₊ ≤ lev v := by
  rw [nnnorm_mul, nnnorm_ell_zpow, lev_mul_le, add_sub_cancel_left, (E.roots ν).le_iff]

theorem term_lt (k) : ‖ℓ ^ ν * w ν k‖₊ < lev (ν + ℓ ^ k * v) ↔ ‖w ν 0‖₊ < lev v := by
  rw [nnnorm_mul, nnnorm_ell_zpow, lev_mul_lt, add_sub_cancel_left, (E.roots ν).lt_iff]

theorem term_eq (k) : ‖ℓ ^ ν * w ν k‖₊ = lev (ν + ℓ ^ k * v) ↔ ‖w ν 0‖₊ = lev v := by simp only [eq_iff_le_not_lt, E.term_le, E.term_lt]

theorem lt (t : v < top k) (h : ∀ ν, ‖ℓ ^ ν * w ν k‖₊ < lev v) : ‖μ k‖₊ < lev v := by simpa using E.lead ∅ t (by simp) fun ν _ => h ν

theorem le (t : v < top k) (h : ∀ ν, ‖ℓ ^ ν * w ν k‖₊ ≤ lev v) : ‖μ k‖₊ ≤ lev v := not_lt.1 fun l => by
  obtain ⟨u, e⟩ := exists_lev l.ne_bot
  rw [e] at l; exact (E.lt ((lev_lt.1 l).trans t) fun ν => (h ν).trans_lt l).ne e

theorem single (t : v < top k) (e : ‖ℓ ^ ν * w ν k‖₊ = lev v) (h : ∀ i ≠ ν, ‖ℓ ^ i * w i k‖₊ < lev v) : ‖μ k‖₊ = lev v :=
  eq_of_sub_lt (E.lead {ν} t (by simpa only [Finset.mem_singleton, forall_eq] using e.le) (by simpa only [Finset.mem_singleton])) (by rwa [Finset.sum_singleton])

theorem dominant {ω : ℤ → ℝ} (l : ∀ i, ‖w i 0‖₊ ≤ lev (ω i)) (e : ‖w ν 0‖₊ = lev (ω ν)) (t : ν + ℓ ^ k * ω ν < top k)
    (left : ∀ i < ν, 1 < ℓ ^ k * (ω i - ω (i + 1))) (right : ∀ i > ν, ℓ ^ k * (ω i - ω (i + 1)) < 1)
    (mid : ℓ ^ k * (ω ν - ω (ν + 1)) < 1 ∨ ℓ ^ k * (ω ν - ω (ν + 1)) = 1 ∧ ‖w (ν + 1) 0‖₊ ≠ lev (ω (ν + 1))) : ‖μ k‖₊ = lev (ν + ℓ ^ k * ω ν) := by
  refine E.single t ((E.term_eq k).2 e) fun i n => ?_
  have b := (E.term_le k).2 (l i)
  obtain h | rfl | h : i < ν ∨ i = ν + 1 ∨ ν + 1 < i := by omega
  · exact b.trans_lt (lev_lt.2 (gt_of_steps (g := fun i => i + ℓ ^ k * ω i) h fun j x => by push_cast; linarith [left j x]))
  · obtain m | m := mid
    · exact b.trans_lt (lev_lt.2 (by push_cast; linarith))
    · exact ((E.term_lt k).2 ((l _).lt_of_ne m.2)).trans_le (lev_le.2 (by push_cast; linarith))
  · refine b.trans_lt (lev_lt.2 (lt_of_le_of_lt ?_ (lt_of_steps (g := fun i => i + ℓ ^ k * ω i) h fun j x => by push_cast; linarith [right j x])))
    push_cast; obtain m | m := mid <;> linarith

variable {s : ℤ → ℤ} (h : Stair n d s) (t : ∀ k, s k + 2 < top k) (z : ∀ k, s (k + 1) ≠ s k → ‖μ k‖₊ < lev (s k + 2))
include h t z

theorem exists_shell : (∀ ν, ‖w ν 0‖₊ ≤ lev (h.model ν)) ∨ ∃ N > 0, ∀ ν, ‖w ν 0‖₊ = lev (h.model (ν + N)) := by
  have up {k i} (x : i < s k) : 1 < ℓ ^ k * (h.model i - h.model (i + 1)) := h.model_sub .. ▸ one_lt_zpow₀ one_lt (sub_pos.2 (h.inv_lt.2 x))
  have down {k i} (x : s (k + 1) ≤ i) : ℓ ^ k * (h.model i - h.model (i + 1)) < 1 := h.model_sub .. ▸ zpow_lt_one_of_neg₀ one_lt (sub_neg.2 (h.lt_inv.2 x))
  have mid (i) : ℓ ^ h.inv i * (h.model i - h.model (i + 1)) = 1 := by simp [h.model_sub]
  have two (i) : ℓ ^ h.inv i * h.model i ≤ 2 := by simpa using (h.model_apply (h.inv i)).trans_le (sub_le_iff_le_add'.2 (h.mean_le _))
  have no {i : ℤ} {v} (l : v ≤ (i : ℝ) + 2) (e : v < top (h.inv i) → ‖μ (h.inv i)‖₊ = lev v) : False :=
    l.not_gt (by simpa [e (l.trans_lt (by simpa using t (h.inv i)))] using z (h.inv i))
  have per (ν : ℤ) : w (ν + d) n = w ν 0 := by simpa using E.period ν 0
  obtain ⟨N, l⟩ : ∃ N : ℕ, ∀ ν, ‖w ν 0‖₊ ≤ lev (h.model (ν + N)) := by
    refine (eventually_all (l := atTop).2 fun j : Fin d => ?_).exists.imp fun N => periodic_all h.pos fun ν => ?_
    · obtain ⟨B, a, b⟩ := exists_between (E.lt_one j 0)
      obtain ⟨v, rfl⟩ := exists_lev a.ne_bot
      exact ((h.tendsto_model.comp (tendsto_atTop_add_const_left _ (j : ℤ) tendsto_natCast_atTop_atTop)).eventually_le_const (lev_lt_one.1 b)).mono
        fun N x => a.le.trans (lev_le.2 x)
    · rw [← (E.roots _).le_iff n, per, add_right_comm, h.model_period]
  induction N with
  | zero => exact .inl (by simpa using l)
  | succ N ih =>
  simp only [Nat.cast_succ, ← add_assoc] at l
  by_cases! e : ∃ ν, ‖w ν 0‖₊ = lev (h.model (ν + N + 1))
  · obtain ⟨ν, e⟩ := e
    have k (i) (x : ν ≤ i) : ‖w i 0‖₊ = lev (h.model (i + N + 1)) := by
      induction i, x using Int.leInduction with
      | base => exact e
      | succ i _ e =>
        refine by_contra fun c => no (i := i + N + 1) ?_ fun t => E.dominant l e t (fun j x => ?_) (fun j x => ?_) (.inr ⟨?_, c⟩)
        · push_cast; linarith [two (i + N + 1), N.cast_nonneg (α := ℝ)]
        all_goals rw [add_right_comm _ 1 (N : ℤ)]
        exacts [up (by simpa), down (by simp; omega), mid _]
    have p : Function.Periodic (fun i => ‖w i 0‖₊ = lev (h.model (i + (N + 1)))) (d : ℤ) := fun i => by
      dsimp only; rw [← (E.roots _).eq_iff n, per, add_right_comm, h.model_period]
    refine .inr ⟨N + 1, by omega, fun i => ?_⟩
    obtain ⟨j, x, e⟩ := p.exists_mem_Ico (mod_cast h.pos) i ν
    exact e.mpr (add_assoc j N 1 ▸ k j x.1)
  refine ih (by_contra fun c => ?_)
  have p (N ν : ℤ) : ℓ ^ h.inv (ν + d) * h.model (ν + d + N) = ℓ ^ h.inv ν * h.model (ν + N) + 0 := by
    rw [h.inv_period, zpow_add₀ pos.ne', mul_assoc, add_right_comm, h.model_period, add_zero]
  obtain ⟨θ, ⟨x, y⟩, a, ν, e⟩ := exists_tight h.pos (a := fun ν => ‖w ν (h.inv ν)‖₊) (lo := fun ν => ℓ ^ h.inv ν * h.model (ν + (N + 1)))
    (hi := fun ν => ℓ ^ h.inv ν * h.model (ν + N)) 0 (by simp [h.inv_period, E.period]) (p _) (p _)
    (fun ν => by rw [(E.roots _).lt_iff, ← add_assoc]; exact (l ν).lt_of_ne (e ν)) (by simpa only [(E.roots _).le_iff])
  simp only [show ∀ c u v : ℝ, (1 - θ) * (c * u) + θ * (c * v) = c * ((1 - θ) * u + θ * v) by intros; ring, (E.roots _).le_iff, (E.roots _).eq_iff, ← add_assoc] at a e
  refine no (i := ν + N) ?_ fun t => E.dominant a e t (fun j b => ?_) (fun j b => ?_) (.inl ?_)
  · push_cast; nlinarith [two (ν + N), N.cast_nonneg (α := ℝ), mid (ν + N)]
  all_goals rw [add_right_comm _ 1 (N : ℤ)]
  · have := (one_le_zpow₀ one_lt.le (sub_nonneg.2 (h.le_inv.2 (by simp; omega)))).trans (h.model_sub (h.inv (ν + N)) (j + N + 1)).ge
    nlinarith [up (k := h.inv (ν + N)) (i := j + N) (by simpa)]
  · nlinarith [down (k := h.inv (ν + N)) (i := j + N) (by simp; omega), down (k := h.inv (ν + N)) (i := j + N + 1) (by simp; omega)]
  · nlinarith [mid (ν + N), down (k := h.inv (ν + N)) (i := ν + N + 1) (by simp)]

theorem torsion : (∀ k, ‖w (s k) k‖₊ ≤ lev (mean (s ·) k - s k) ∧ ‖μ k‖₊ ≤ lev (mean (s ·) k)) ∨
    ∀ k, (s (k + 1) ≠ s k → lev 1 ≤ ‖w (s k) k‖₊) ∧ (s (k + 1) = s k → lev (mean (s ·) k - 1) ≤ ‖μ k‖₊) := by
  refine (E.exists_shell h t z).imp (fun l k => ⟨?_, ?_⟩) fun ⟨N, p, e⟩ k => ⟨fun a => ?_, fun a => ?_⟩
  · rw [← h.model_apply, (E.roots _).le_iff]; exact l _
  · exact E.le ((h.mean_le k).trans_lt (t k)) fun ν => ((E.term_le k).2 (l ν)).trans (by simpa [Stair.model] using h.rising.mean_le_term k (h.inv ν))
  · rw [((E.roots _).eq_iff k).2 (e _), lev_le]; grw [h.model_anti (show s k + 1 ≤ s k + N by omega)]
    have := h.model_sub k (s k); rw [h.inv_apply a, sub_self, zpow_zero] at this
    linarith [h.model_apply k, h.mean_le k]
  · have v : ↑(s k - N) + ℓ ^ k * h.model (s k - N + N) ≤ mean (s ·) k - 1 := by
      rw [sub_add_cancel, h.model_apply]; push_cast; linarith [show (1 : ℝ) ≤ N from mod_cast p]
    have down {i} (x : s k - N ≤ i) : ℓ ^ k * (h.model (i + N) - h.model (i + 1 + N)) < 1 := by
      rw [add_right_comm, h.model_sub]; exact zpow_lt_one_of_neg₀ one_lt (sub_neg.2 (h.lt_inv.2 (by omega)))
    rwa [E.dominant (fun i => (e i).le) (e (s k - N)) (by linarith [h.mean_le k, t k]) (fun i x => ?_) (fun i x => down x.le) (.inl (down le_rfl)), lev_le]
    rw [add_right_comm, h.model_sub]; exact one_lt_zpow₀ one_lt (sub_pos.2 (h.inv_lt.2 (by omega)))

end Expansion

end SteinbergForms.Deform.Shell
