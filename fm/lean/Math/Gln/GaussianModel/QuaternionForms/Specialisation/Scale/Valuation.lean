import Gln.GaussianModel.QuaternionForms.Specialisation.Place.PoleRank

noncomputable section
namespace QuaternionForms.Special
open GaussianFoundations.Laurent Set Function Filter Topology Place

theorem Place.le_of_reals {x y : EReal} (h : ∀ s : ℝ, s < x → s ≤ y) : x ≤ y := EReal.ge_of_forall_gt_iff_ge.1 h

namespace Scale

variable {L L' E : Type} [CField L] [CField L'] [OpField E] {s s' t t' : ℝ} {z : Special L E} (S : z.Scale) {a b τ : L}

theorem le (h : S.Has s s' τ) : s ≤ s' := le_of_not_gt fun l => by
  obtain ⟨g, k⟩ := exists_apart_copy (Ring.inverse τ) τ
  have p := S.mul (S.smul g (S.inverse h)) h k
  have := ((S.vanishes p (by linarith)).mul_right (S.vanishes (S.inverse p) (by linarith)).1).2
  rw [Ring.mul_inverse_cancel _ (S.isUnit p)] at this; simp at this

theorem exists_apart {β : Type*} [MulAction 𝔖 β] [Nominal β] (l : s < s') (w : β) : ∃ t t' τ, s < t ∧ t' < s' ∧ S.Has t t' τ ∧ τ ⫫ w := by
  obtain ⟨r, p, l⟩ := exists_between l
  obtain ⟨r', l, q⟩ := exists_between l
  obtain ⟨t, t', τ, m, n, h⟩ := S.exists_has l
  obtain ⟨g, k⟩ := exists_apart_copy τ w
  exact ⟨t, t', _, p.trans_le m, n.trans_lt q, S.smul g h, k⟩

theorem le_val_iff : s ≤ S.val a ↔ ∀ t t' τ, S.Has t t' τ → -s < t → a ⫫ τ → a * τ ∈ z.finite := by
  refine ⟨fun l t t' τ h p => ?_, fun h => le_sSup ⟨s, h, rfl⟩⟩
  obtain ⟨_, ⟨r, k, rfl⟩, m⟩ := lt_sSup_iff.1 ((EReal.coe_lt_coe (neg_lt.1 p)).trans_le l)
  exact k t t' τ h (neg_lt.1 (mod_cast m))

theorem le_val_of_fresh {β : Type*} [MulAction 𝔖 β] [Nominal β] (w : β) (h : ∀ t t' τ, S.Has t t' τ → -s < t → w ⫫ τ → a * τ ∈ z.finite) : s ≤ S.val a :=
  S.le_val_iff.2 fun t t' τ k l p => by
    obtain ⟨g, e, q⟩ := p.exists_copy w
    simpa [e] using z.finite.smul_mem g (h t t' _ (S.smul g⁻¹ k) l (by simpa using q.smul g⁻¹))

theorem val_nonneg (h : a ∈ z.finite) : 0 ≤ S.val a := (S.le_val_iff (s := 0)).2 fun _ _ _ k l _ => mul_mem h (S.vanishes k (by linarith)).1

theorem vanishes_of_pos (h : 0 < S.val a) : z.Vanishes a := by
  obtain ⟨s, p, l⟩ := EReal.exists_between_coe_real h
  obtain ⟨t, t', τ, m, n, k, q⟩ := S.exists_apart (neg_lt_zero.2 (EReal.coe_pos.1 p)) a
  simpa only [Ring.mul_inverse_cancel_right _ _ (S.isUnit k)] using (S.vanishes (S.inverse k) (by linarith)).mul_left (S.le_val_iff.1 l.le _ _ _ k m q.symm)

theorem le_val (h : S.Has s s' τ) : s ≤ S.val τ := S.le_val_iff.2 fun _ _ _ k l p => (S.vanishes (S.mul h k p) (by linarith)).1
@[simp] theorem val_zero : S.val 0 = ⊤ := top_unique (le_of_reals (by simp [le_val_iff]))

theorem val_const (h : a ∈ consts L) (n : a ≠ 0) : S.val a = 0 :=
  (S.val_nonneg (z.finite.const_mem h)).antisymm' (le_of_not_gt fun p => n (by simpa [(S.vanishes_of_pos p).2] using (z.rank_const h).symm))

theorem val_add (a b : L) : min (S.val a) (S.val b) ≤ S.val (a + b) := le_of_reals fun _ l => S.le_val_of_fresh (a, b) fun _ _ τ k m p =>
  add_mul a b τ ▸ add_mem (S.le_val_iff.1 (lt_min_iff.1 l).1.le _ _ _ k m (prod_apart.1 p).1) (S.le_val_iff.1 (lt_min_iff.1 l).2.le _ _ _ k m (prod_apart.1 p).2)

theorem le_val_mul {r : ℝ} (h : s ≤ S.val a) (k : s' ≤ S.val b) (o : r ≤ s + s') : r ≤ S.val (a * b) := S.le_val_of_fresh b fun t t' τ H l p => by
  obtain ⟨r, r', σ, m, n, K, q⟩ := S.exists_apart (s := -s) (s' := t + s') (by linarith) (a, b, τ)
  simp only [apart_prod] at q
  obtain ⟨q₁, q₂, q₃⟩ := q
  have := mul_mem (S.le_val_iff.1 h _ _ _ K m q₁.symm) (S.le_val_iff.1 k _ _ _ (S.mul (S.inverse K) H (by apart)) (by linarith) (by apart))
  rwa [q₂.comm.mul_mul_mul_comm, Ring.mul_inverse_cancel_left _ _ (S.isUnit K)] at this

theorem val_mul (a b : L) : S.val a + S.val b ≤ S.val (a * b) := EReal.add_le_of_forall_lt fun _ h _ k =>
  let ⟨_, p, h⟩ := EReal.exists_between_coe_real h
  let ⟨_, q, k⟩ := EReal.exists_between_coe_real k
  (add_le_add p.le q.le).trans (S.le_val_mul h.le k.le le_rfl)

theorem le_val_left (h : a ∈ z.finite) (b : L) : S.val b ≤ S.val (a * b) := (le_add_of_nonneg_left (S.val_nonneg h)).trans (S.val_mul a b)
theorem le_val_right (h : b ∈ z.finite) (a : L) : S.val a ≤ S.val (a * b) := (le_add_of_nonneg_right (S.val_nonneg h)).trans (S.val_mul a b)

theorem le_val_of_finite (h : S.Has s s' τ) (f : a * τ ∈ z.finite) : (-s' : ℝ) ≤ S.val a := by
  simpa only [Ring.mul_inverse_cancel_right _ _ (S.isUnit h)] using (S.le_val (S.inverse h)).trans (S.le_val_left f _)

@[simp] theorem val_neg : S.val (-a) = S.val a :=
  have le (a) : S.val a ≤ S.val (-a) := by simpa using S.le_val_left (neg_mem (one_mem _)) a
  (le a).antisymm' (by simpa using le (-a))

@[simp] theorem val_smul (g : 𝔖) : S.val (g • a) = S.val a :=
  have le (g : 𝔖) (a) : S.val a ≤ S.val (g • a) := le_of_reals fun _ h => S.le_val_iff.2 fun _ _ _ k l p => by
    simpa using z.finite.smul_mem g (S.le_val_iff.1 h.le _ _ _ (S.smul g⁻¹ k) l (by simpa using p.smul g⁻¹))
  (le g a).antisymm' (by simpa using le g⁻¹ (g • a))

theorem isClosed_le_val (e : EReal) : IsClosed {a | e ≤ S.val a} := IsSeqClosed.isClosed fun x _ h t => le_of_reals fun _ l =>
  S.le_val_of_fresh x fun _ _ τ k m p =>
    z.isClosed_finite.mem_of_tendsto (t.mul_const τ) (.of_forall fun n => S.le_val_iff.1 (l.le.trans (h n)) _ _ _ k m (p.apply n))

theorem mul_val_eq {w : L → EReal} {c : ℝ} (p : 0 < c) (mul : ∀ a b, w a + w b ≤ w (a * b)) (fin : ∀ a ∈ z.finite, 0 ≤ w a)
    (pos : ∀ a, 0 < w a → a ∈ z.finite) (has : ∀ s s' τ, S.Has s s' τ → (c * s : ℝ) ≤ w τ) (a : L) : c * S.val a = w a := by
  have ex (r : ℝ) : ∃ s, c * s = r := mul_left_surjective₀ p.ne' r
  have mono {x y : EReal} (l : x ≤ y) : c * x ≤ c * y := mul_le_mul_of_nonneg_left l (mod_cast p.le)
  refine le_antisymm (le_of_reals fun r l => ?_) (le_of_reals fun r l => ?_) <;> obtain ⟨s, rfl⟩ := ex r
  · obtain ⟨r, m, l⟩ := EReal.exists_between_coe_real (lt_of_not_ge fun k : S.val a ≤ s => l.not_ge (mono k))
    obtain ⟨t, t', τ, m, n, k, q⟩ := S.exists_apart (neg_lt_neg (EReal.coe_lt_coe_iff.1 m)) a
    rw [← Ring.mul_inverse_cancel_right τ a (S.isUnit k)]
    grw [← mul, ← fin _ (S.le_val_iff.1 l.le _ _ _ k m q.symm), ← has _ _ _ (S.inverse k), zero_add]
    exact EReal.coe_le_coe (by nlinarith)
  · refine mono (x := s) (S.le_val_iff.2 fun t t' τ k m _ => pos _ ?_)
    grw [← mul, ← l.le, ← has _ _ _ k]
    norm_cast; nlinarith

theorem val_eq {w : L → EReal} (mul : ∀ a b, w a + w b ≤ w (a * b)) (fin : ∀ a ∈ z.finite, 0 ≤ w a) (pos : ∀ a, 0 < w a → a ∈ z.finite)
    (has : ∀ s s' τ, S.Has s s' τ → s ≤ w τ) : S.val = w := funext (by simpa using S.mul_val_eq one_pos mul fin pos (by simpa only [one_mul]))

theorem val_map {E' : Type} [OpField E'] {z' : Special L' E'} (S' : z'.Scale) (φ : L →ₒ L') (f : ∀ a, φ a ∈ z'.finite ↔ a ∈ z.finite) {c : ℝ} (p : 0 < c)
    (has : ∀ s s' τ, S.Has s s' τ → (c * s : ℝ) ≤ S'.val (φ τ)) (a : L) : S'.val (φ a) = c * S.val a :=
  .symm <| S.mul_val_eq (w := fun a => S'.val (φ a)) p (by simp [val_mul]) (fun a m => S'.val_nonneg ((f a).2 m))
    (fun a h => (f a).1 (S'.vanishes_of_pos h).1) has a

def bounded : Subring L where
  carrier := {a | ⊥ < S.val a}
  mul_mem' h k := (EReal.bot_lt_add_iff.2 ⟨h, k⟩).trans_le (S.val_mul ..)
  one_mem' := EReal.bot_lt_zero.trans_le (S.val_nonneg (one_mem _))
  add_mem' h k := (lt_min h k).trans_le (S.val_add ..)
  zero_mem' := by simp
  neg_mem' := by simp

theorem finite_subset_closure (h : a ∈ z.finite) : a ∈ closure {a | ⊥ < S.val a} := subset_closure (EReal.bot_lt_zero.trans_le (S.val_nonneg h))

@[irreducible] def tight (S : z.Scale) : CSubring L :=
  ⟨S.bounded.topologicalClosure, fun _ m => S.finite_subset_closure (z.finite.const_mem m),
    fun g _ m => map_mem_closure (continuous_const_smul g) m fun _ h => lt_of_lt_of_eq h (S.val_smul g).symm⟩

theorem coe_tight : (S.tight : Set L) = closure {a | ⊥ < S.val a} := by unfold tight; rfl
theorem isClosed_tight : IsClosed (S.tight : Set L) := S.coe_tight ▸ isClosed_closure
theorem finite_le_tight : z.finite ≤ S.tight := fun _ h => S.coe_tight.ge (S.finite_subset_closure h)

theorem exists_pol_lt (h : a ∈ S.tight) {ε : ℝ} (p : 0 < ε) : ∃ s : ℝ, ∀ τ, s ≤ S.val τ → z.pol (a * τ) < ε := by
  obtain ⟨b, m, d⟩ := Metric.mem_closure_iff.1 (S.coe_tight.le h) ε p
  obtain ⟨s, -, l⟩ := EReal.exists_between_coe_real m
  refine ⟨1 - s, fun τ k => ?_⟩
  grw [z.pol_le (S.vanishes_of_pos (one_pos.trans_le (S.le_val_mul (r := 1) l.le k (by simp)))).1, ← sub_mul, rank_mul_le_left]
  rwa [← dist_eq_norm]

theorem mem_tight : a ∈ S.tight ↔ ∀ ε > 0, ∃ s s' τ, S.Has s s' τ ∧ z.pol (a * τ) < ε := by
  refine ⟨fun h ε p => ?_, fun h => S.coe_tight.ge (Metric.mem_closure_iff.2 fun ε p => ?_)⟩
  · obtain ⟨s, k⟩ := S.exists_pol_lt h p
    obtain ⟨t, t', τ, l, -, H⟩ := S.exists_has (lt_add_one s)
    exact ⟨t, t', τ, H, k τ ((EReal.coe_le_coe l).trans (S.le_val H))⟩
  obtain ⟨s, s', τ, H, l⟩ := h ε p
  obtain ⟨b, m, d⟩ := (Metric.infDist_lt_iff ⟨0, zero_mem _⟩).1 l
  have e := Ring.inverse_mul_cancel_right τ b (S.isUnit H)
  refine ⟨b * Ring.inverse τ, (EReal.bot_lt_coe _).trans_le (S.le_val_of_finite H (e.symm ▸ m)), ?_⟩
  rwa [dist_eq_norm, ← rank_mul_unit (S.isUnit H), sub_mul, e, ← dist_eq_norm]

theorem mem_tight_of_inverse {R : CSubring L} (r : R.Resolves) (h : ∀ q ∈ R, IsUnit q → Ring.inverse q ∈ S.tight) (a : L) : a ∈ S.tight := by
  obtain ⟨γ, m, ρ, n, e⟩ := r a
  simpa [inverse_eq (mul_eq_one_symm e)] using add_mem (h ρ n (.of_mul_eq_one_right _ e)) (S.tight.const_mem m)

end QuaternionForms.Special.Scale
