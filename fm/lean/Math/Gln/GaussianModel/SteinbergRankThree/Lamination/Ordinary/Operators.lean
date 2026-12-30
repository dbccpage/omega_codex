import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.NullFunctions

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Topology Set Function
open scoped NNReal

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {𝕜 : Coef} {α : Type*}

namespace IsLinear

variable {A B : (P → Cl) → P → Cl} {f f' : P → Cl}

protected theorem zero (h : IsLinear 𝕜 A) : A 0 = 0 := by simpa using h.smul (zero_mem _) isFn_zero

protected theorem neg (h : IsLinear 𝕜 A) (a : IsFn 𝕜 f) : A (-f) = -A f := by simpa using h.smul (neg_mem (one_mem _)) a

protected theorem sub (h : IsLinear 𝕜 A) (a : IsFn 𝕜 f) (b : IsFn 𝕜 f') : A (f - f') = A f - A f' := by rw [sub_eq_add_neg, h.add (g := -f') a b.neg, h.neg b, sub_eq_add_neg]

protected theorem sum (h : IsLinear 𝕜 A) {s : Finset α} {f : α → P → Cl} (k : ∀ a ∈ s, IsFn 𝕜 (f a)) : A (∑ a ∈ s, f a) = ∑ a ∈ s, A (f a) := by
  induction s using Finset.cons_induction with
  | empty => exact h.zero
  | cons a s _ e =>
    rw [Finset.forall_mem_cons] at k
    rw [Finset.sum_cons, Finset.sum_cons, h.add k.1 (Finset.sum_fn s f ▸ .sum k.2), e k.2]

protected theorem id : IsLinear 𝕜 fun f : P → Cl => f := ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩

protected theorem comp (a : IsLinear 𝕜 A) (b : IsLinear 𝕜 B) : IsLinear 𝕜 fun f => A (B f) :=
  ⟨fun h => a.isFn (b.isFn h), fun h k => by rw [b.add h k, a.add (b.isFn h) (b.isFn k)], fun c h => by rw [b.smul c h, a.smul c (b.isFn h)]⟩

theorem sum_smul (h : IsLinear 𝕜 A) {s : Finset α} {c : α → Cl} {f : α → P → Cl} (m : ∀ a, c a ∈ 𝕜) (k : ∀ a, IsFn 𝕜 (f a)) :
    A (∑ a ∈ s, c a • f a) = ∑ a ∈ s, c a • A (f a) :=
  (h.sum fun a _ => (isFn_const (m a)).mul (k a)).trans (Finset.sum_congr rfl fun a _ => h.smul (m a) (k a))

theorem le_mul (h : IsLinear 𝕜 A) {Y : Set P} {z C D} (k : ∀ f ∈ Sec 𝕜 Y 1, ‖A f z‖₊ ≤ C) (m : f ∈ Sec 𝕜 Y fun _ => D) : ‖A f z‖₊ ≤ ℓ * C * D := by
  refine ge_of_tendsto (x := 𝓝[>] D) ((continuous_const_mul (ℓ * C)).continuousWithinAt) (eventually_nhdsWithin_of_forall fun E (l : D < E) => ?_)
  obtain ⟨n, a, b⟩ := NNReal.exists_mem_Ico_zpow l.ne_bot one_lt_ell
  have c : (ℓ : Cl) ^ (n + 1) ∈ 𝕜 := zpow_mem (natCast_mem ..) _
  have e (x : Cl) (B) : ‖(ℓ : Cl) ^ (n + 1) • x‖₊ ≤ B ↔ ‖x‖₊ ≤ ℓ ^ (n + 1) * B := by
    rw [nnnorm_smul, nnnorm_zpow, nnnorm_ell, inv_zpow, inv_mul_le_iff₀ (zpow_pos ell_pos _)]
  have := k ((ℓ : Cl) ^ (n + 1) • f) ⟨(isFn_const c).mul m.1, fun y q => (e ..).2 (by simpa using (m.2 y q).trans (l.trans b).le)⟩
  rw [h.smul c m.1, Pi.smul_apply, e] at this
  grw [this, zpow_add_one₀ ell_pos.ne', a, mul_rotate]

end IsLinear

variable {A B : σ → (P → Cl) → P → Cl} {f : σ → P → Cl}

theorem IsMult.isOper (h : IsMult f) : IsOper fun i g => f i * g :=
  ⟨h.isFn.imp fun _ h => h.mono fun _ h _ l => ⟨(h.mono l).mul, fun _ _ => mul_add .., fun _ _ => mul_smul_comm ..⟩, fun R =>
    ⟨R, (h.le R).imp fun _ h => h.mono fun _ h _ _ k z m => (nnnorm_mul ..).trans_le (mul_le_of_le_of_le_one (h z m) (k.2 z m))⟩⟩

theorem _root_.SteinbergRankThree.Half.IsFn.isOper {φ : P → P} (h : IsFn 𝕜 φ) : IsOper fun (_ : σ) f z => f (φ z) :=
  ⟨⟨𝕜, .of_forall fun _ _ l => ⟨(·.comp (h.mono l)), fun _ _ => rfl, fun _ _ => rfl⟩⟩, fun R =>
    (h.exists_mapsTo R).imp fun _ l => ⟨0, .of_forall fun _ _ _ k _ m => by simpa using k.2 _ (l m)⟩⟩

namespace IsOper

theorem eventually_linear (h : IsOper A) : ∀ᶠ 𝕜₀ : Coef in atTop, ∀ᶠ i in σ.𝒰, ∀ 𝕜 ≥ 𝕜₀, IsLinear 𝕜 (A i) :=
  let ⟨𝕜, a⟩ := h.linear; (eventually_ge_atTop 𝕜).mono fun _ l => a.mono fun _ a _ k => a _ (l.trans k)

protected theorem eventually (h : IsOper A) : ∀ᶠ 𝕜 : Coef in atTop, (∀ᶠ i in σ.𝒰, IsLinear 𝕜 (A i)) ∧
    ∀ R, ∃ R' t, ∀ᶠ i in σ.𝒰, ∀ f ∈ Sec 𝕜 (region P R') 1, ∀ z ∈ region P R, ‖A i f z‖₊ ≤ size t i :=
  h.eventually_linear.mono fun 𝕜 a => ⟨a.mono fun _ a => a _ le_rfl, fun R => let ⟨R', t, h⟩ := h.le R; ⟨R', t, h.mono fun _ h => h 𝕜⟩⟩

theorem bound (h : IsOper A) (R) :
    ∃ R' t, ∀ᶠ i in σ.𝒰, ∀ 𝕜 D, ∀ f ∈ Sec 𝕜 (region P R') fun _ => D, ∀ z ∈ region P R, ‖A i f z‖₊ ≤ size t i * D := by
  obtain ⟨⟨𝕜₀, a⟩, R', t, b⟩ := And.intro h.linear (h.le R)
  refine ⟨R', t + 1, ?_⟩
  filter_upwards [a, b, mul_size_le ℓ (lt_add_one t)] with i a b c 𝕜 D f k z m
  grw [← c]; exact (a (𝕜 ⊔ 𝕜₀) le_sup_right).le_mul (fun f k => b _ f k z m) ⟨k.1.mono le_sup_left, k.2⟩

theorem isMult (h : IsOper A) (m : IsMult f) : IsMult fun i => A i (f i) := by
  obtain ⟨𝕜, a, b⟩ := (h.eventually_linear.and m.eventually_isFn).exists
  refine ⟨⟨𝕜, (a.and b).mono fun _ h => (h.1 _ le_rfl).isFn h.2⟩, fun R => ?_⟩
  obtain ⟨R', t, c⟩ := h.bound R
  obtain ⟨s, d⟩ := m.le R'
  exact ⟨t + s, by filter_upwards [b, c, d] with i b c d; rw [size_add]; exact c 𝕜 _ _ ⟨b, d⟩⟩

theorem isNull (h : IsOper A) (m : IsMult f) (n : IsNull f) : IsNull fun i => A i (f i) := fun R s => by
  obtain ⟨⟨𝕜, b⟩, R', t, c⟩ := And.intro m.isFn (h.bound R)
  filter_upwards [b, c, n R' (s - t)] with i b c d; simpa [← size_add] using c 𝕜 _ _ ⟨b, d⟩

protected theorem congr (h : IsOper A) (e : ∀ᶠ i in σ.𝒰, ∀ 𝕜 f, IsFn 𝕜 f → A i f = B i f) : IsOper B := by
  refine ⟨h.linear.imp fun _ h => ?_, fun R => let ⟨R', t, h⟩ := h.le R; ⟨R', t, (h.and e).mono fun _ h 𝕜 f m => h.2 𝕜 f m.1 ▸ h.1 𝕜 f m⟩⟩
  filter_upwards [h, e] with i h e 𝕜 l
  exact ⟨fun a => e _ _ a ▸ (h 𝕜 l).isFn a, fun {f g} a b => by rw [← e _ _ a, ← e _ _ b, ← e _ (f + g) (a.add b), (h 𝕜 l).add a b],
    fun {c f} a b => by rw [← e _ _ b, ← e _ (c • f) ((isFn_const a).mul b), (h 𝕜 l).smul a b]⟩

protected theorem id : IsOper fun (_ : σ) (f : P → Cl) => f := (isFn_id (𝕜 := ⊥)).isOper

protected theorem zero : IsOper fun (_ : σ) (_ : P → Cl) _ => 0 := by simpa [Pi.mul_def] using (IsMult.const (σ := σ) (P := P) 0).isOper

protected theorem comp (a : IsOper A) (b : IsOper B) : IsOper fun i f => A i (B i f) := by
  obtain ⟨𝕜₀, c, d⟩ := (a.eventually_linear.and b.eventually_linear).exists
  refine ⟨⟨𝕜₀, (c.and d).mono fun _ h 𝕜 l => (h.1 𝕜 l).comp (h.2 𝕜 l)⟩, fun R => ?_⟩
  obtain ⟨R, s, a⟩ := a.bound R
  obtain ⟨R, t, b⟩ := b.le R
  refine ⟨R, s + t, ?_⟩
  filter_upwards [a, b, d] with i a b d 𝕜 f m
  rw [size_add]; exact a (𝕜 ⊔ 𝕜₀) _ _ ⟨(d _ le_sup_right).isFn (m.1.mono le_sup_left), b 𝕜 f m⟩

protected theorem add (a : IsOper A) (b : IsOper B) : IsOper fun i f z => A i f z + B i f z := by
  obtain ⟨𝕜₀, h⟩ := (a.eventually_linear.and b.eventually_linear).exists
  refine ⟨⟨𝕜₀, (h.1.and h.2).mono fun i h 𝕜 l => ?_⟩, fun R => ?_⟩
  · have a := h.1 𝕜 l; have b := h.2 𝕜 l
    exact ⟨fun h => (a.isFn h).add (b.isFn h), fun h k => by ext; simp [a.add h k, b.add h k, add_add_add_comm],
      fun c h => by ext; simp [a.smul c h, b.smul c h, mul_add]⟩
  obtain ⟨⟨S, s, a⟩, T, t, b⟩ := And.intro (a.le R) (b.le R)
  refine ⟨S ⊔ T, s ⊔ t, ?_⟩
  filter_upwards [a, b] with i a b 𝕜 f k z m
  grw [IsUltrametricDist.nnnorm_add_le_max, a 𝕜 f (Sec_mono (region_mono le_sup_left) (by simp) k) z m,
    b 𝕜 f (Sec_mono (region_mono le_sup_right) (by simp) k) z m]; simp

theorem mul_left (a : IsOper A) (m : IsMult f) : IsOper fun i g z => f i z * A i g z := m.isOper.comp a

theorem mul_right (a : IsOper A) (m : IsMult f) : IsOper fun i g z => A i g z * f i z := by simpa only [mul_comm] using a.mul_left m

protected theorem neg (a : IsOper A) : IsOper fun i f z => -A i f z := by simpa using a.mul_left (.const (-1))

protected theorem sub (a : IsOper A) (b : IsOper B) : IsOper fun i f z => A i f z - B i f z := by simpa only [sub_eq_add_neg] using a.add b.neg

protected theorem sum {s : Finset α} {A : α → σ → (P → Cl) → P → Cl} (h : ∀ a ∈ s, IsOper (A a)) : IsOper fun i f z => ∑ a ∈ s, A a i f z := by
  simpa only [Finset.sum_fn] using s.sum_induction A IsOper (fun _ _ => .add) .zero h

protected theorem subst (a : IsOper A) {φ : P → P} (h : IsFn 𝕜 φ) : IsOper fun i f z => A i f (φ z) := h.isOper.comp a

end IsOper

theorem IsProjection.nonneg {r} (h : IsProjection A r) : 0 ≤ r := let ⟨_, _, _, _, t, _⟩ := h.basis; ge_of_tendsto' t fun _ => by positivity

theorem IsProjection.idem {r} (h : IsProjection A r) : ∀ᶠ i in σ.𝒰, ∀ 𝕜 f, IsFn 𝕜 f → A i (A i f) = A i f := by
  obtain ⟨⟨𝕜₀, a⟩, 𝕜, B, _, b, -, k⟩ := And.intro h.isOper.linear h.basis
  filter_upwards [a, k] with i a ⟨_, e, k⟩ 𝕜' f h
  obtain ⟨c, q⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (k 𝕜' f h)
  obtain ⟨F, l, m⟩ := ((eventually_ge_atTop (𝕜₀ ⊔ 𝕜)).and (eventually_all.2 fun u => Coef.eventually_mem (c u))).exists
  rw [← q, (a F (le_sup_left.trans l)).sum_smul m fun u => (e u).1.mono (le_sup_right.trans l)]; simp only [e]

macro_rules | `(tactic| ordinary) => `(tactic| (with_reducible show IsOper _); first
  | (with_reducible assumption)
  | ordinary_by IsOper.id, IsOper.zero, IsOper.add, IsOper.neg, IsOper.sub, IsOper.sum, IsOper.mul_left, IsOper.mul_right
  | (with_reducible exact IsProjection.isOper (by assumption))
  | (with_reducible exact IsFn.isOper (by assumption)))

end SteinbergRankThree.Lam
