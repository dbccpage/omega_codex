import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Exponent
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Rees

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Topology Set Function
open scoped NNReal

variable [Datum] {σ : Scale} {P Q : Type} [Leaf P] [Leaf Q] {f f' : σ → P → Cl} {𝕜 : Coef} {n : σ → ℕ} {α : Type*}

namespace IsMult

protected theorem eventually (h : IsMult f) :
    ∀ᶠ 𝕜 : Coef in atTop, ∀ R, ∀ᶠ t in atTop, ∀ᶠ i in σ.𝒰, f i ∈ Sec 𝕜 (region P R) fun _ => size t i := by
  obtain ⟨𝕜, a⟩ := h.isFn
  filter_upwards [eventually_ge_atTop 𝕜] with 𝕜' l R
  obtain ⟨t, b⟩ := h.le R
  filter_upwards [eventually_ge_atTop t] with s p
  filter_upwards [a, b] with i a b using ⟨a.mono l, fun z m => (b z m).trans (size_mono p)⟩

theorem eventually_isFn (h : IsMult f) : ∀ᶠ 𝕜 : Coef in atTop, ∀ᶠ i in σ.𝒰, IsFn 𝕜 (f i) :=
  let ⟨𝕜, a⟩ := h.isFn; (eventually_ge_atTop 𝕜).mono fun _ l => a.mono fun _ a => a.mono l

protected theorem congr (h : IsMult f) (e : ∀ᶠ i in σ.𝒰, f i = f' i) : IsMult f' :=
  ⟨h.isFn.imp fun _ h => (e.and h).mono fun _ h => h.1 ▸ h.2, fun R => (h.le R).imp fun _ h => (e.and h).mono fun _ h => h.1 ▸ h.2⟩

theorem _root_.SteinbergRankThree.Half.IsFn.isMult_pow {f : P → Cl} (h : IsFn 𝕜 f) (c : IsCount n) : IsMult fun i z => f z ^ n i :=
  let ⟨k, b⟩ := h.exists_bound
  ⟨⟨𝕜, .of_forall fun _ => h.pow _⟩, fun R => (c.pow_le_size (ℓ ^ (k * (R + 1)))).imp fun _ h => h.mono fun i h z m => by grw [nnnorm_pow, b R z m, h]⟩

theorem _root_.SteinbergRankThree.Half.IsFn.isMult {f : P → Cl} (h : IsFn 𝕜 f) : IsMult fun _ : σ => f := by simpa using h.isMult_pow (σ := σ) (.const 1)

protected theorem const (c : Cl) : IsMult fun (_ : σ) (_ : P) => c := (Coef.eventually_mem c).exists.elim fun _ h => (isFn_const h).isMult

theorem power {f : P → Cl} (h : IsMult fun _ : σ => f) (c : IsCount n) : IsMult fun i z => f z ^ n i := h.isFn.elim fun _ h => (eventually_const.1 h).isMult_pow c

protected theorem add (a : IsMult f) (b : IsMult f') : IsMult fun i z => f i z + f' i z := by
  obtain ⟨𝕜, a, b⟩ := (a.eventually.and b.eventually).exists
  have h (R) := ((a R).and (b R)).exists.imp fun _ h => (h.1.and h.2).mono fun _ h => add_mem h.1 h.2
  exact ⟨⟨𝕜, (h 0).elim fun _ h => h.mono fun _ h => h.1⟩, fun R => (h R).imp fun _ h => h.mono fun _ h => h.2⟩

protected theorem mul (a : IsMult f) (b : IsMult f') : IsMult fun i z => f i z * f' i z := by
  refine ⟨(a.eventually_isFn.and b.eventually_isFn).exists.imp fun _ h => (h.1.and h.2).mono fun _ h => h.1.mul h.2, fun R => ?_⟩
  obtain ⟨⟨s, a⟩, t, b⟩ := And.intro (a.le R) (b.le R)
  exact ⟨s + t, by filter_upwards [a, b] with i a b z m; grw [nnnorm_mul, size_add, a z m, b z m]⟩

protected theorem neg (a : IsMult f) : IsMult fun i z => -f i z := by simpa using a.mul (.const (-1))

protected theorem sub (a : IsMult f) (b : IsMult f') : IsMult fun i z => f i z - f' i z := by simpa only [sub_eq_add_neg] using a.add b.neg

protected theorem pow (a : IsMult f) (n : ℕ) : IsMult fun i z => f i z ^ n := by
  induction n with
  | zero => simpa using .const 1
  | succ n h => simpa only [pow_succ] using h.mul a

protected theorem sum {s : Finset α} {f : α → σ → P → Cl} (h : ∀ a ∈ s, IsMult (f a)) : IsMult fun i z => ∑ a ∈ s, f a i z := by
  simpa only [Finset.sum_fn] using s.sum_induction f IsMult (fun _ _ => .add) (.const 0) h

protected theorem prod {s : Finset α} {f : α → σ → P → Cl} (h : ∀ a ∈ s, IsMult (f a)) : IsMult fun i z => ∏ a ∈ s, f a i z := by
  simpa only [Finset.prod_fn] using s.prod_induction f IsMult (fun _ _ => .mul) (.const 1) h

protected theorem comp (h : IsMult f) {φ : Q → P} (k : IsFn 𝕜 φ) : IsMult fun i z => f i (φ z) :=
  ⟨(h.eventually_isFn.and (eventually_ge_atTop 𝕜)).exists.imp fun _ h => h.1.mono fun _ a => a.comp (k.mono h.2), fun R =>
    let ⟨R', l⟩ := k.exists_mapsTo R; (h.le R').imp fun _ h => h.mono fun _ h _ m => h _ (l m)⟩

end IsMult

namespace IsNull

protected theorem zero : IsNull fun (_ : σ) (_ : P) => 0 := by simp [IsNull]

protected theorem congr (h : IsNull f) (e : ∀ᶠ i in σ.𝒰, f i = f' i) : IsNull f' := fun R t => (e.and (h R t)).mono fun _ h => h.1 ▸ h.2

protected theorem add (a : IsNull f) (b : IsNull f') : IsNull fun i z => f i z + f' i z := fun R t => by
  filter_upwards [a R t, b R t] with i a b z m using (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (a z m) (b z m))

protected theorem neg (a : IsNull f) : IsNull fun i z => -f i z := by simpa [IsNull] using a

protected theorem sub (a : IsNull f) (b : IsNull f') : IsNull fun i z => f i z - f' i z := by simpa only [sub_eq_add_neg] using a.add b.neg

theorem mul_right (a : IsNull f) (b : IsMult f') : IsNull fun i z => f i z * f' i z := fun R t => by
  obtain ⟨s, b⟩ := b.le R
  filter_upwards [a R (t - s), b] with i a b z m; grw [nnnorm_mul, a z m, b z m, ← size_add, sub_add_cancel]

theorem mul_left (a : IsNull f) (b : IsMult f') : IsNull fun i z => f' i z * f i z := by simpa only [mul_comm] using a.mul_right b

protected theorem sum {s : Finset α} {f : α → σ → P → Cl} (h : ∀ a ∈ s, IsNull (f a)) : IsNull fun i z => ∑ a ∈ s, f a i z := by
  simpa only [Finset.sum_fn] using s.sum_induction f IsNull (fun _ _ => .add) .zero h

protected theorem comp (h : IsNull f) {φ : Q → P} (k : IsFn 𝕜 φ) : IsNull fun i z => f i (φ z) := fun R t =>
  let ⟨R', l⟩ := k.exists_mapsTo R; (h R' t).mono fun _ h _ m => h _ (l m)

end IsNull

macro_rules | `(tactic| ordinary) => `(tactic| (with_reducible show IsMult _); first
  | ordinary_by IsMult.const, IsMult.add, IsMult.mul, IsMult.neg, IsMult.sub, IsMult.pow, IsMult.power, IsMult.sum, IsMult.prod
  | (with_reducible exact IsFn.isMult (by assumption))
  | (with_reducible apply IsFn.isMult (𝕜 := ⊥)); is_fn)

macro_rules | `(tactic| ordinary) => `(tactic| (with_reducible show IsNull _); ordinary_by IsNull.zero, IsNull.add, IsNull.neg, IsNull.sub,
  IsNull.mul_left, IsNull.mul_right, IsNull.sum)

end SteinbergRankThree.Lam
