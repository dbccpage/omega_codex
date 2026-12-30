import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Finsupp

variable {σ α : Type} {K : Set (σ → ℚ)} {f g : (σ → ℚ) → ℚ} {a v w z : σ → ℚ}

inductive Conical : ((σ → ℚ) → ℚ) → Prop
  | protected zero : Conical fun _ => 0
  | protected coord (s) : Conical (· s)
  | protected smul (c) {f : _} : Conical f → Conical fun z => c * f z
  | protected add {f g : _} : Conical f → Conical g → Conical fun z => f z + g z
  | protected sup {f g : _} : Conical f → Conical g → Conical fun z => f z ⊔ g z

namespace Conical

protected theorem neg (h : Conical f) : Conical fun z => -f z := by simpa using h.smul (-1)

protected theorem inf (h : Conical f) (k : Conical g) : Conical fun z => f z ⊓ g z := by simpa [max_neg_neg] using (h.neg.sup k.neg).neg

protected theorem sum (S : Finset α) {f : α → (σ → ℚ) → ℚ} (h : ∀ a, Conical (f a)) : Conical fun z => ∑ a ∈ S, f a z := by
  simpa [Finset.sum_fn] using Finset.sum_induction (s := S) f Conical (fun _ _ => .add) .zero fun a _ => h a

end Conical

structure Fan (K : Set (σ → ℚ)) where
  hat : (σ → ℚ) → (σ → ℚ) →₀ ℚ
  conical (a : _) : Conical (hat · a)
  finite : {a | ∃ z, hat z a ≠ 0}.Finite
  mem {z a : _} : hat z a ≠ 0 → a ∈ K ∧ 0 ≤ a
  sum (z : _) : linearCombination ℚ id (hat z) = z
  nonneg {z : _} : 0 ≤ z → ∀ a, 0 ≤ hat z a
  fills {z : _} {c : _ →₀ ℚ} : 0 ≤ z → (∀ a, 0 ≤ c a ∧ (hat z a = 0 → c a = 0)) → hat (linearCombination ℚ id c) = c

namespace Fan

theorem nonempty [Fintype σ] [DecidableEq σ] {N : ℚ} (p : 0 < N) (h : ∀ s, Pi.single s N ∈ K) : Nonempty (Fan K) := by
  let L : (σ → ℚ) →ₗ[ℚ] (σ → ℚ) →₀ ℚ := Fintype.linearCombination ℚ fun s => single (Pi.single s N) N⁻¹
  have e z a : L z a = ∑ s, single (Pi.single s N) N⁻¹ a * z s := by simp [L, Fintype.linearCombination_apply, -smul_single, mul_comm]
  have k {z a} (n : L z a ≠ 0) : ∃ s, Pi.single s N = a := by contrapose! n; simp [e, n]
  refine ⟨L, fun a => ?_, (Set.finite_range _).subset fun _ ⟨_, n⟩ => k n, fun n => ?_, fun z => ?_, fun {z} l a => ?_, fun {z c} _ l => ?_⟩
  · simpa only [e] using Conical.sum _ fun s => .smul _ (.coord s)
  · obtain ⟨s, rfl⟩ := k n; exact ⟨h s, Pi.single_nonneg.2 p.le⟩
  · ext s; simp [L, Fintype.linearCombination_apply, Pi.single_apply, p.ne']
  · exact e z a ▸ Finset.sum_nonneg fun s _ => mul_nonneg (by rw [single_apply]; positivity) (l s)
  · conv_rhs => rw [← c.sum_single]
    rw [linearCombination_apply, map_finsuppSum]
    refine sum_congr fun a m => ?_
    obtain ⟨s, rfl⟩ := k (mt (l a).2 (mem_support_iff.1 m))
    simp [L, p.ne']

variable (T : Fan K)

def Linear (f : (σ → ℚ) → ℚ) : Prop := ∀ z, 0 ≤ z → f z = linearCombination ℚ f (T.hat z)

theorem linear_iff : T.Linear f ↔ ∀ z, 0 ≤ z → f z = ∑ a ∈ (T.hat z).support, T.hat z a * f a := .rfl

theorem linear_coord (s) : T.Linear (· s) := fun z _ => by simpa [linearCombination_apply, Finsupp.sum] using congrFun (T.sum z).symm s

variable {T} in
theorem Linear.add (h : T.Linear f) (k : T.Linear g) : T.Linear fun z => f z + g z := T.linear_iff.2 fun z p => by
  simp [mul_add, Finset.sum_add_distrib, ← T.linear_iff.1 h z p, ← T.linear_iff.1 k z p]

variable {T} in
theorem Linear.mul (h : T.Linear f) (c) : T.Linear fun z => c * f z := T.linear_iff.2 fun z p => by
  simp [mul_left_comm _ c, ← Finset.mul_sum, ← T.linear_iff.1 h z p]

variable {T} in
theorem Linear.mul_le (h : T.Linear f) (l : ∀ a, 0 ≤ a → 0 ≤ f a) (p : 0 ≤ z) (n : T.hat z a ≠ 0) : T.hat z a * f a ≤ f z :=
  T.linear_iff.1 h z p ▸ Finset.single_le_sum (fun a m => mul_nonneg (T.nonneg p a) (l a (T.mem (mem_support_iff.1 m)).2)) (mem_support_iff.2 n)

variable {T} in
theorem Linear.eq_zero (h : T.Linear f) (l : ∀ a, 0 ≤ a → 0 ≤ f a) (p : 0 ≤ z) (n : T.hat z a ≠ 0) (e : f z = 0) : f a = 0 :=
  (nonpos_of_mul_nonpos_right (e ▸ h.mul_le l p n) ((T.nonneg p a).lt_of_ne' n)).antisymm (l a (T.mem n).2)

theorem hat_self (p : 0 ≤ z) (n : T.hat z a ≠ 0) : T.hat a = single a 1 := by
  classical
  simpa using T.fills (c := single a 1) p (by grind)

def crossings (f : (σ → ℚ) → ℚ) : Set ((σ → ℚ) × (σ → ℚ)) := {e | 0 < f e.1 ∧ f e.2 < 0 ∧ ∃ z, 0 ≤ z ∧ T.hat z e.1 ≠ 0 ∧ T.hat z e.2 ≠ 0}

theorem exists_stellar (k : Convex ℚ K) (h : T.Linear f) (x : (v, w) ∈ T.crossings f) :
    ∃ U : Fan K, (∀ g, T.Linear g → U.Linear g) ∧ U.crossings f ⊂ T.crossings f := by
  classical
  have ⟨(fv : 0 < f v), (fw : f w < 0), o, po, (ov : T.hat o v ≠ 0), (ow : T.hat o w ≠ 0)⟩ := x
  obtain ⟨s, t, ps, pt, st, zero⟩ : ∃ s t : ℚ, 0 < s ∧ 0 < t ∧ s + t = 1 ∧ s * f v + t * f w = 0 :=
    (openSegment_symm ℚ (f w) _).subset (Ioo_subset_openSegment ⟨fw, fv⟩)
  have vw : v ≠ w := by grind
  obtain ⟨n, en⟩ : ∃ n, s • v + t • w = n := ⟨_, rfl⟩
  have mn : n ∈ K ∧ 0 ≤ n := en ▸ k.inter (convex_Ici 0) (T.mem ov) (T.mem ow) ps.le pt.le st
  have hn : T.hat n = single v s + single w t := by simpa [en] using T.fills (c := single v s + single w t) po (by simp only [Finsupp.add_apply]; grind)
  have new {z} (p : 0 ≤ z) : T.hat z n = 0 := by
    by_contra c
    have e := (T.hat_self p c).symm.trans hn
    have a := congr($e v); have b := congr($e w); rw [Finsupp.add_apply] at a b; grind
  have nv : n ≠ v := fun e => ov (e ▸ new po)
  have nw : n ≠ w := fun e => ow (e ▸ new po)
  obtain ⟨e, ee⟩ : ∃ e, e = single n 1 - T.hat n := ⟨_, rfl⟩
  have ea a : a = n ∧ e a = 1 ∨ a = v ∧ e a = -s ∨ a = w ∧ e a = -t ∨ a ≠ n ∧ a ≠ v ∧ a ≠ w ∧ e a = 0 := by rw [ee, hn, Finsupp.sub_apply, Finsupp.add_apply]; clear * - vw nv nw; grind
  have ⟨e₁, e₂, e₃⟩ : e n = 1 ∧ e v = -s ∧ e w = -t := by simp [ee, hn, vw, vw.symm, nv, nw, nv.symm, nw.symm]
  have e₀ : linearCombination ℚ id e = 0 := by simp [ee, T.sum]
  obtain ⟨m, em⟩ : ∃ m : _ → ℚ, ∀ z, m z = (s⁻¹ * T.hat z v) ⊓ (t⁻¹ * T.hat z w) := ⟨_, fun _ => rfl⟩
  have spec z r : m z = r ↔ r * s ≤ T.hat z v ∧ r * t ≤ T.hat z w ∧ (T.hat z v = r * s ∨ T.hat z w = r * t) := by
    rw [em, mul_comm r, mul_comm r, ← le_inv_mul_iff₀ ps, ← le_inv_mul_iff₀ pt, ← inv_mul_eq_iff_eq_mul₀ ps.ne', ← inv_mul_eq_iff_eq_mul₀ pt.ne']
    generalize s⁻¹ * _ = a; generalize t⁻¹ * _ = b; clear * -; grind
  have old {z} (p : 0 ≤ z) a : 0 ≤ T.hat z a + m z * e a ∧ (a ≠ n → T.hat z a = 0 → m z * e a = 0) := by
    have ⟨_, _, _⟩ := (spec z _).1 rfl
    have l : 0 ≤ m z := by have := T.nonneg p v; have := T.nonneg p w; rw [em]; positivity
    have := mul_nonneg l ps.le; have := mul_nonneg l pt.le; have := T.nonneg p a
    obtain ⟨rfl, q⟩ | ⟨rfl, q⟩ | ⟨rfl, q⟩ | ⟨-, -, -, q⟩ := ea a <;> rw [q] <;> exact ⟨by linarith, fun _ _ => by first | contradiction | linarith⟩
  have sub {z a} (c : (T.hat z + m z • e) a ≠ 0) : a = n ∨ ∃ z, T.hat z a ≠ 0 := by contrapose! c; simp [ee, c]
  refine ⟨⟨fun z => T.hat z + m z • e, fun a => ?_, (T.finite.insert n).subset fun _ ⟨_, c⟩ => sub c, fun c => (sub c).elim (· ▸ mn) fun ⟨_, c⟩ => T.mem c,
    by simp [T.sum, e₀], fun p a => (old p a).1, fun {z c} p l => ?_⟩, fun g h z p => by simp [ee, ← h z p, ← h n mn.2], ?_, fun c => ?_⟩
  · simpa [em, mul_comm (e a)] using (T.conical a).add ((((T.conical v).smul s⁻¹).inf ((T.conical w).smul t⁻¹)).smul (e a))
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at l
    have ln := l n; have lv := l v; have lw := l w
    rw [new p, e₁] at ln; rw [e₂] at lv; rw [e₃] at lw
    have q : T.hat (linearCombination ℚ id c) = c - c n • e := by
      refine .trans (by simp [e₀]) (T.fills p fun a => ?_)
      have a₁ := mul_nonneg ln.1 ps.le; have a₂ := mul_nonneg ln.1 pt.le; have a₃ := l a; have a₄ := (old p a).2; have a₅ := ea a
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      clear * - a₁ a₂ a₃ a₄ a₅ ln nv nw ps pt
      obtain ⟨_, q⟩ | ⟨_, q⟩ | ⟨_, q⟩ | ⟨_, _, _, q⟩ := a₅ <;> simp only [q, mul_eq_zero] at a₄ <;> simp only [q, mul_neg] at a₃ ⊢ <;> grind
    rw [(spec _ (c n)).2, q, sub_add_cancel]
    have := ((spec z _).1 rfl).2.2
    simp only [q, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, e₂, e₃]
    clear * - this lv lw; grind
  · have : f n = 0 := by simp [h n mn.2, hn, zero]
    refine fun _ ⟨a, b, z, p, c, d⟩ => ⟨a, b, z, p, fun q => c ?_, fun q => d ?_⟩
    · simp [q, (old p _).2 (ne_of_apply_ne f (this ▸ a.ne')) q]
    · simp [q, (old p _).2 (ne_of_apply_ne f (this ▸ b.ne)) q]
  · obtain ⟨-, -, z, -, a, b⟩ := c x
    exact ((spec z _).1 rfl).2.2.elim (fun q => a (by simp [q, e₂])) fun q => b (by simp [q, e₃])

theorem exists_posPart (k : Convex ℚ K) (h : T.Linear f) : ∃ U : Fan K, (∀ g, T.Linear g → U.Linear g) ∧ U.Linear fun z => f z ⊔ 0 := by
  obtain ⟨U, l, m⟩ := (measure fun U : Fan K => (U.crossings f).ncard).wf.has_min {U | ∀ g, T.Linear g → U.Linear g} ⟨T, fun _ => id⟩
  have c v w (x : (v, w) ∈ U.crossings f) : False :=
    let ⟨V, a, b⟩ := U.exists_stellar k (l f h) x
    m V (fun g h => a g (l g h)) (Set.ncard_lt_ncard b ((U.finite.prod U.finite).subset fun _ ⟨_, _, z, _, a, b⟩ => ⟨⟨z, a⟩, z, b⟩))
  refine ⟨U, l, U.linear_iff.2 fun z p => ?_⟩
  rw [U.linear_iff.1 (l f h) z p]
  by_cases! q : ∀ a ∈ (U.hat z).support, 0 ≤ f a
  · rw [max_eq_left (Finset.sum_nonneg fun a m => mul_nonneg (U.nonneg p a) (q a m))]
    exact Finset.sum_congr rfl fun a m => by rw [max_eq_left (q a m)]
  obtain ⟨w, n, q⟩ := q
  have q a (m : a ∈ (U.hat z).support) : f a ≤ 0 := not_lt.1 fun r => c a w ⟨r, q, z, p, mem_support_iff.1 m, mem_support_iff.1 n⟩
  rw [max_eq_right (Finset.sum_nonpos fun a m => mul_nonpos_of_nonneg_of_nonpos (U.nonneg p a) (q a m)), Finset.sum_eq_zero fun a m => by simp [q a m]]

theorem exists_linear (k : Convex ℚ K) (h : Conical f) : ∃ U : Fan K, (∀ g, T.Linear g → U.Linear g) ∧ U.Linear f := by
  induction h generalizing T with
  | zero => exact ⟨T, fun _ => id, by simp [linear_iff]⟩
  | coord s => exact ⟨T, fun _ => id, T.linear_coord s⟩
  | smul c _ h => exact (h T).imp fun _ => .imp_right (·.mul c)
  | add _ _ h h' =>
    obtain ⟨U, a, b⟩ := h T
    obtain ⟨V, c, d⟩ := h' U
    exact ⟨V, fun g h => c g (a g h), (c _ b).add d⟩
  | sup _ _ h h' =>
    obtain ⟨U, a, b⟩ := h T
    obtain ⟨V, c, d⟩ := h' U
    obtain ⟨W, l, m⟩ := V.exists_posPart k ((c _ b).add (d.mul (-1)))
    exact ⟨W, fun g h => l g (c g (a g h)), by simpa [max_add] using m.add (l _ d)⟩

include T in
theorem exists_forall_linear (k : Convex ℚ K) {F : Set ((σ → ℚ) → ℚ)} (n : F.Finite) (h : ∀ f ∈ F, Conical f) : ∃ U : Fan K, ∀ f ∈ F, U.Linear f := by
  induction F, n using Set.Finite.induction_on with
  | empty => exact ⟨T, nofun⟩
  | insert _ _ i =>
    simp only [Set.forall_mem_insert] at h ⊢
    obtain ⟨U, l⟩ := i h.2
    exact (U.exists_linear k h.1).imp fun V h => ⟨h.2, fun f m => h.1 f (l f m)⟩

end Fan

end SteinbergRankThree.Picard.Minors
