import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecificLimits.Basic

namespace FormsAsCovers.Summit.Robustness.Unique
open Filter

structure Setting (𝔐 : Type*) [AddCommMonoid 𝔐] where
  Ext : 𝔐 → 𝔐 → 𝔐 → Prop
  add {a b c a' b' c'} : Ext a b c → Ext a' b' c' → Ext (a + a') (b + b') (c + c')
  refl (a) : Ext 0 a a
  (size flaw : 𝔐 →+ ℝ)
  bed : 𝔐

namespace Setting
variable {𝔐 𝔑 : Type*} [AddCommMonoid 𝔐] [AddCommMonoid 𝔑] (S : Setting 𝔐) {x y δ η : ℝ} {a b α β α' β' : 𝔐}

def Fit (η x : ℝ) (a : 𝔐) : Prop := (∃ k : ℕ, k ≤ x ∧ ∃ q, S.Ext a (k • S.bed) q) ∧ S.flaw a ≤ x * η

def Near (δ : ℝ) (a b : 𝔐) : Prop := ∃ k i c, S.Ext k a i ∧ S.Ext i b c ∧ S.size k + S.size c ≤ δ

def Pair (δ η x : ℝ) (α β : 𝔐) : Prop := ∃ a z q a' z' q' s t, (S.Ext a z q ∧ S.Ext a' z' q' ∧ S.Near (x * δ) q q') ∧
  (S.Fit δ x a ∧ S.Fit δ x z ∧ S.Fit δ x a' ∧ S.Fit δ x z') ∧ S.size s ≤ x * δ ∧ S.Fit η x t ∧ α = z + a' + s + t ∧ β = a + z'

open Classical in
def Good (δ η x : ℝ) (u : 𝔐 → ℤ) : Prop := ∃ (P Q : Multiset 𝔐) (α β α' β' : 𝔐), (∀ c, u c = P.count c - Q.count c) ∧
  S.Pair δ η x α β ∧ S.Pair δ η x α' β' ∧ P.sum = α + β' ∧ Q.sum = β + α'

def Has (δ η x : ℝ) (p : 𝔐 → ℝ) : Prop := ∃ (b : 𝔐 →₀ ℤ) (y : ℝ), ∀ t : ℝ, ∃ u, S.Good δ η (|t| * x + y) u ∧ ∀ c, |t * p c - u c| ≤ b c

variable {S}

theorem Fit.zero (p : 0 ≤ x) (q : 0 ≤ η) : S.Fit η x 0 := ⟨⟨0, by simpa, 0, by simpa using S.refl 0⟩, by rw [map_zero]; positivity⟩

theorem Fit.nonneg : S.Fit η x a → 0 ≤ x | ⟨⟨k, l, _⟩, _⟩ => k.cast_nonneg.trans l

theorem Fit.add : S.Fit η x a → S.Fit η y b → S.Fit η (x + y) (a + b)
  | ⟨⟨k, l, _, e⟩, f⟩, ⟨⟨k', l', _, e'⟩, f'⟩ => ⟨⟨k + k', by push_cast; linarith, _, add_nsmul S.bed k k' ▸ S.add e e'⟩, by rw [map_add]; linarith⟩

theorem Near.add : S.Near x a b → S.Near y α β → S.Near (x + y) (a + α) (b + β)
  | ⟨_, _, _, e, f, l⟩, ⟨_, _, _, e', f', l'⟩ => ⟨_, _, _, S.add e e', S.add f f', by simp only [map_add]; linarith⟩

theorem Pair.add : S.Pair δ η x α β → S.Pair δ η y α' β' → S.Pair δ η (x + y) (α + α') (β + β') := by
  rintro ⟨_, _, _, _, _, _, s, _, e, f, l, t, rfl, rfl⟩ ⟨_, _, _, _, _, _, s', _, e', f', l', t', rfl, rfl⟩
  exact ⟨_, _, _, _, _, _, s + s', _, ⟨S.add e.1 e'.1, S.add e.2.1 e'.2.1, add_mul x y δ ▸ e.2.2.add e'.2.2⟩,
    ⟨f.1.add f'.1, f.2.1.add f'.2.1, f.2.2.1.add f'.2.2.1, f.2.2.2.add f'.2.2.2⟩, by rw [map_add]; linarith, t.add t', by abel, by abel⟩

theorem Good.add {u v} : S.Good δ η x u → S.Good δ η y v → S.Good δ η (x + y) (u + v)
  | ⟨P, Q, _, _, _, _, e, a, b, p, q⟩, ⟨P', Q', _, _, _, _, e', a', b', p', q'⟩ => ⟨P + P', Q + Q', _, _, _, _, fun c => by simp [e, e']; ring, a.add a', b.add b',
    by rw [Multiset.sum_add, p, p']; abel, by rw [Multiset.sum_add, q, q']; abel⟩

theorem Good.neg {u} : S.Good δ η x u → S.Good δ η x (-u)
  | ⟨P, Q, _, _, _, _, e, a, b, p, q⟩ => ⟨Q, P, _, _, _, _, by simp [e], b, a, q.trans (add_comm ..), p.trans (add_comm ..)⟩

theorem Has.add {p q} : S.Has δ η x p → S.Has δ η y q → S.Has δ η (x + y) (p + q)
  | ⟨b, z, h⟩, ⟨b', z', k⟩ => ⟨b + b', z + z', fun t => let ⟨_, u, l⟩ := h t; let ⟨_, v, m⟩ := k t
    ⟨_, (show |t| * x + z + (|t| * y + z') = |t| * (x + y) + (z + z') by ring) ▸ u.add v, fun c => by have := l c; have := m c; simp; grind⟩⟩

theorem Has.smul {p} (t : ℝ) : S.Has δ η x p → S.Has δ η (|t| * x) (t • p) | ⟨b, z, h⟩ => ⟨b, z, fun s => by simpa [mul_assoc] using h (s * t)⟩

section
variable (δ0 : 0 < δ) (η0 : 0 ≤ η)
include δ0 η0

theorem pair_of (l : S.size a ≤ x * δ) (t : S.Fit η x b) : S.Pair δ η x (a + b) 0 :=
  have z := Fit.zero (S := S) t.nonneg δ0.le
  ⟨0, 0, 0, 0, 0, 0, a, b, ⟨S.refl 0, S.refl 0, 0, 0, 0, S.refl 0, S.refl 0, by simpa using z.2⟩, ⟨z, z, z, z⟩, l, t, by simp⟩

theorem pair_zero (p : 0 ≤ x) : S.Pair δ η x 0 0 := by simpa using pair_of (S := S) (a := 0) δ0 η0 (by rw [map_zero]; positivity) (.zero p η0)

open Classical in
theorem Pair.good {P Q : Multiset 𝔐} (h : S.Pair δ η x P.sum Q.sum) : S.Good δ η x fun c => P.count c - Q.count c :=
  let ⟨_, _, _, _, _, _, _, _, _, f, _⟩ := h; ⟨P, Q, _, _, _, _, fun _ => rfl, h, pair_zero δ0 η0 f.1.nonneg, by simp⟩

theorem good_zero (p : 0 ≤ x) : S.Good δ η x 0 := Pair.good (P := 0) (Q := 0) δ0 η0 (pair_zero δ0 η0 p)

theorem Good.mono {u} (h : S.Good δ η x u) (l : x ≤ y) : S.Good δ η y u := by simpa using h.add (good_zero δ0 η0 (sub_nonneg.2 l))

theorem Good.zsmul {u} (h : S.Good δ η x u) (n : ℤ) : S.Good δ η (|(n : ℝ)| * x) (n • u) := by
  have k (n : ℕ) : S.Good δ η (n * x) (n • u) := by
    induction n with
    | zero => simpa using good_zero δ0 η0 le_rfl
    | succ n ih => simpa [add_mul] using ih.add h
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  exacts [by simpa using k n, by simpa using (k n).neg]

theorem has_zero : S.Has δ η 0 0 := ⟨0, 0, fun _ => ⟨0, good_zero δ0 η0 (by simp), by simp⟩⟩

theorem Has.mono {p} (h : S.Has δ η x p) (l : x ≤ y) : S.Has δ η y p := h.imp fun _ => .imp fun _ k t => (k t).imp fun _ => .imp_left (·.mono δ0 η0 (by gcongr))

open Classical in
theorem Pair.has {P Q : Multiset 𝔐} (h : S.Pair δ η x P.sum Q.sum) : S.Has δ η x fun c => P.count c - Q.count c := by
  have x0 : 0 ≤ x := let ⟨_, _, _, _, _, _, _, _, _, f, _⟩ := h; f.1.nonneg
  refine ⟨(P + Q).toFinsupp.mapRange (↑) Nat.cast_zero, x, fun t => ⟨_, ((h.good δ0 η0).zsmul δ0 η0 ⌊t⌋).mono δ0 η0 ?_, fun c => ?_⟩⟩
  · rw [← add_one_mul]; gcongr; have := Int.floor_le t; have := Int.lt_floor_add_one t; grind
  have p := (P.count c).cast_nonneg (α := ℝ); have q := (Q.count c).cast_nonneg (α := ℝ)
  simp only [Pi.smul_apply, smul_eq_mul, Finsupp.mapRange_apply, Multiset.toFinsupp_apply, Multiset.count_add, abs_le]; push_cast
  constructor <;> nlinarith [Int.floor_le t, Int.lt_floor_add_one t]

theorem eventually_good (u : 𝔐 →₀ ℤ) : ∀ᶠ x in atTop, S.Good δ η x u := by
  classical
  suffices ∃ x, S.Good δ η x u from this.elim fun x h => (eventually_ge_atTop x).mono fun _ => h.mono δ0 η0
  induction u using Finsupp.induction_linear with
  | zero => exact ⟨_, good_zero δ0 η0 le_rfl⟩
  | add u v a b => exact ⟨_, a.choose_spec.add b.choose_spec⟩
  | single a n =>
    have := (Pair.good (P := {a}) (Q := 0) δ0 η0 (by
      simpa using pair_of (S := S) (a := a) (x := |S.size a| / δ) δ0 η0 (by simp [δ0.ne', le_abs_self]) (.zero (by positivity) η0)) : S.Good δ η (|S.size a| / δ) _).zsmul δ0 η0 n
    exact ⟨_, (congrArg _ (funext fun c => by simp [Multiset.count_singleton, Finsupp.single_apply, eq_comm])).mp this⟩

open Classical in
theorem Has.exists_pairs (h : S.Has δ η x (Pi.single a 1)) :
    ∃ n > (0 : ℕ), ∃ α β α' β', S.Pair δ η (n * (x + 1)) α β ∧ S.Pair δ η (n * (x + 1)) α' β' ∧ n • a + (β + α') = α + β' := by
  obtain ⟨b, y, h⟩ := h
  obtain ⟨z, rest⟩ := ((Finset.Icc (-b) b).eventually_all.2 fun u _ => eventually_good (S := S) δ0 η0 u).exists
  obtain ⟨n, pos, big⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (y + z))).exists
  obtain ⟨u, good, near⟩ := h n
  replace near (c) : |(Multiset.replicate n a).count c - u c| ≤ b c := by
    have := near c; by_cases e : a = c <;> simp [e, Multiset.count_replicate, Pi.single_apply, eq_comm (a := c)] at this ⊢ <;> exact_mod_cast this
  obtain ⟨P, Q, _, _, _, _, e, p, q, s, t⟩ := (good.add (rest (.onFinset b.support (fun c => (Multiset.replicate n a).count c - u c) fun c ne =>
    Finsupp.mem_support_iff.2 ((abs_pos.2 ne).trans_le (near c)).ne') (Finset.mem_Icc.2 ⟨(neg_le_of_abs_le <| near ·), (le_of_abs_le <| near ·)⟩))).mono δ0 η0
      (y := n * (x + 1)) (by rw [Nat.abs_cast]; linarith)
  refine ⟨n, pos, _, _, _, _, p, q, ?_⟩
  rw [← s, ← t, show P = .replicate n a + Q from Multiset.ext.2 fun c => by have := e c; dsimp at this; rw [Multiset.count_add]; omega]; simp

end

structure Divides (S : Setting 𝔐) (S' : Setting 𝔑) (R : 𝔐 → 𝔑) : Prop where
  bed : R S.bed = S'.bed
  le (a : 𝔐) : S'.size (R a) ≤ S.size a ∧ S'.flaw (R a) ≤ S.flaw a
  part : ∀ n > 0, ∃ T : 𝔐 →+ 𝔑, (∀ a, n • T a = R a) ∧ ∀ {a b c}, S.Ext a b c → S'.Ext (T a) (T b) (T c)

open Classical in
theorem Divides.exists_pairs {S' : Setting 𝔑} {R} {k : ℕ} (d : S.Divides S' R) (δ0 : 0 < δ) (η0 : 0 ≤ η) (h : S.Has δ η (k - 1) (Pi.single a 1)) :
    ∃ α β α' β', S'.Pair δ η k α β ∧ S'.Pair δ η k α' β' ∧ R a + (β + α') = α + β' := by
  obtain ⟨n, pos, α, β, α', β', p, q, eq⟩ := h.exists_pairs δ0 η0
  obtain ⟨T, e, ext⟩ := d.part n pos
  rw [sub_add_cancel] at p q
  have n0 : (0 : ℝ) < n := by positivity
  have le (a) := d.le a
  simp only [← e, map_nsmul, nsmul_eq_mul] at le
  have fit {η a} : S.Fit η (n * k) a → S'.Fit η k (T a) := by
    rintro ⟨⟨j, l, q, s⟩, f⟩
    obtain ⟨m, i⟩ := exists_add_of_le (show j ≤ n * k from mod_cast l)
    have := S'.add (ext s) (S'.refl (m • T S.bed))
    rw [add_zero, map_nsmul, ← add_nsmul, ← i, mul_nsmul, e, d.bed] at this
    exact ⟨⟨k, le_rfl, _, this⟩, le_of_mul_le_mul_left (by linarith [le a]) n0⟩
  have pair {α β} : S.Pair δ η (n * k) α β → S'.Pair δ η k (T α) (T β) := by
    rintro ⟨_, _, _, _, _, _, s, _, ⟨x, y, i, _, c, u, v, m⟩, f, l, t, rfl, rfl⟩
    exact ⟨_, _, _, _, _, _, T s, _, ⟨ext x, ext y, _, _, _, ext u, ext v, le_of_mul_le_mul_left (by linarith [le i, le c]) n0⟩, ⟨fit f.1, fit f.2.1, fit f.2.2.1, fit f.2.2.2⟩,
      le_of_mul_le_mul_left (by linarith [le s]) n0, fit t, by simp⟩
  exact ⟨_, _, _, _, pair p, pair q, by simpa [e] using congrArg T eq⟩

end FormsAsCovers.Summit.Robustness.Unique.Setting
