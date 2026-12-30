import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.AlgebraicLevels

noncomputable section

namespace SteinbergForms.Leaf

open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open Filter
open scoped NNReal Topology
open Rigid

attribute [local irreducible] spectralNorm

variable [SteinbergRankThree.Datum] {n : ℕ} {s : Stage} {Y : Set (Pt n)} {ι : Type} [Finite ι] {u : Pt n → Cl}

theorem Rigid.laurent {S : Type} {𝕜 : Coef} {A : Subalgebra 𝕜.int (S → Cl)} {f u} (h : f ∈ join A {u, u⁻¹}) :
    ∃ a ∈ join A {u}, ∃ b ∈ join A {u⁻¹}, ∀ z, u z ≠ 0 → f z = a z + b z := by
  have h : f ∈ Submodule.span 𝕜.int (Submonoid.closure (A ∪ {u, u⁻¹}) : Set (S → Cl)) := by
    rwa [← Algebra.adjoin_eq_span, Algebra.adjoin_union, Algebra.adjoin_eq]
  clear * - h
  induction h using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, 0, by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨⟨_, a, _, b, h⟩, _, c, _, d, k⟩ := And.intro h k
    exact ⟨_, add_mem a c, _, add_mem b d, fun z p => by simp [h z p, k z p, add_add_add_comm]⟩
  | smul c _ _ h => obtain ⟨_, a, _, b, h⟩ := h; exact ⟨_, Subalgebra.smul_mem _ a c, _, Subalgebra.smul_mem _ b c, fun z p => by simp [h z p]⟩
  | mem f h =>
  obtain ⟨a, m, k, e⟩ : ∃ a ∈ A, ∃ k : ℤ, ∀ z, u z ≠ 0 → f z = a z * u z ^ k := by
    induction h using Submonoid.closure_induction with
    | mem f h => obtain h | rfl | rfl := h; exacts [⟨f, h, 0, by simp⟩, ⟨1, one_mem _, 1, by simp⟩, ⟨1, one_mem _, -1, by simp⟩]
    | one => exact ⟨1, one_mem _, 0, by simp⟩
    | mul _ _ _ _ h k =>
      obtain ⟨⟨_, a, i, h⟩, _, b, j, k⟩ := And.intro h k
      exact ⟨_, mul_mem a b, i + j, fun z p => by simp [h z p, k z p, zpow_add₀ p, mul_mul_mul_comm]⟩
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  exacts [⟨_, Subalgebra.mul_mem _ (le_join m) (Subalgebra.pow_mem _ (mem_join (Set.mem_singleton u)) k), 0, by simpa using e⟩, ⟨0, zero_mem _, _, Subalgebra.mul_mem _ (le_join m) (Subalgebra.pow_mem _ (mem_join (Set.mem_singleton u⁻¹)) k), by simpa using e⟩]

variable (s Y) in
def Stage.Within (f : Pt n → Cl) (ε : ℝ≥0) : Prop := ∃ g, s.Analytic Y g ∧ ∀ z ∈ Y, ‖f z - g z‖₊ ≤ ε

theorem Stage.Within.mono {f ε δ V} (h : s.Within Y f ε) (l : V ⊆ Y) (k : ε ≤ δ) : s.Within V f δ := h.imp fun _ h => ⟨h.1.subset l, fun z m => (h.2 z (l m)).trans k⟩

variable [NeZero n]

namespace Stage.Affinoid

variable (h : s.Affinoid Y)
include h

theorem glue_two (a : s.Analytic Y u) : ∃ C, ∀ f, ∀ ε > 0, s.Within {z ∈ Y | ‖u z‖₊ ≤ 1} f ε → s.Within {z ∈ Y | 1 ≤ ‖u z‖₊} f ε → s.Within Y f (C * ε) := by
  obtain ⟨A, M⟩ := h.exists_model
  obtain ⟨v, i, l⟩ := (M.mem.2 a).2 _ inv_ell_pos
  have l (z m) := (l z m).trans_lt inv_ell_lt
  rw [Set.sep_ext_iff.2 fun z m => le_iff (l z m).le, Set.sep_ext_iff.2 fun z m => le_iff_le_iff_lt_iff_lt.2 (lt_iff (l z m))]
  have a := M.mem.1 (M.frac_le i)
  have I : ∃ g ∈ frac A, ∀ z, v z ≠ 0 → v⁻¹ z * v z = g z := ⟨1, one_mem _, fun _ => inv_mul_cancel₀⟩
  have P : s.Model {z ∈ Y | ‖v z‖₊ ≤ 1} (join A {v}) := M.of_le (by simpa using M.subset (M.toFull.adjoin (Set.finite_singleton v) (by simpa)) le_rfl)
    (Set.sep_subset ..) le_join (join_le (M.le_subset (Set.sep_subset ..)) (forall_eq.2 (a.subset (Set.sep_subset ..)).mem))
  have Q := M.one_le i
  obtain ⟨c, p, U⟩ := (M.extend (T := {v, v⁻¹}) (Set.toFinite _) i (le_frac (mem_join (.inr rfl)))
    (Set.forall_mem_insert.2 ⟨⟨_, mul_mem i i, fun _ _ => rfl⟩, forall_eq.2 I⟩)).uniform
  refine ⟨max 1 (ℓ / c), fun f ε o ⟨f₁, a₁, l₁⟩ ⟨f₂, a₂, l₂⟩ => ?_⟩
  obtain ⟨⟨g₁, m₁, k₁⟩, g₂, m₂, k₂⟩ := And.intro ((P.mem.2 a₁).2 ε o) ((Q.mem.2 a₂).2 ε o)
  replace l₁ (z m) := tri (l₁ z m) (k₁ z m)
  replace l₂ (z m) := tri (l₂ z m) (k₂ z m)
  replace m₁ := frac_le_frac (join_le le_frac (forall_eq.2 i)) m₁
  obtain ⟨w, k, x, y⟩ : ∃ w ∈ s.1, ε / c < ‖w‖₊ ∧ ‖w‖₊ ≤ ℓ / c * ε := by
    obtain ⟨k, x, y⟩ := NNReal.exists_mem_Ico_zpow (div_pos o p).ne' one_lt_ell
    exact ⟨(ℓ : Cl)⁻¹ ^ (k + 1), zpow_mem (by simp) _, by simpa using y, by grw [div_mul_comm, ← x]; simp [zpow_add_one₀]⟩
  have q := x.pos
  obtain ⟨b, m, e⟩ := U _ (mul_mem (const_frac (inv_mem k)) (sub_mem (frac_mono le_join m₁) (frac_mono (join_le le_join fun _ m => mem_join (.inr m)) m₂))) fun z m B => by
    have := tri (flip_le (l₁ z ⟨m.1, B _ (mem_join (.inl rfl))⟩)) (l₂ z ⟨m.1, by simpa [inv_le_one₀, m.2] using B _ (mem_join (.inr rfl))⟩)
    simpa [inv_mul_le_iff₀ q] using this.trans ((div_le_iff₀ p).1 x.le)
  obtain ⟨b₁, n₁, b₂, n₂, E⟩ := laurent m
  refine ⟨_, M.mem.1 (M.frac_le (sub_mem m₁ (mul_mem (const_frac k) (join_le le_frac (forall_eq.2 i) n₁)))), fun z m => ?_⟩
  have key {a b : Cl} (h : ‖a‖₊ ≤ ε) (k : ‖b‖₊ ≤ 1) : ‖a + w * b‖₊ ≤ max 1 (ℓ / c) * ε :=
    add_le (by grw [h, ← le_max_left, one_mul]) (by grw [nnnorm_mul, k, y, ← le_max_right, mul_one])
  obtain j | j := le_total ‖v z‖₊ 1
  · simpa [sub_add] using key (l₁ z ⟨m, j⟩) (P.le n₁ z ⟨m, j⟩)
  · have n := ne_of_le one_pos j
    have e : g₁ z - g₂ z = _ := (inv_mul_eq_iff_eq_mul₀ (nnnorm_pos.1 q)).1 ((e z ⟨m, n⟩).trans (E z n))
    convert key (l₂ z ⟨m, j⟩) (Q.le (neg_mem n₂) z ⟨m, j⟩) using 2
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]; linear_combination -e

theorem induction {P : Set (Pt n) → Prop} {V : ι → Set (Pt n)} (a : ∀ i, s.Affinoid (V i)) (c : Y ⊆ ⋃ i, V i) (empty : P ∅) (base : ∀ i, ∀ W ⊆ Y ∩ V i, P W)
    (step : ∀ W u, s.Affinoid W → s.Analytic W u → P {z ∈ W | ‖u z‖₊ ≤ 1} → P {z ∈ W | 1 ≤ ‖u z‖₊} → P W) : P Y := by_contra fun N => by
  have split {T : Set (Pt n → Cl)} (i : T.Finite) {Y} (h : s.Affinoid Y) (N : ¬P Y) (a : ∀ u ∈ T, s.Analytic Y u) :
      ∃ W ⊆ Y, s.Affinoid W ∧ ¬P W ∧ ∀ u ∈ T, (∀ z ∈ W, ‖u z‖₊ ≤ 1) ∨ ∀ z ∈ W, 1 ≤ ‖u z‖₊ := by
    induction T, i using Set.Finite.induction_on with
    | empty => exact ⟨Y, le_rfl, h, N, nofun⟩
    | @insert u T _ _ H =>
    obtain ⟨W, l, h, N, k⟩ := H fun u m => a u (.inr m)
    have a := (a u (.inl rfl)).subset l
    have k {p : Pt n → Prop} (u m) := (k u m).imp (fun h z (m : z ∈ W ∧ p z) => h z m.1) fun h z (m : z ∈ W ∧ p z) => h z m.1
    obtain N | N := not_and_or.1 (mt (And.elim (step W u h a)) N)
    exacts [⟨_, fun _ m => l m.1, h.le_one a, N, Set.forall_mem_insert.2 ⟨.inl fun _ => And.right, k⟩⟩,
      ⟨_, fun _ m => l m.1, h.one_le a, N, Set.forall_mem_insert.2 ⟨.inr fun _ => And.right, k⟩⟩]
  choose d D t T e using fun i => (a i).2
  let G : Set (Pt n → Cl) := {1, (ℓ : Pt n → Cl)} ∪ ⋃ i, insert (d i) ↑(t i)
  have A : G ⊆ s.polys n := Set.union_subset (by simp [Set.insert_subset_iff]) (Set.iUnion_subset fun i => Set.insert_subset (D i) (T i))
  have F : G.Finite := Set.toFinite _
  obtain ⟨X, x, h, N, k⟩ := split (F.image (· * fun _ => (ℓ : Cl)⁻¹)) h N (Set.forall_mem_image.2 fun _ m => .mul (.of_polys (A m)) (.const (by simp)))
  let U := {g ∈ G | ∀ z ∈ X, (ℓ : ℝ≥0)⁻¹ ≤ ‖g z‖₊}
  have unit {g z} (i : g ∈ G) (m : z ∈ X) (l : 1 ≤ ‖g z‖₊) : g ∈ U := ⟨i, by
    simpa [mul_comm] using (k _ ⟨g, i, rfl⟩).resolve_left fun k => inv_ell_lt.not_ge (l.trans (by simpa using k z m))⟩
  have : Finite U := F.sep _
  have I (g d : U) : s.Analytic X (g.1 * d.1⁻¹) := .mul (.of_polys (A g.2.1)) (.inv (.of_polys (A d.2.1)) inv_ell_pos d.2.2)
  obtain ⟨W, w, -, N, k⟩ := split (Set.finite_range _) h N (Set.forall_mem_range.2 fun p : (U × U) × U × U => (I p.1.1 p.1.2).mul (I p.2.2 p.2.1))
  obtain ⟨y, Y⟩ : W.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => N (e ▸ empty)
  have one : 1 ∈ U := unit (by simp [G]) (w Y) (by simp)
  have H (i) : ∃ g ∈ U, ∃ d ∈ U, (∃ z ∈ W, ‖d z‖₊ < ‖g z‖₊) ∧ ∀ z ∈ W, z ∈ V i → ‖g z‖₊ ≤ ‖d z‖₊ := by
    by_cases! o : ∀ z ∈ W, z ∉ V i
    · exact ⟨1, one, ℓ, by simp [U, G], ⟨y, Y, by simpa using inv_ell_lt⟩, fun z a b => (o z a b).elim⟩
    obtain ⟨⟨y, a, b⟩, z, m, o⟩ := And.intro o (Set.not_subset.1 fun l => N (base i W (Set.subset_inter (w.trans x) l)))
    rw [e] at b o ⊢
    have u := unit (.inr (Set.mem_iUnion.2 ⟨i, .inl rfl⟩)) (w a) b.1
    obtain l | l := lt_or_ge ‖d i z‖₊ 1; · exact ⟨1, one, _, u, ⟨z, m, by simpa⟩, fun z _ m => by simpa using m.1⟩
    obtain ⟨g, j, o⟩ : ∃ g ∈ t i, ‖d i z‖₊ < ‖g z‖₊ := by simpa [l] using o
    exact ⟨g, unit (.inr (Set.mem_iUnion.2 ⟨i, .inr j⟩)) (w m) (l.trans o.le), _, u, ⟨z, m, o⟩, fun z _ m => m.2 g j⟩
  choose g p d q o v using H
  have P {g z} (i : g ∈ U) (m : z ∈ W) := inv_ell_pos.trans_le (i.2 z (w m))
  have := (Set.mem_iUnion.1 (c (x (w Y)))).nonempty
  obtain ⟨i, l⟩ := Directed.finite_le (r := (· ≥ ·)) (f := fun i (z : W) => ‖g i z‖₊ / ‖d i z‖₊) (fun i j => by
    have k := k _ ⟨((⟨_, p i⟩, ⟨_, q i⟩), ⟨_, p j⟩, ⟨_, q j⟩), rfl⟩
    have e (z) : ‖(g i * (d i)⁻¹ * (d j * (g j)⁻¹)) z‖₊ = ‖g i z‖₊ / ‖d i z‖₊ / (‖g j z‖₊ / ‖d j z‖₊) := by simp [div_eq_mul_inv]
    have P (z : W) := div_pos (P (p j) z.2) (P (q j) z.2)
    simp only [e] at k
    exact k.elim (fun k => ⟨i, le_rfl, fun z => (div_le_one (P z)).1 (k z z.2)⟩) fun k => ⟨j, fun z => (one_le_div (P z)).1 (k z z.2), le_rfl⟩) id
  obtain ⟨z, m, o⟩ := o i
  obtain ⟨j, J⟩ := Set.mem_iUnion.1 (c (x (w m)))
  exact o.not_ge ((div_le_one (P (q i) m)).1 ((l j ⟨z, m⟩).trans (div_le_one_of_le₀ (v j z m J) zero_le)))

end Stage.Affinoid

theorem Affinoid.glue (h : Affinoid Y) {V : ι → Set (Pt n)} (a : ∀ i, Affinoid (V i)) (c : Y ⊆ ⋃ i, V i) : ∀ᶠ s : Stage in atTop, ∃ C : ℝ≥0,
    ∀ (f : Pt n → Cl), ∀ ε > (0 : ℝ≥0), (∀ i, ∃ g, s.Analytic (Y ∩ V i) g ∧ ∀ z ∈ Y ∩ V i, ‖f z - g z‖₊ ≤ ε) →
      ∃ g, s.Analytic Y g ∧ ∀ z ∈ Y, ‖f z - g z‖₊ ≤ C * ε := by
  filter_upwards [h.eventually, eventually_all.2 fun i => (a i).eventually] with s h a
  refine h.induction (P := fun W => ∃ C, ∀ f, ∀ ε > 0, (∀ i, s.Within (Y ∩ V i) f ε) → s.Within W f (C * ε)) a c
    ⟨0, fun _ _ _ _ => ⟨_, .const (zero_mem _), nofun⟩⟩ (fun i W l => ⟨1, fun _ _ _ k => (k i).mono l (one_mul _).ge⟩) fun W u h a ⟨A, x⟩ ⟨B, y⟩ => ?_
  obtain ⟨C, H⟩ := h.glue_two a
  exact ⟨C * (A + B + 1), fun f ε p k => mul_assoc C _ ε ▸ H f _ (by positivity) ((x f ε p k).mono le_rfl (by gcongr; simp [add_assoc]))
    ((y f ε p k).mono le_rfl (by gcongr; exact le_add_right le_add_self))⟩

end SteinbergForms.Leaf
