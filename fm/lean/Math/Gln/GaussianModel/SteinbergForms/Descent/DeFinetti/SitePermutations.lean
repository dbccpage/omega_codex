import Gln.GaussianModel.SteinbergForms.Descent.DeFinetti.FormulaAction
import Gln.GaussianModel.MaassForms.RichFields.GenericMaps

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Twigs Equiv Set
open GaussianFoundations.Nullstellensatz (FlatExt)
open Function (update update_apply update_self update_injective update_eq_iff comp comp_def Injective not_injective_iff)
open GaussianFoundations.Laurent (Op Products)

variable {K N Ω : Lin} [Tensor K] {J γ : Type} [Preorder J] [Fintype J] [DecidableEq J] {q m : ℕ} {ε : ℝ} {L : Layout K J} {g : Fin q → Perm Site} {H R V : Set Site}

variable (K) in
abbrev Star := FieldUltrapower (Filter.hyperfilter ℕ) K

abbrev star : Op K →+* Op (Star K) := Op.mapHom (udiag _ K).toHom

theorem flat_star : FlatExt (udiag (Filter.hyperfilter ℕ) K) := Nullstellensatz.FlatTheory.ultra (FieldUltraproduct.ultra _ _) fun _ => Nullstellensatz.FlatTheory.refl K

variable [Complete K] [IsRich K]

instance products_star : Products (Star K) := ⟨rich_top.packings, fun g _ _ _ X c f _ =>
  let ⟨Θ, _, h⟩ := (SubField.Rich.uprod fun _ => rich_top).exists_swap_countable (X := X) (fun _ => le_baseConstantPart (by simp)) g c f; ⟨Θ, trivial, h⟩⟩

structure Twist (L : Layout K J) (g : Fin q → Perm Site) (H : Set Site) (s : γ → Matrix (Fin q → J) (Fin q → J) (Op (Star K))) where
  τ : Perm Site
  W : Fin q → Set Site
  (a b : Fin q → J → Op (Star K))
  (A B : (Fin q → J) → Op (Star K))
  countable (i) : (W i).Countable
  hidden (i) : Disjoint (H ∪ ⋃ i, W i) ((τ * g i) '' L.shared)
  visible (n w' w) : On (H ∪ ⋃ i, W i)ᶜ (τ • s n w' w).graph
  apart : Pairwise fun i l => Disjoint (W i) (W l)
  U_subset (i v) : g i '' L.U v ⊆ W i
  shared (i) : g i '' L.shared ⊆ W i ∪ (τ * g i) '' L.shared
  inv (i v) : a i v * b i v = 1 ∧ b i v * a i v = 1
  inv' (w) : A w * B w = 1
  «on» (i v) : On (W i ∪ (τ * g i) '' L.shared) (a i v).graph ∧ On (W i ∪ (τ * g i) '' L.shared) (b i v).graph
  off (i w) : On (L.piU g H w)ᶜ (a i (w i)).graph ∧ On (L.piU g H w)ᶜ (b i (w i)).graph
  off' (w) : On (L.piU g H w)ᶜ (A w).graph ∧ On (L.piU g H w)ᶜ (B w).graph
  step (i) {v' v} : v ≤ v' → On (W i ∪ (τ * g i) '' (L.U v' ∩ L.shared)) (b i v' * a i v).graph
  swap (i t v' v) : a i v * τ • g i • star (L.C t v' v) = g i • star (L.C t v' v) * a i v
  swap' (n w' w) : (List.ofFn fun i => b i (w' i) * a i (w i)).prod * τ • s n w' w = B w' * s n w' w * A w

theorem nonempty_twist [Countable γ] (c : H.Countable) (h : Disjoint H (⋃ i, g i '' L.shared))
    (d : Pairwise fun i l => Disjoint (g i '' (L.rest ∪ L.shared)) (g l '' (L.rest ∪ L.shared))) {s} (mem : ∀ n : γ, s n ∈ adm (L.piU g H)) :
    Nonempty (Twist L g H s) := by
  classical
  choose T t o using fun p : γ × _ × _ => exists_on (s p.1 p.2.1 p.2.2).graph
  obtain ⟨B, b, hB, gB, oB⟩ : ∃ B : Set Site, B.Countable ∧ H ⊆ B ∧ (∀ i, ∀ x ∈ L.rest ∪ L.shared, g i x ∈ B) ∧ ∀ n w' w, On B (s n w' w).graph :=
    ⟨_, (c.union (countable_iUnion fun i => L.countable_all.image (g i))).union (countable_iUnion t), fun _ m => .inl (.inl m),
      fun i x m => .inl (.inr (mem_iUnion_of_mem i ⟨x, m, rfl⟩)), fun n w' w => On.inr (On.mono (o (n, w', w)) (subset_iUnion T _))⟩
  have sh {k x} (m : x ∈ L.sites k) : x ∈ L.shared := .inr (mem_iUnion_of_mem k m)
  have inj {i l x y} (a : x ∈ L.rest ∪ L.shared) (b : y ∈ L.rest ∪ L.shared) (e : g i x = g l y) : i = l ∧ x = y := by
    obtain rfl := d.eq (not_disjoint_iff.2 ⟨_, ⟨x, a, e⟩, y, b, rfl⟩); simpa using e
  have used {k x v} (a : x ∈ L.sites k) : x ∈ L.U v → k ∈ L.used v := by
    rintro (b | b); exact (disjoint_left.1 (L.fresh k) (.inl b) a).elim
    obtain ⟨l, m, b⟩ := mem_iUnion₂.1 b; rwa [L.pairwise.eq (not_disjoint_iff.2 ⟨x, a, b⟩)]
  obtain ⟨τ, Y, u, fix, far, y, apart, zero, add, on, swap⟩ := exists_swaps (A := fun k : Fin q × L.I => g k.1 '' L.sites k.2) (fun k l n => disjoint_left.2 <| by
    rintro _ ⟨x, a, rfl⟩ ⟨y, b, eq⟩; obtain ⟨e, rfl⟩ := inj (.inr (sh b)) (.inr (sh a)) eq
    exact n (Prod.ext e.symm (L.pairwise.eq (not_disjoint_iff.2 ⟨y, a, b⟩)))) b (fun k => image_subset_iff.2 fun x m => gB _ x (.inr (sh m)))
    (Sum.elim (fun p : γ × _ × _ => s p.1 p.2.1 p.2.2) fun p : _ × _ × _ × _ => g p.1 • star (L.C p.2.1 p.2.2.1 p.2.2.2))
  replace far i {k x} (m : x ∈ L.sites k) : τ (g i x) ∉ B := disjoint_right.1 far ⟨_, mem_iUnion_of_mem (i, k) ⟨x, m, rfl⟩, rfl⟩
  have yB {k x} (m : x ∈ B) : x ∉ Y k ∧ τ x ∉ Y k := ⟨disjoint_left.1 (y k).2 (.inl m), disjoint_left.1 (y k).2 (.inr ⟨x, m, rfl⟩)⟩
  let F (w : Fin q → J) : Fin q × L.I → ℤ := {k | k.2 ∈ L.used (w k.1)}ᶜ.indicator 1
  let f (i v) : Fin q × L.I → ℤ := {k | k.1 = i → k.2 ∈ L.used v}ᶜ.indicator 1
  let W i := g i '' (L.rest ∪ ⋃ k, L.sites k) ∪ ⋃ k, Y (i, k)
  have off (w : Fin q → J) (n : Fin q × L.I → ℤ) (z : ∀ k, k.2 ∈ L.used (w k.1) → n k = 0) : On (L.piU g H w)ᶜ (u n).graph := on n _ fun k ne x a m => by
    have b : x ∈ B := union_subset hB (iUnion_subset fun i => image_subset_iff.2 fun x m => gB i x (L.U_subset _ m)) m
    obtain (⟨x, a, rfl⟩ | ⟨_, ⟨x, a, rfl⟩, rfl⟩) | a := a; rotate_left; exacts [far _ a b, (yB b).1 a, m.elim
      (disjoint_left.1 h · (mem_iUnion_of_mem _ ⟨x, sh a, rfl⟩)) fun m => by
        obtain ⟨i, z', u, e⟩ := mem_iUnion.1 m; obtain ⟨rfl, rfl⟩ := inj (L.U_subset _ u) (.inr (sh a)) e; exact ne (z k (used a u))]
  have lies i (n : Fin q × L.I → ℤ) {S} (z : ∀ k, n k ≠ 0 → k.1 = i ∧ L.sites k.2 ⊆ S) : On (W i ∪ (τ * g i) '' S) (u n).graph := on n _ fun k ne => by
    obtain ⟨rfl, l⟩ := z k ne
    rintro x ((⟨x, a, rfl⟩ | ⟨_, ⟨x, a, rfl⟩, rfl⟩) | a)
    exacts [.inl (.inl ⟨x, .inr (mem_iUnion_of_mem _ a), rfl⟩), .inr ⟨x, l a, rfl⟩, .inl (.inr (mem_iUnion_of_mem k.2 a))]
  have all : L.rest ∪ ⋃ k, L.sites k ⊆ L.rest ∪ L.shared := union_subset_union_right _ subset_union_right
  have vis {x} (b : x ∈ B) (h : x ∉ H) (r : ∀ i, ∀ z ∈ L.rest, g i z ≠ x) : τ x ∉ H ∪ ⋃ i, W i := fun n => by
    have k : τ x ∈ H ∨ ∃ l, τ x ∈ g l '' (L.rest ∪ ⋃ k, L.sites k) := n.imp_right fun m => (mem_iUnion.1 m).imp fun _ m => m.resolve_right (by simp [(yB b).2])
    have no : x ∉ ⋃ k : Fin q × L.I, g k.1 '' L.sites k.2 := fun m =>
      let ⟨l, z, a, e⟩ := mem_iUnion.1 m; far l.1 a (e ▸ k.elim (hB ·) fun ⟨l, z, m, e⟩ => e ▸ gB l z (all m))
    rw [fix _ ⟨b, no⟩] at k
    obtain k | ⟨l, z, k | k, e⟩ := k; exacts [h k, r l z k e, let ⟨k, a⟩ := mem_iUnion.1 k; no (mem_iUnion_of_mem (l, k) ⟨z, a, e⟩)]
  refine ⟨τ, W, fun i v => u (f i v), fun i v => u (-f i v), fun w => u (F w), fun w => u (-F w),
    fun i => ((L.countable_all.mono all).image _).union (countable_iUnion fun _ => (y _).1), fun i => disjoint_right.2 ?_,
    fun n w' w => On.mono (on_smul (On.inter (oB n w' w) (mem n w' w).2) τ) (image_subset_iff.2 fun x m =>
      vis m.1 (m.2 <| .inl ·) fun i z k e => m.2 (.inr (mem_iUnion_of_mem i ⟨z, .inl k, e⟩))), fun i l n => disjoint_left.2 ?_,
    fun i v => subset_union_of_subset_left (image_mono (union_subset_union_right _ (iUnion₂_subset_iUnion ..))) _, fun i => ?_,
    by simp [← add, zero], by simp [← add, zero], fun i v => by constructor <;> refine lies i _ fun k n => ⟨?_, fun _ => sh⟩ <;> simp [f] at n <;> exact n.1,
    fun i w => by constructor <;> apply off <;> simp [f] <;> grind, fun w => by constructor <;> apply off <;> simp [F],
    fun i v' v l => add .. ▸ lies i _ fun k n => ?_, fun i t v' v => swap _ (.inr (i, t, v', v)) ?_, fun n w' w => ?_⟩
  · rintro _ ⟨x, m, rfl⟩
    refine vis (gB i x (.inr m)) (disjoint_right.1 h (mem_iUnion_of_mem _ ⟨x, m, rfl⟩)) fun l z k e => ?_
    exact (L.disjoint.union_right (disjoint_iUnion_right.2 fun k => (L.fresh k).mono_left subset_union_left)).ne_of_mem k m (inj (.inl k) (.inr m) e).2
  · rintro _ (⟨x, a, rfl⟩ | a) (⟨z, b, e⟩ | b)
    exacts [n (inj (all b) (all a) e).1.symm, by simp [(yB (gB i x (all a))).1] at b, by simp [← e, (yB (gB l z (all b))).1] at a,
      disjoint_left.1 (disjoint_iUnion_left.2 fun _ => disjoint_iUnion_right.2 fun _ => apart (by simp [n])) a b]
  · rintro _ ⟨x, m, rfl⟩; by_cases no : x ∈ ⋃ k, L.sites k; exact .inl (.inl ⟨x, .inr no, rfl⟩)
    exact .inr ⟨x, m, fix _ ⟨gB i x (.inr m), fun a => let ⟨k, z, a, e⟩ := mem_iUnion.1 a; no (mem_iUnion_of_mem k.2 ((inj (.inr (sh a)) (.inr m) e).2 ▸ a))⟩⟩
  · have : k.1 = i ∧ k.2 ∈ L.used v' := by have : k.2 ∈ L.used v → k.2 ∈ L.used v' := (L.used.mono l ·); simp [f, indicator] at n; grind
    exact ⟨this.1, fun x m => ⟨.inr (mem_biUnion this.2 m), sh m⟩⟩
  · refine On.mono (on_smul (S := L.spare ∪ ⋃ k ∉ L.used v, L.sites k) (by simpa using L.on_C t v' v) _) ?_
    rintro _ ⟨x, m, rfl⟩
    have s : x ∈ L.shared := union_subset_union_right _ (iUnion₂_subset_iUnion ..) m
    refine ⟨gB i x (.inr s), fun u => ?_⟩
    obtain ⟨k, n, z, a, eq⟩ := mem_iUnion₂.1 u; obtain ⟨e, rfl⟩ := inj (.inr (sh a)) (.inr s) eq
    exact m.elim (disjoint_left.1 (L.fresh _) <| .inr ·) (fun m a => let ⟨l, m, b⟩ := mem_iUnion₂.1 m; m (L.pairwise.eq (not_disjoint_iff.2 ⟨z, a, b⟩) ▸ n e)) a
  have prod (l : List _) : (l.map u).prod = u l.sum := by induction l <;> simp [zero, add, *]
  have sum (w : Fin q → J) : ∑ i, f i (w i) = F w := by ext k; simp [f, F, indicator, ite_and]
  have := swap {k | k.2 ∈ L.used (w k.1)} (.inl (n, w', w)) (On.mono (On.inter (oB n w' w) (mem n w' w).2) fun x m => ⟨m.1, fun a =>
    let ⟨k, n, z, a, e⟩ := mem_iUnion₂.1 a; m.2 (.inr (mem_iUnion_of_mem k.1 ⟨z, .inr (mem_biUnion n a), e⟩))⟩)
  refine .trans ?_ ((congrArg (u (-F w') * ·) this).trans (mul_assoc ..).symm)
  simp only [← mul_assoc, ← add]; congr 1
  exact (congrArg _ (List.map_ofFn ..).symm).trans ((prod _).trans (by rw [List.sum_ofFn, Finset.sum_add_distrib, Finset.sum_neg_distrib, sum, sum]))

end SteinbergForms.Descent
