import Gln.GaussianModel.SteinbergForms.Canonical.Forms.GeneratedLineBundles

noncomputable section
namespace SteinbergForms.Canonical.Forms
open Matrix Finset Filter Topology GaussianFoundations GaussianFoundations.Laurent
open Fintype (card)

set_option linter.unusedSectionVars false

variable {m : ℕ} {A a b : Type} [Ring A] [Sited A] [Filtered A] [Space A m] [Constants A] [Common A] [Fintype a] [Fintype b] {S : Set Site} {v : Width}

def Len.Spanned (L : Len m A) : Prop := ∀ {r : A} {q w}, r ∈ ratio 1 q → (∀ k, 0 < w k) →
  ∃ W, ∀ ε ∈ Set.Ioc 0 1, Roughly w r W ε (vol m w - (L.row w fun _ : Unit => r) - ε) ε

def Fills (q : b → (R A)ˣ) (w : b → Width) (r : Matrix a b A) (x : ℝ) : Prop :=
  ∀ ε > 0, ∃ (ι : Type) (_ : Fintype ι) (s : Matrix b ι A), (∀ j i, s j i ∈ sec (q j) (w j)) ∧ r * s = 0 ∧ x ≤ ℓ.len (fun _ => dg ε) s + ε

@[fun_prop] theorem Len.continuous_null (L : Len m A) (r : Matrix a b A) : Continuous (L.null · r) := by unfold null; fun_prop

theorem Fills.of {q w} {r : Matrix a b A} {x} (f : ℝ → ℝ) (h : ∀ ε > 0, ∃ (ι : Type) (_ : Fintype ι) (s : Matrix b ι A), (∀ j i, s j i ∈ sec (q j) (w j)) ∧ r * s = 0 ∧
    f ε ≤ ℓ.len (fun _ => dg ε) s) (l : x ≤ f 0) (c : ContinuousAt f 0 := by fun_prop) : Fills q w r x := fun ε e => by
  obtain ⟨δ, d, i, j⟩ := ((small (f := id) (g := fun _ => ε) e).and (small (f := fun _ => x - ε) (g := f) (by linarith))).pos
  obtain ⟨_, _, s, p, q, n⟩ := h δ d
  exact ⟨_, _, s, p, q, by linarith [ℓ.mono s (v := fun _ => dg δ) (v' := fun _ => dg ε) fun _ _ => i.le]⟩

theorem exists_onto {q : b → (R A)ˣ} {w : b → Width} (h : ∀ j, Gives (q j) (w j) v (vol m (v + w j))) :
    ∃ (ι : Type) (_ : Fintype ι) (t : Matrix b ι A), (∀ j i, t j i ∈ sec (q j) (w j)) ∧ size m (v + w ·) ≤ ℓ.len (fun _ => v) t := by
  classical
  choose ι _ t p l using h
  refine ⟨b × Σ j, ι j, inferInstance, of fun j i => if j = i.1 then if i.2.1 = j then t _ i.2.2 else 0 else 0, fun j i => ?_, le_trans (sum_le_sum fun j _ => ?_)
    (ℓ.triangle (fun j (_ : Unit) => j) Prod.mk (u := fun _ _ => v) (g := fun j => of fun _ i => if i.1 = j then t _ i.2 else 0) fun _ _ _ _ => rfl)⟩
  · dsimp; split_ifs with _ e; exacts [e ▸ p .., zero_mem _, zero_mem _]
  · exact (l j).trans (ℓ.sub id (⟨j, ·⟩) (by simp))

namespace Len.Spanned
variable {L : Len m A} (h : L.Spanned) (p : ∀ k, 0 < v k)
include h p

theorem square [Nonempty b] {r : Matrix b b A} {Q : b → (R A)ˣ} (k : ∀ i j, r i j ∈ ratio 1 (Q i)) (c : S.Countable) :
    ∃ q : (R A)ˣ, Lies Sᶜ q ∧ Dense q v ∧ Fills (fun _ => q) (fun _ => v) r (L.null (fun _ => v) r) := by
  classical
  obtain ⟨T, d, l⟩ := exists_lies (r, Q)
  obtain ⟨e, he, u, o, -⟩ := exists_units A b d (0 : A)
  obtain ⟨U, d', on⟩ := exists_lies e
  rw [lies_prod] at l
  have cr x y i j := (commute_of ((l.1.apply i).apply j) ((o.apply x).apply y)).symm
  have cq {z : (R A)ˣ} (l : Lies T z) (x y) := (commute_of ((lies_val _).2 l) (lies_emb ((o.apply x).apply y))).symm
  have inv {Q : b → (R A)ˣ} (l : ∀ i, Lies T (Q i)) : (∑ x, (Q x)⁻¹.1 * emb (e x x)) * ∑ x, (Q x).1 * emb (e x x) = 1 := by
    simp [Finset.sum_mul, Finset.mul_sum, mul_assoc, (cq (l _) _ _).left_comm, ← map_mul, u.mul, apply_ite emb, ← map_sum, u.sum]
  obtain ⟨W, g⟩ := h (r := ∑ x, ∑ y, r x y * e x y) (q := ⟨_, _, by simpa using inv (lies_inv <| l.2.apply ·), inv l.2.apply⟩) (w := v)
    (sum_mem fun x _ => sum_mem fun y _ => by
      simpa [-map_mul, mem_ratio, Finset.sum_mul, mul_assoc, ← map_mul, (cr ..).left_comm, u.mul, apply_ite emb] using
        rat.mul_mem (mem_ratio.1 (k x y)) (Common.const_rat (he x y))) p
  obtain ⟨q, off, dense, n⟩ := exists_reach (a := 0) p (c.union d') (by simpa only [zero_add] using g)
  refine ⟨q, off.mono (by grind), dense, .of (L.null (fun _ => v) r - card b * ·) (fun ε z => ?_) (by simp)⟩
  obtain ⟨ι, _, s, hs, full, kills⟩ := n ε z
  replace kills i : (∑ x, ∑ y, r x y * e x y) * s i = 0 := Common.eq_zero <| by
    simpa using (Space.le_row 1 _).trans ((ℓ.sub id (fun _ => i) fun _ _ => rfl).trans (kills 1))
  refine ⟨b × ι, inferInstance, .of fun y i => e i.1 y * s i.2, fun y i => ?_, ?_, ?_⟩
  · simpa using mul_sec ⟨const_ratio (he i.1 y), const_form (he ..)⟩ (hs i.2) ((on.apply _).apply _) (off.mono (by grind))
  · ext x i; have := congr(e i.1 x * $(kills i.2)); rw [← mul_assoc] at this
    simp only [Finset.mul_sum, (cr ..).left_comm, u.mul] at this; simpa [mul_apply, Finset.sum_mul, mul_assoc] using this
  have i := u.pack L (const_form <| he · ·) (fun _ : Unit => v) (M := .of fun (i : b × Unit) j => r i.1 j.1)
    (o.apart (T := T) (lies_pi.2 fun i => lies_pi.2 fun j => (l.1.apply i.1).apply j.1) disjoint_compl_left)
  rw [L.reindex (f := r) (g := .of fun (i j : b × Unit) => r i.1 j.1) (v := fun _ => v) (.prodPUnit _) (.prodPUnit _) fun _ _ => rfl] at i
  refine le_trans ?_ (ℓ.le_left (g := .of fun (i : b × Unit) (j : b × ι) => if i.1 = j.1 then Matrix.of (fun _ => s) i.2 j.2 else 0) (.of fun i y => e y i.1) ?_)
  · rw [ℓ.copies fun _ => dg ε, null, i]; simp only [size_const, of_apply]; linarith [mul_le_mul_of_nonneg_left full (card b).cast_nonneg]
  · ext; simp [mul_apply, ← mul_assoc, u.mul, ← Finset.sum_mul, u.sum]

theorem free {r : Matrix a b A} {Q : a → (R A)ˣ} (k : ∀ i j, r i j ∈ ratio 1 (Q i)) (c : S.Countable) :
    ∃ q : (R A)ˣ, Lies Sᶜ q ∧ Dense q v ∧ Fills (fun _ => q) (fun _ => v) r (L.null (fun _ => v) r) := by
  classical
  let X : Matrix (Option a ⊕ b) a A := submatrix (1 : Matrix _ (Option a ⊕ b) A) id (Sum.inl ∘ some)
  obtain ⟨q, o, d, f⟩ := h.square p (r := X * (r * fromCols (0 : Matrix b (Option a) A) (1 : Matrix b b A))) (Q := Sum.elim (Option.elim · 1 Q) 1)
    (by rintro ((_ | i) | i) (j | j) <;> simp [X, mul_apply, one_apply, k]) c
  refine ⟨q, o, d, .of (fun ε => L.null (fun _ => v) r + card (Option a) * (vol m v - vol m (dg ε + v)) - ε) (fun ε e => ?_) (by simp)⟩
  obtain ⟨ι, _, s, hs, z, l⟩ := f ε e
  rw [← fromRows_toRows s] at z l
  refine ⟨ι, ‹_›, s.toRows₂, (hs <| .inr ·), ?_, ?_⟩
  · simp only [Matrix.mul_assoc, fromCols_mul_fromRows] at z; ext i j; simpa [X, mul_apply, one_apply] using congr($z (.inl (some i)) j)
  have i := (ℓ.rel_le_len (v := fun _ => dg ε) s.toRows₁ s.toRows₂).trans (ℓ.le_target (u := fun _ => dg ε + v) fun _ _ => widen (hs ..).2)
  grw [null, L.le (v := fun _ => v) X _ (fun i => Sum.rec (fun _ => zero_mem _) (Maps.one (u := fun _ => v) le_rfl i)) rfl] at l
  simp [rel, null] at i l ⊢; linarith

variable {r : Matrix a b A} {Q : a → (R A)ˣ} {q : b → (R A)ˣ} {w : b → Width} (k : ∀ i j, r i j ∈ ratio (q j) (Q i)) (g : ∀ j, Gives (q j) (w j) v (vol m (v + w j)))
include k g

omit h in
theorem lines (h : (ℓ : Len m A).Spanned) (c : S.Countable) : ∃ e : (R A)ˣ, Lies Sᶜ e ∧ Dense e v ∧ Fills (e * q ·) (v + w ·) r (ℓ.null (v + w ·) r) := by
  classical
  obtain ⟨κ, _, t, ht, l⟩ := exists_onto g
  obtain ⟨T, d, on⟩ := exists_lies t
  obtain ⟨e, o, dense, f⟩ := h.free p (r := r * t) (fun i j => sum_mem fun l _ => mul_ratio (k i l) (ht l j).1) (c.union d)
  refine ⟨e, o.mono (by grind), dense, .of (fun ε => ℓ.null (v + w ·) r + ℓ.null (fun _ => v) (r * t) - ℓ.null (fun _ => dg ε + v) (r * t) - ε) (fun ε z => ?_) (by simp)⟩
  obtain ⟨ι, _, s, hs, kills, n⟩ := f ε z
  refine ⟨ι, ‹_›, t * s, fun j i => sum_mem fun l _ => mul_sec (ht j l) (hs l i) ((on.apply j).apply l) (o.mono (by grind)), by rwa [← Matrix.mul_assoc], ?_⟩
  have i := (ℓ.rel_le (u := fun _ => v) (g := t) (k := r * t) 1 1 1 (.one fun _ => by widths) (by simp) (by simp)).trans
    (ℓ.rel_le_span (u := fun _ => dg ε) (v := fun _ => dg ε + v) t (fun _ _ => widen (hs ..).2) kills)
  grw [rel, ← ℓ.sub (f := fromRows t (r * t)) (u := fun _ => v) (g := t) .inl id fun _ _ => rfl, ℓ.right (u := (v + w ·)) r fun _ _ => widen (ht ..).2] at i
  rw [null]; linarith

end Len.Spanned
end SteinbergForms.Canonical.Forms
