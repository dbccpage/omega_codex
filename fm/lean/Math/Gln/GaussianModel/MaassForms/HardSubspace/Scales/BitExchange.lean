import Gln.GaussianModel.MaassForms.HardSubspace.Scales.FlagDifferenceLaw

noncomputable section
namespace Maass.HardSubspace₂.Scales
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set Lin.Sub Function
open scoped symmDiff
variable {L : Lin} [Ranked L] {A P Q R : Type} {l : ℝ}

open Classical in
def split (e : P ↪ Q) : (P → Bool) × ({q // ¬∃ p, e p = q} → Bool) ≃ (Q → Bool) where
  toFun x := extend e x.1 (extend Subtype.val x.2 default)
  invFun z := (z ∘ e, z ∘ Subtype.val)
  left_inv x := by
    ext q
    · exact e.injective.extend_apply ..
    · exact (extend_apply' _ _ _ q.2).trans (Subtype.val_injective.extend_apply ..)
  right_inv z := funext fun q => by
    by_cases h : ∃ p, e p = q
    · obtain ⟨p, rfl⟩ := h; exact e.injective.extend_apply ..
    · exact (extend_apply' _ _ _ h).trans (Subtype.val_injective.extend_apply _ _ (⟨q, h⟩ : {q // ¬∃ p, e p = q}))

@[simp] theorem extend_at (e : P ↪ Q) (u : P → Bool) (z p) : extend e u z (e p) = u p := e.injective.extend_apply ..

theorem extend_eq {e : P ↪ Q} {u : P → Bool} {z w} (a : ∀ p, w (e p) = u p) (b : ∀ q, (¬∃ p, e p = q) → w q = z q) : extend e u z = w :=
  funext fun q => by
    by_cases h : ∃ p, e p = q
    · obtain ⟨p, rfl⟩ := h; simp [a]
    · rw [extend_apply' _ _ _ h, b q h]

theorem extend_extend (e : P ↪ Q) (f : Q ↪ R) (u : P → Bool) (w z) : extend f (extend e u w) z = extend (e.trans f) u (extend f w z) := by
  refine (extend_eq (by simp) fun r n => ?_).symm
  by_cases h : ∃ q, f q = r
  · obtain ⟨q, rfl⟩ := h; rw [extend_at, extend_at, extend_apply']; simpa using n
  · simp only [extend_apply' _ _ _ h]

def Apart (S : Set P) (e f : P ↪ Q) : Prop := ∀ p q, e p = f q ↔ p = q ∧ q ∉ S

theorem Apart.symm {S} {e f : P ↪ Q} (h : Apart S e f) : Apart S f e := fun p q => by have := h q p; grind

def out (s : A ↪ P) : P ↪ A ⊕ P := ⟨extend s .inl .inr, LeftInverse.injective (g := Sum.elim s id) fun p => by
  by_cases h : ∃ a, s a = p
  · obtain ⟨a, rfl⟩ := h; simp [s.injective.extend_apply]
  · simp [extend_apply' _ _ _ h]⟩

@[simp] theorem out_at (s : A ↪ P) (a) : out s (s a) = .inl a := s.injective.extend_apply ..

theorem out_off {s : A ↪ P} {p} (h : p ∉ range s) : out s p = .inr p := extend_apply' _ _ _ h

theorem apart_out (s : A ↪ P) : Apart (range s) .inr (out s) := fun p q => by
  by_cases h : q ∈ range s
  · obtain ⟨a, rfl⟩ := h; simp
  · simp only [out_off h, h]; simp

def tag (c : P → A) : P ↪ P × A := ⟨fun p => (p, c p), fun _ _ h => congr($h.1)⟩

@[simp] theorem tag_apply (c : P → A) (p) : tag c p = (p, c p) := rfl

open Classical in
def side (S : Set P) : P ↪ P ⊕ P := ⟨fun p => if p ∈ S then .inl p else .inr p, fun _ _ => by grind⟩

open Classical in
theorem side_apply (S : Set P) (p) : side S p = if p ∈ S then .inl p else .inr p := rfl

theorem apart_side (S T : Set P) : Apart (S ∆ T) (side S) (side T) := fun p q => by simp only [side_apply, mem_symmDiff]; grind

variable [Finite A] [Finite P] [Finite Q] [Finite R]

def push (e : P ↪ Q) : GaussianFoundations.Flag.Map (L.Sub (P → Bool)) (L.Sub (Q → Bool)) := spread (split e)

theorem mem_push {e : P ↪ Q} {X : L.Sub _} {v} : v ∈ push e X ↔ ∀ z, (fun u => v (extend e u z)) ∈ X := by
  refine mem_spread.trans ⟨fun h z => ?_, fun h r => h (extend Subtype.val r default)⟩
  convert h (z ∘ Subtype.val) using 3
  exact extend_eq (extend_at _ _ _) fun q n => (extend_apply' _ _ _ n).trans (Subtype.val_injective.extend_apply _ _ (⟨q, n⟩ : {q // ¬∃ p, e p = q}))

theorem mem_push_equiv {e : P ≃ Q} {X : L.Sub _} {v} : v ∈ push e.toEmbedding X ↔ (fun u => v (u ∘ e.symm)) ∈ X := by
  have (u : P → Bool) z : extend e.toEmbedding u z = u ∘ e.symm := extend_eq (by simp) fun q n => (n (e.surjective q)).elim
  simp only [mem_push, this, forall_const]

theorem push_push (e : P ↪ Q) (f : Q ↪ R) (X : L.Sub _) : push f (push e X) = push (e.trans f) X := by
  ext v; simp only [mem_push, extend_extend]
  exact ⟨fun h z => by simpa only [extend_eq (e := f) (u := z ∘ f) (z := z) (w := z) (by simp) (by simp)] using h z (z ∘ f), fun h _ _ => h _⟩

theorem push_inf (e : P ↪ Q) (X Y : L.Sub _) : push e (X ⊓ Y) = push e X ⊓ push e Y := spread_inf ..

theorem push_sup (e : P ↪ Q) (X Y : L.Sub _) : push e (X ⊔ Y) = push e X ⊔ push e Y := spread_sup ..

variable (y z : SubspaceFlag₂ L (P → Bool)) {S T : Set P}

theorem map_push (e : P ↪ Q) (f : Q ↪ R) : (y.map (push e)).map (push f) = y.map (push (e.trans f)) := GaussianFoundations.Flag.ext fun _ => push_push ..

@[simp] theorem map_push_refl : y.map (push (.refl P)) = y := GaussianFoundations.Flag.ext fun _ => Lin.Sub.ext fun _ => mem_push_equiv (e := .refl P)

theorem gap_push (e : P ↪ Q) : gap (y.map (push e)) (z.map (push e)) = gap y z := gap_spread ..

def ex (S : Set P) : Measure ℝ := gap (y.map (push .inr)) (y.map (push (out (.subtype (· ∈ S)))))

instance : IsProbabilityMeasure (ex y S) := by unfold ex; infer_instance

theorem Apart.gap_eq {e f : P ↪ Q} (h : Apart S e f) (y : SubspaceFlag₂ L (P → Bool)) : gap (y.map (push e)) (y.map (push f)) = ex y S := by
  let F : S ⊕ P ↪ Q := ⟨Sum.elim (f ∘ (↑)) e, (f.injective.comp Subtype.val_injective).sumElim e.injective fun q p k => ((h p q).1 k.symm).2 q.2⟩
  rw [ex, ← gap_push _ _ F, map_push, map_push]; congr 3; ext p
  by_cases m : p ∈ S
  · exact congr(F $(out_at (.subtype (· ∈ S)) ⟨p, m⟩)).symm
  · rw [Embedding.trans_apply, out_off (by simpa)]; exact ((h p p).2 ⟨rfl, m⟩).symm

theorem gap_tag (c d : P → A) (S : Set P) (h : ∀ p, c p = d p ↔ p ∉ S) : gap (y.map (push (tag c))) (y.map (push (tag d))) = ex y S :=
  Apart.gap_eq (fun p q => by simp only [tag_apply]; grind) y

theorem ex_push (e : P ↪ Q) (S : Set Q) : ex (y.map (push e)) S = ex y (e ⁻¹' S) := by
  rw [← gap_tag _ (fun _ => False) (· ∈ S) S (by simp), map_push, map_push]
  exact Apart.gap_eq (fun p q => by simp) y

abbrev exchangeDisplacement (S : Set P) : ℝ := measureRootMeanSquare (ex y S)

theorem disp_empty_eq_zero : exchangeDisplacement y ∅ = 0 := by rw [exchangeDisplacement, ← gap_tag y default (default : P → Unit) ∅ (by simp)]; simp [rootMeanSquare_gap]

theorem disp_symmDiff_sq_le (S T : Set P) : exchangeDisplacement y (S ∆ T) ^ 2 ≤ exchangeDisplacement y S ^ 2 + exchangeDisplacement y T ^ 2 := by
  have e (U V : Set P) := gap_tag y (· ∈ U) (· ∈ V) (U ∆ V) (by simp only [mem_symmDiff]; grind)
  let f (U : Set P) := y.map (push (tag (· ∈ U)))
  have := rootMeanSquare_quadrilateral (f ⊥) (f S) (f (S ∆ T)) (f T)
  simp only [f, e, bot_symmDiff, symmDiff_bot, symmDiff_symmDiff_cancel_left, symmDiff_symmDiff_cancel_right] at this
  linarith

theorem disp_le_two_mul_of_subset (h : S ⊆ T) : exchangeDisplacement y S ≤ 2 * exchangeDisplacement y T := by
  let f (U V : Set P) := y.map (push (tag fun p => (p ∈ U, p ∈ V)))
  have := rootMeanSquare_triangle (f ∅ ∅) (f ∅ T) (f S ∅)
  rwa [gap_tag y _ _ S (by simp), gap_tag y _ _ T (by simp), gap_tag y _ _ T (by grind), ← two_mul] at this

variable {y z}

theorem Close.exchangeDisplacement_le_add (h : Close y z l) (S) : exchangeDisplacement y S ≤ exchangeDisplacement z S + 2 * l := (h.map _).measureRootMeanSquare_le_add (h.map _)

theorem Close.tail_ex_le (h : Close y z l) (S) {a b : ℝ} (o : b + 2 * l ≤ a) : tail (ex y S) a ≤ tail (ex z S) b := (h.map _).tail_le (h.map _) o

theorem close_of_le {e : P ↪ P} (i : Involutive e) (h : ∀ t, y t ≤ push e (y (t - l))) : Close (y.map (push e)) y l := fun t => by
  have := (push e).mono (h t)
  rw [push_push, show e.trans e = .refl P from Embedding.ext i, ← GaussianFoundations.Flag.map_apply _ (push (.refl P)), map_push_refl] at this
  exact ⟨this, h t⟩

end Maass.HardSubspace₂.Scales
