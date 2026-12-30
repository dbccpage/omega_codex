import Gln.GaussianModel.Foundations.Laurent.GaussLemma.Cells
import Gln.GaussianModel.Foundations.Laurent.TwoVariables.Poles

noncomputable section
namespace GaussianFoundations.Laurent.Gauss
open Set Function Ser
variable {F R G : Type} [OpField F] [OpField R] [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  {α β : Type*} [MulAction Sym α] [MulAction Sym β] {f g : ℕ → Ser F} {ε D N : ℝ}

theorem exists_copies {x : α} {y : β} (h : x ⫫ y) : ∃ g : ℕ → Sym, (g · • x) ⫫ (g · • y) ∧ Pairwise (g · • (x, y) ⫫ g · • (x, y)) := by
  obtain ⟨u, h, k⟩ := h.exists_frame
  obtain ⟨v, h, l⟩ := h.symm.exists_frame
  obtain ⟨w, s, -⟩ := Frame.exists_family (ℕ × Bool) u
  choose g e e' using fun i => Frame.exists_perm₂ h.symm (@s (i, false) (i, true) (by simp))
  replace k (i) : Lies (range (w (i, false))) (g i • x) := by rw [← e]; exact range_comp (g i) u ▸ k.image (g i)
  replace l (i) : Lies (range (w (i, true))) (g i • y) := by rw [← e']; exact range_comp (g i) v ▸ l.image (g i)
  have d {i j} (n : i ≠ j) : Disjoint (range (w i)) (range (w j)) := disjoint_range_iff.2 (Frame.apart_frame.1 (s n))
  refine ⟨g, Lies.apart (S := ⋃ i, range (w (i, false))) (T := ⋃ i, range (w (i, true)))
    (lies_pi.2 fun i => (k i).mono (subset_iUnion_of_subset i .rfl)) (lies_pi.2 fun i => (l i).mono (subset_iUnion_of_subset i .rfl)) (by simp [d]), ?_⟩
  have m (i) := lies_prod.2 ⟨(k i).mono subset_union_left, (l i).mono subset_union_right⟩
  exact fun i j n => (m i).apart (m j) (by simp [d, n])

def Small (ε : ℝ) (f : ℕ → Ser F) : Prop := ∃ c, ∀ l : List ℕ, l.Nodup → (l.map f).prod ∈ Val (l.length * ε - c)

namespace Small

theorem add (h : Small ε f) (k : Small ε g) (c : Pairwise fun i j => Commute (g i) (f j)) : Small ε fun i => f i + g i := by
  have expand (l : List ℕ) (n : l.Nodup) (S : AddSubgroup (Ser F)) (h : ∀ u v : List ℕ, u.Sublist l → v.Sublist l →
      u.length + v.length = l.length → (u.map f).prod * (v.map g).prod ∈ S) : (l.map fun i => f i + g i).prod ∈ S := by
    induction n generalizing S with
    | nil => simpa using h [] []
    | @cons i l n _ q =>
      rw [List.map_cons, List.prod_cons, add_mul]
      refine add_mem (q (S.comap (.mulLeft (f i))) fun u v a b e => ?_) (q (S.comap (.mulLeft (g i))) fun u v a b e => ?_)
      · simpa [mul_assoc] using h _ _ (a.cons_cons i) (b.cons i) (by grind)
      · have : Commute (g i) (u.map f).prod := .list_prod_right _ _ (List.forall_mem_map.2 fun j m => c (n j (a.subset m)))
        simpa [this.left_comm] using h _ _ (a.cons i) (b.cons_cons i) (by grind)
  obtain ⟨⟨c, h⟩, d, k⟩ := And.intro h k
  exact ⟨c + d, fun l n => expand l n _ fun u v a b e => Val.mul_le (h u (n.sublist a)) (k v (n.sublist b)) (by rw [← e]; push_cast; linarith)⟩

theorem sum {κ : Type*} {f : κ → ℕ → Ser F} (h : ∀ k, Small ε (f k)) (c : ∀ k k', Pairwise fun i j => Commute (f k i) (f k' j)) (s : Finset κ) :
    Small ε fun i => ∑ k ∈ s, f k i := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, fun l _ => by cases l <;> simp⟩
  | cons k s _ q => simpa only [Finset.sum_cons] using (h k).add q fun i j n => .sum_left _ _ _ fun _ _ => c _ _ n

theorem mem_val {X : Ser F} {g : ℕ → Sym} (h : Small ε (g · • X)) (s : Pairwise (g · • X ⫫ g · • X)) : X ∈ Val ε := by
  by_contra x
  have k (l : List ℕ) (n : l.Nodup) : (l.map (g · • X)).prod ∉ Val (l.length * (⌈ε⌉ - 1) + 1) := by
    induction n with
    | nil => simp [mem_val_one]
    | @cons i l n _ q =>
      have a := List.prod_induction (l := l.map (g · • X)) (· ⫫ g i • X) (fun _ _ => .mul) .one (List.forall_mem_map.2 fun j m => s (n j m).symm)
      exact fun v => mul_notMem_val_of_le (n := ⌈ε⌉ - 1) a.symm (by simpa) q (Val.mono v (by simp; linarith))
  obtain ⟨c, h⟩ := h
  obtain ⟨n, l⟩ := exists_lt_nsmul (sub_pos.2 (Int.ceil_lt_add_one ε)) (c + 1)
  exact k (.range n) List.nodup_range (Val.mono (h _ List.nodup_range) (by simp at l ⊢; linarith))

end Small

def piece (Y : Cover R G) (p : Frame) (T : Set G) (x : Frame × R × R) : R := x.2.1 * Y p x.1 T * x.2.2

variable {Y : Cover R G} {p q : Frame} {B B' T T' : Set G} {x y : Frame × R × R}

@[simp] theorem smul_piece (g : Sym) : g • piece Y p T x = piece Y (g • p) T (g • x) := by simp [piece, ← Label.smul_apply]

theorem piece_apart (s : x ⫫ y) (t : p ⫫ q) (h : p ⫫ y) (k : q ⫫ x) : piece Y p T x ⫫ piece Y q T' y :=
  .of (.symm ((t.prod k.symm).symm.of₂ (h.prod s).symm (by simp +contextual))) (by simp +contextual)

theorem sum_piece (f : MeasureTheory.SimpleFunc G G) : ∑ γ ∈ f.range, piece Y p (f ⁻¹' {γ}) x = x.2.1 * x.2.2 := by
  simp only [piece, ← Finset.sum_mul, ← Finset.mul_sum, sum_cells, mul_one]

theorem commute_piece (s : x ⫫ y) (h : p ⫫ x) (k : p ⫫ y) : Commute (piece Y p T x) (piece Y p T' y) := by
  obtain ⟨a, L, X⟩ := x; obtain ⟨b, L', X'⟩ := y
  simp only [apart_prod, prod_apart] at s h k; casesm* _ ∧ _
  have := Y.isIso.commute_first Y.isIso (a := p) (b := a) (c := b) ‹_› ‹_› ‹_› T T'
  refine .mul_left (.mul_left ?_ (.mul_right (.mul_right ?_ this) ?_)) ?_ <;> exact Apart.commute (by dsimp only [piece]; apart)

theorem insert_piece {Y : Cover (Ser F) G} (P : Y.Poles D) (m : MeasurableSet B) (m' : MeasurableSet B') (n : MeasurableSet T) (n' : MeasurableSet T')
    (c : ∀ x ∈ T, ∀ z ∈ T', ∀ y, x * y * z⁻¹ ∈ B' → y ∈ B) {x y : Frame × Ser F × Ser F} (s : x ⫫ y) (h : p ⫫ (x, y)) (k : q ⫫ (p, x, y))
    (o : x.2.1 = 1 ∨ x.2.2 = 1) (o' : y.2.1 = 1 ∨ y.2.2 = 1) (v : x.2.1 * y.2.1 * Y x.1 y.1 B * (x.2.2 * y.2.2) ∈ Val N) :
    ∃ Z ∈ Val (N - 2 * D), Y p q B' * (piece Y p T x * piece Y q T' y) = Z * Y p q B' := by
  obtain ⟨a, L, X⟩ := x; obtain ⟨b, L', X'⟩ := y
  simp only [apart_prod, prod_apart, piece] at *; casesm* _ ∧ _
  have step {E M : Ser F} {N} (e : E ∈ Val (-D)) (c : Commute E M) (o : E ⫫ L * L' ∨ E ⫫ X * X') (v : L * L' * M * (X * X') ∈ Val N) :
      L * L' * (E * M) * (X * X') ∈ Val (N - D) := by
    generalize L * L' = L, X * X' = X at o v
    obtain o | o := o
    · simpa [mul_assoc, o.commute.left_comm] using Val.mul_le (c := N - D) e v
    · simpa [mul_assoc, o.commute.eq, c.eq] using Val.mul_le (c := N - D) v e
  have ta : Commute (Y p a T) (Y a b B) := (Y.comp ‹_› ‹_› ‹_›).commute ..
  have tb : Commute (Y q b T') (Y a b B) := Y.isIso.commute_second Y.isIso ‹_› ‹_› ‹_› ..
  refine ⟨_, Val.mono (step (P.val p a T) (.mul_right (Apart.commute (by apart)) ta) ?_ (step (P.val ..) tb ?_ v)) (by linarith), ?_⟩
  · refine o.imp ?_ ?_ <;> rintro rfl <;> apart
  · refine o'.imp ?_ ?_ <;> rintro rfl <;> apart
  have e : L * Y p a T * X * (L' * Y q b T' * X') = L * L' * (Y p a T * Y q b T') * (X * X') := by
    rw [(show X ⫫ L' * Y q b T' by apart).commute.mul_mul_mul_comm, (show Y p a T ⫫ L' by apart).commute.mul_mul_mul_comm]
  rw [e, ← mul_assoc, (show Y p q B' ⫫ L * L' by apart).commute.left_comm, insert_two Y m m' n n' ‹_› (by apart) (by apart) c, ← mul_assoc (L * L'),
    (show Y p q B' ⫫ X * X' by apart).commute.right_comm]

end GaussianFoundations.Laurent.Gauss
