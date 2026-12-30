import Gln.GaussianModel.MaassForms.HardSubspace.Letters

namespace Maass.HardSubspace₂.Letters
open scoped ENNReal
open Set
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {T S : Letters ι} {g w w' : Matrix ι ι ℤ} {l m : ℕ}

theorem Word.of (h : (g, l) ∈ T) : T.Word g l := by simpa using Word.mul h .one

theorem Word.append (h : T.Word w l) (h' : T.Word w' m) : T.Word (w * w') (l + m) := by
  induction h with
  | one => simpa
  | mul a _ b => rw [mul_assoc, add_assoc]; exact b.mul a

theorem Word.map (f : Matrix ι ι ℤ →* Matrix κ κ ℤ) {T' : Letters κ} (k : ∀ p ∈ T, T'.Word (f p.1) p.2) (h : T.Word w l) : T'.Word (f w) l := by
  induction h with
  | one => simpa using .one
  | mul a _ b => rw [map_mul]; exact (k _ a).append b

theorem Word.mono (h : T.Word w l) (s : T ⊆ S) : S.Word w l := h.map (.id _) fun _ m => .of (s m)

theorem Spans.mono (h : T.Spans) (s : T ⊆ S) : S.Spans := fun i j => (h i j).imp fun _ k => k.mono s

noncomputable def weight {α : Type} (S : Set (α × ℕ)) : ℝ≥0∞ := ∑' p : S, 2⁻¹ ^ p.1.2

section
variable {α β : Type} {A B : Set (α × ℕ)}

theorem weight_mono (h : A ⊆ B) : weight A ≤ weight B := ENNReal.tsum_mono_subtype (fun p : α × ℕ => 2⁻¹ ^ p.2) h

theorem weight_union (A B : Set (α × ℕ)) : weight (A ∪ B) ≤ weight A + weight B := ENNReal.tsum_union_le (fun p : α × ℕ => 2⁻¹ ^ p.2) A B

theorem weight_iUnion (A : β → Set (α × ℕ)) : weight (⋃ b, A b) ≤ ∑' b, weight (A b) := ENNReal.tsum_iUnion_le_tsum (fun p : α × ℕ => 2⁻¹ ^ p.2) A

theorem weight_range (f : β → α × ℕ) : weight (range f) ≤ ∑' b, 2⁻¹ ^ (f b).2 :=
  ENNReal.tsum_le_tsum_comp_of_surjective rangeFactorization_surjective fun p : range f => 2⁻¹ ^ p.1.2

theorem weight_image (f : α → β) (A : Set (α × ℕ)) : weight (Prod.map f id '' A) ≤ weight A := by
  rw [image_eq_range]; exact weight_range _

theorem weight_seq (f : ℕ → α) (n : ℕ) : weight (range fun i => (f i, i + (n + 1))) ≤ 2⁻¹ ^ n := (weight_range _).trans <| by
  simp only [pow_add _ _ (n + 1), ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  rw [pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

def times [Mul α] (A B : Set (α × ℕ)) : Set (α × ℕ) := image2 (fun a b => (a.1 * b.1, a.2 + b.2)) A B

theorem weight_times [Mul α] (A B : Set (α × ℕ)) : weight (times A B) ≤ weight A * weight B := by
  refine (weight_mono ?_).trans ((weight_range fun p : A × B => (p.1.1.1 * p.2.1.1, p.1.1.2 + p.2.1.2)).trans_eq ?_)
  · rintro _ ⟨a, x, b, y, rfl⟩; exact ⟨(⟨a, x⟩, ⟨b, y⟩), rfl⟩
  · simp only [ENNReal.tsum_prod', pow_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, weight]
end

def words (T : Letters ι) : Letters ι := {w | T.Word w.1 w.2}

theorem mass_eq : T.mass = weight T.words := rfl

theorem mass_mono (h : T ⊆ S) : T.mass ≤ S.mass := weight_mono fun _ k => Word.mono k h

theorem mass_empty : (∅ : Letters ι).mass ≤ 1 := by
  refine (weight_mono (B := {(1, 0)}) ?_).trans (by simp [weight])
  rintro ⟨w, l⟩ (_ | ⟨⟨⟩⟩); rfl

def map (f : Matrix ι ι ℤ →* Matrix κ κ ℤ) (T : Letters ι) : Letters κ := Prod.map f id '' T

theorem mass_map (f : Matrix ι ι ℤ →* Matrix κ κ ℤ) (T : Letters ι) : (T.map f).mass ≤ T.mass := by
  refine (weight_mono ?_).trans (weight_image f T.words)
  rintro ⟨w, l⟩ (h : Word _ w l)
  induction h with
  | one => exact ⟨(1, 0), Word.one, by simp⟩
  | mul a _ b =>
    obtain ⟨a, x, ⟨⟩⟩ := a; obtain ⟨b, y, ⟨⟩⟩ := b
    exact ⟨(a.1 * b.1, a.2 + b.2), Word.mul x y, by simp⟩

theorem mass_union (h : T.mass * weight S ≤ 2⁻¹) : (T ∪ S).mass ≤ 2 * T.mass := by
  let A (n : ℕ) : Letters ι := (times (times T.words S))^[n] T.words
  have succ n : A (n + 1) = times (times T.words S) (A n) := Function.iterate_succ_apply' ..
  have le n : weight (A n) ≤ 2⁻¹ ^ n * T.mass := by
    induction n with
    | zero => simp [A, mass_eq]
    | succ n k => grw [succ, weight_times, weight_times, ← mass_eq, h, k, pow_succ', mul_assoc]
  refine (weight_mono ?_).trans ((weight_iUnion A).trans ((ENNReal.tsum_le_tsum le).trans ?_))
  · rintro ⟨w, l⟩ (h : Word _ w l)
    rw [mem_iUnion]
    induction h with
    | one => exact ⟨0, Word.one⟩
    | @mul g w l m a _ b =>
      obtain ⟨n, b⟩ := b
      rcases a with a | a
      · rcases n with _ | n
        · exact ⟨0, Word.mul a b⟩
        · refine ⟨n + 1, ?_⟩
          rw [succ] at b ⊢
          obtain ⟨_, ⟨u, x, s, y, rfl⟩, r, z, ⟨⟩⟩ := b
          exact ⟨_, ⟨(g * u.1, l + u.2), Word.mul a x, s, y, rfl⟩, r, z, by simp [mul_assoc, add_assoc]⟩
      · exact ⟨n + 1, succ n ▸ ⟨_, ⟨(1, 0), Word.one, _, a, rfl⟩, _, b, by simp⟩⟩
  · simp [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]

theorem mass_le_two (h : weight S ≤ 2⁻¹) : S.mass ≤ 2 := by
  have := mass_union (T := ∅) (S := S) (by grw [mass_empty, h, one_mul])
  grw [mass_empty] at this; simpa using this

theorem mass_union_le {Z n : ℕ} (h : T.mass ≤ Z) (s : weight S ≤ 2⁻¹ ^ (n + 1)) (l : Z ≤ 2 ^ n) : (T ∪ S).mass ≤ (2 * Z : ℕ) := by
  have : T.mass ≤ 2 ^ n := h.trans (mod_cast l)
  grw [mass_union, h, Nat.cast_mul, Nat.cast_ofNat]
  grw [this, s, pow_succ, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow, one_mul]

theorem weight_finite {α β : Type} [Fintype β] (f : β → α) (n : ℕ) : weight (range fun b => (f b, Fintype.card β + n)) ≤ 2⁻¹ ^ n := by
  have : (Fintype.card β : ℝ≥0∞) ≤ 2 ^ Fintype.card β := mod_cast Nat.lt_two_pow_self.le
  refine (weight_range _).trans ?_
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  grw [this, pow_add, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow, one_mul]

theorem exists_spans {Z : ℕ} (h : T.mass ≤ Z) : ∃ T' ⊇ T, T'.Spans ∧ T'.mass ≤ (2 * Z : ℕ) :=
  have := mass_union_le h (weight_finite (fun p : ι × ι => Matrix.single p.1 p.2 1) _) Nat.lt_two_pow_self.le
  ⟨T ∪ range fun p : ι × ι => (.single p.1 p.2 1, _), subset_union_left, fun i j => ⟨_, .of (.inr ⟨(i, j), rfl⟩)⟩, this⟩

theorem Word.commute (h : T.Word w l) (c : ∀ p ∈ T, Commute g p.1) : Commute g w := by
  induction h with
  | one => simp
  | mul a _ b => exact (c _ a).mul_right b

theorem mass_union_of_commute (c : ∀ p ∈ S, ∀ q ∈ T, Commute p.1 q.1) : (T ∪ S).mass ≤ T.mass * S.mass := by
  refine (weight_mono ?_).trans (weight_times T.words S.words)
  rintro ⟨w, l⟩ (h : Word _ w l)
  induction h with
  | one => exact ⟨(1, 0), Word.one, (1, 0), Word.one, by simp⟩
  | @mul g w l m a _ b =>
    obtain ⟨u, x, v, y, ⟨⟩⟩ := b
    rcases a with a | a
    · exact ⟨(g * u.1, l + u.2), Word.mul a x, v, y, by simp [mul_assoc, add_assoc]⟩
    · exact ⟨u, x, (g * v.1, l + v.2), Word.mul a y, by simp [(Word.commute x (c _ a)).left_comm, add_left_comm]⟩

section
variable {σ : Type} [Fintype σ] [DecidableEq σ]

@[simps] def tensor : (σ → Matrix ι ι ℤ) →* Matrix (σ → ι) (σ → ι) ℤ where
  toFun a := .of fun x y => ∏ s, a s (x s) (y s)
  map_one' := by ext; simp [Matrix.one_apply, Finset.prod_boole, funext_iff]
  map_mul' a b := by ext; simp [Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem onSite_eq (s : σ) (g : Matrix ι ι ℤ) : onSite s g = tensor (Pi.mulSingle s g) := by
  ext x y
  rw [tensor_apply, Matrix.of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s),
    Finset.prod_congr rfl fun t h => by rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase h), Matrix.one_apply]]
  simp [onSite, Finset.prod_boole]

@[simps] def siteHom (s : σ) : Matrix ι ι ℤ →* Matrix (σ → ι) (σ → ι) ℤ where
  toFun := onSite s
  map_one' := by rw [onSite_eq, Pi.mulSingle_one, map_one]
  map_mul' a b := by simp only [onSite_eq, Pi.mulSingle_mul, map_mul]

theorem onSite_commute {s t : σ} (h : s ≠ t) (a b : Matrix ι ι ℤ) : Commute (onSite s a) (onSite t b) := by
  rw [onSite_eq, onSite_eq]; exact (Pi.mulSingle_commute (f := fun _ => Matrix ι ι ℤ) h a b).map _
end

theorem mass_power (T : Letters ι) (N : ℕ) : (T.power N).mass ≤ T.mass ^ N := by
  have (I : Finset (Fin N)) : mass (⋃ s ∈ I, T.map (siteHom s)) ≤ T.mass ^ I.card := by
    induction I using Finset.induction with
    | empty => simpa using mass_empty
    | insert s I n h =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem n, pow_succ']
      refine (mass_union_of_commute ?_).trans (mul_le_mul' (mass_map ..) h)
      simp only [mem_iUnion]
      rintro _ ⟨t, m, p, -, rfl⟩ _ ⟨q, -, rfl⟩
      exact onSite_commute (ne_of_mem_of_not_mem m n) ..
  refine (mass_mono ?_).trans (by simpa using this .univ)
  rintro p ⟨s, g, m, e⟩
  exact mem_iUnion.2 ⟨s, _, m, Prod.ext e.symm rfl⟩

theorem Word.onSite {N : ℕ} (h : T.Word w l) (s : Fin N) : (T.power N).Word (onSite s w) l :=
  h.map (siteHom s) fun p m => .of ⟨s, p.1, m, rfl⟩

theorem Spans.power (h : T.Spans) (N : ℕ) : (T.power N).Spans := fun x y => by
  have (I : Finset (Fin N)) : ∃ l, (T.power N).Word (tensor (I.piecewise (fun s => .single (x s) (y s) 1) 1)) l := by
    induction I using Finset.induction with
    | empty => exact ⟨0, by rw [Finset.piecewise_empty, map_one]; exact .one⟩
    | insert s I n k =>
      obtain ⟨l, k⟩ := k; obtain ⟨m, h⟩ := h (x s) (y s)
      refine ⟨m + l, ?_⟩
      convert (h.onSite s).append k
      rw [onSite_eq, ← map_mul]; congr 1; funext t
      by_cases e : t = s <;> simp [Finset.piecewise, e, n]
  convert this .univ using 3
  ext u v; simp [Matrix.single_apply, Finset.prod_boole, funext_iff, forall_and]

end Maass.HardSubspace₂.Letters
