import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {β : Type} {S : Set Site} {F : Finset β}
  {Y : K.Mod ι} {G : K.Mod κ} {V : K.Mod μ}

theorem Lies.of_product (n : frk G ≠ 0) (h : Apart G Y) (o : Lies S (G ⊡ Y)) : Lies S Y := by
  obtain ⟨A', g, y⟩ := h
  obtain ⟨A, _, a, g⟩ := exists_countable g
  obtain ⟨B, _, b, o⟩ := exists_countable o
  obtain ⟨T, t, d, y'⟩ := exists_lies_union (A ∪ B) Y
  obtain ⟨k, f, d'⟩ := exists_copy (a.union b) t t d
  have e := fixed o fun s m => f s (.inr m)
  have : Apart (move k G) (move k Y) := by sites
  rw [move_product] at e
  rw [fixed g fun s m => f s (.inl m)] at e this
  sites [of_copy y' f d' (((product_le_product_iff n).1 e.le).antisymm ((product_le_product_iff n).1 e.ge))]

theorem Apart.of_smul {I : K.Mod Unit} (n : frk I ≠ 0) (n' : frk Y ≠ 0) (h : Apart I Y) (a : Apart (I • Y) V) : Apart I V ∧ Apart Y V :=
  ⟨((apart_reindex _).1 (smul_eq_product' I Y ▸ a)).imp fun _ => .imp_left (Lies.of_product n' h.symm),
    ((apart_reindex _).1 (smul_eq_product I Y ▸ a)).imp fun _ => .imp_left (Lies.of_product n h)⟩

private theorem assoc (I J : K.Mod Unit) (Y : K.Mod ι) : (I * J) • Y = I • J • Y := by
  have e : span Y ⊓ (span I ⊓ span J).pow ι = span Y ⊓ (span J).pow ι ⊓ (span I).pow ι := by rw [pow_inf]; ac_rfl
  by_cases! n : frk I = 0 ∨ frk J = 0 ∨ frk Y = 0
  · simp only [frk_eq_zero_iff] at n
    obtain ⟨X, rfl⟩ | ⟨X, rfl⟩ | ⟨X, rfl⟩ := n <;>
      simpa only [sub_mul_eq, mul_sub_eq, sub_smul_eq, smul_sub_eq, span_smul, span_mul, span_sub, sub_eq_sub_iff_eq] using e
  obtain ⟨i, j, y⟩ := n
  by_cases h : Apart I J ∧ Apart I Y ∧ Apart J Y
  · exact mul_smul_of_apart h.1 h.2.1 h.2.2
  refine Eq.trans ?_ ((congrArg (sub ·) e).trans ?_)
  · by_cases a : Apart I J
    · rw [smul_of_not_apart (I := I * J) fun b => h ⟨a, a.of_smul i j b⟩, span_mul]
    · rw [mul_eq_smul, smul_of_not_apart a, sub_smul_eq, pow_unit, inf_comm (span J)]
  · by_cases a : Apart J Y
    · rw [smul_of_not_apart fun b => have c := a.of_smul j y b.symm; h ⟨c.1.symm, c.2.symm, a⟩, span_smul]
    · rw [smul_of_not_apart a, smul_sub_eq]

instance : CommMonoid (K.Mod Unit) where
  mul_assoc := assoc
  one_mul := by simp
  mul_one := by simp
  mul_comm := mul_comm

instance : MulAction (K.Mod Unit) (K.Mod ι) where
  one_smul := by simp
  mul_smul := assoc

variable {I J : β → K.Mod Unit} {A : β → K.Sub Unit} {t : β → ℝ}

theorem Lies.finsetProd (h : ∀ a ∈ F, Lies S (I a)) : Lies S (∏ a ∈ F, I a) := Finset.prod_induction I (Lies S ·) (fun _ _ => mul) (by simp) h
theorem Lies.misses_finsetProd {u} (h : ∀ a ∈ F, Misses u (I a)) : Misses u (∏ a ∈ F, I a) :=
  Finset.prod_induction I (Misses u) (fun _ _ => misses_mul) misses_one h
grind_pattern Lies.misses_finsetProd => Lies.Misses u (F.prod I)

macro_rules | `(tactic| sites) => `(tactic| sites using [usr Lies.misses_product, usr Lies.misses_smul, usr Lies.misses_mul, usr Lies.misses_one,
  usr Lies.misses_summands, usr Lies.summands, usr Lies.misses_finsetProd])

@[simp] theorem move_finsetProd (g) (F : Finset β) (I : β → K.Mod Unit) : move g (∏ a ∈ F, I a) = ∏ a ∈ F, move g (I a) := by
  induction F using Finset.cons_induction <;> simp [*]
@[simp] theorem span_finsetProd (F : Finset β) (I : β → K.Mod Unit) : span (∏ a ∈ F, I a) = F.inf fun a => span (I a) := by
  induction F using Finset.cons_induction <;> simp [*]
@[simp] theorem finsetProd_twist (F : Finset β) (t : β → ℝ) (I : β → K.Mod Unit) : ∏ a ∈ F, twist (t a) (I a) = twist (∑ a ∈ F, t a) (∏ a ∈ F, I a) := by
  induction F using Finset.cons_induction <;> simp [add_comm, *]
@[simp] theorem finsetProd_ball (F : Finset β) (t : β → ℝ) : ∏ a ∈ F, (ball (t a) : K.Mod Unit) = ball (∑ a ∈ F, t a) := by
  induction F using Finset.cons_induction <;> simp [add_comm, *]
@[simp] theorem ball_npow (t : ℝ) (n : ℕ) : (ball t : K.Mod Unit) ^ n = ball (n * t) := by
  simpa only [Finset.prod_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using finsetProd_ball (K := K) (.range n) fun _ => t

def Spaced (F : Finset β) (Y : β → K.Mod ι) : Prop := ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Apart (Y a) (Y b)

macro "spaced" : tactic => `(tactic| first
  | with_reducible assumption
  | (intro a ha b hb n; (try have := (by with_reducible assumption : Spaced _ _) a ha b hb n); beta_reduce at *; sites))

theorem Spaced.mono {Y : β → K.Mod ι} {F'} (h : Spaced F Y) (l : F' ⊆ F) : Spaced F' Y := fun a m b n => h a (l m) b (l n)

@[elab_as_elim] theorem Spaced.induction {Y : β → K.Mod ι} {p : Finset β → Prop} (F : Finset β) (h : Spaced F Y) (empty : p ∅)
    (cons : ∀ a E (n : a ∉ E), a ∈ F → E ⊆ F → (∀ b ∈ E, Apart (Y a) (Y b)) → p E → p (E.cons a n)) : p F := by
  suffices ∀ E ⊆ F, p E from this F le_rfl
  intro E
  induction E using Finset.cons_induction with
  | empty => exact fun _ => empty
  | cons a E n ih => rw [Finset.cons_subset]; exact fun ⟨m, l⟩ => cons a E n m l (fun b k => h a m b (l k) (by grind)) (ih l)

theorem fibreRank_finsetProd (h : Spaced F I := by spaced) : frk (∏ a ∈ F, I a) = ∏ a ∈ F, frk (I a) :=
  Spaced.induction F h (by simp) fun a E n _ _ _ ih => by rw [Finset.prod_cons, Finset.prod_cons, fibreRank_mul _ _, ih]

theorem finsetProd_lat (h : Spaced F fun a => sub (A a) := by spaced) : ∏ a ∈ F, lat (A a) = lat (F.inf A) :=
  Spaced.induction F h (by simp) fun a E n _ _ _ ih => by rw [Finset.prod_cons, Finset.inf_cons, ih, lat_mul_lat]

theorem finsetProd_mono (l : ∀ a ∈ F, I a ≤ J a) (h : Spaced F fun a => (I a).prod (J a) := by spaced) : ∏ a ∈ F, I a ≤ ∏ a ∈ F, J a :=
  Spaced.induction F h le_rfl fun a E n m _ _ ih => by simpa only [Finset.prod_cons] using mul_le_mul_of_apart (l a m) ih

protected theorem Within.finsetProd (w : ∀ a ∈ F, I a ≲ J a) (h : Spaced F fun a => (I a).prod (J a) := by spaced) : ∏ a ∈ F, I a ≲ ∏ a ∈ F, J a :=
  Spaced.induction F h .rfl fun a E n m _ _ ih => by simpa only [Finset.prod_cons] using (w a m).mul ih

theorem finsetProd_le_ball (l : ∀ a ∈ F, I a ≤ ball 0) (h : Spaced F I := by spaced) : ∏ a ∈ F, I a ≤ ball 0 := by simpa using finsetProd_mono l

theorem finsetProd_le_lat (l : ∀ a ∈ F, I a ≤ lat (A a)) (h : Spaced F I := by spaced) : ∏ a ∈ F, I a ≤ lat (F.inf A) := by
  simp only [le_lat_iff, span_finsetProd] at l ⊢
  exact ⟨Finset.inf_mono_fun fun a m => (l a m).1, finsetProd_le_ball fun a m => (l a m).2⟩

theorem fib_finsetProd (l : ∀ a ∈ F, I a ≤ ball 0) (h : Spaced F I := by spaced) : fib (∏ a ∈ F, I a) = F.inf fun a => fib (I a) :=
  Spaced.induction F h (by simp) fun a E n m e _ ih => by
    rw [Finset.prod_cons, Finset.inf_cons, fib_mul (l a m) (finsetProd_le_ball (fun b k => l b (e k)) (h.mono e)), ih]

theorem inf_le_lead_finsetProd (t : β → ℝ) (h : Spaced F I := by spaced) : (F.inf fun a => lead (t a) (I a)) ≤ lead (∑ a ∈ F, t a) (∏ a ∈ F, I a) :=
  Spaced.induction F h (by simp) fun a E n _ _ _ ih => by grw [Finset.prod_cons, Finset.inf_cons, Finset.sum_cons, ih, inf_le_lead_mul _ _]

theorem finsetProd_sup_sub (h : Spaced F fun a => (I a).prod (sub (A a)) := by spaced) :
    ∏ a ∈ F, (I a ⊔ sub (A a)) = ((∏ a ∈ F, I a) ⊔ sub (F.sup A)) ⊓ sub (F.inf fun a => span (I a) ⊔ A a) := by
  refine Spaced.induction F h (by simp) fun a E n _ _ _ ih => ?_
  have := congrArg (span ·) ih
  simp only [span_finsetProd, Hom.map_inf, Hom.map_sup, span_sub, right_eq_inf] at this
  rw [Finset.prod_cons, Finset.prod_cons, Finset.inf_cons, Finset.sup_cons, ih, mul_inf_sub, sup_sub_mul_sup_sub, inf_assoc, ← Hom.map_inf, inf_assoc,
    span_finsetProd, inf_of_le_right this]

example {g : ℕ → Equiv.Perm Site} {T} (_ : Copies S T g) {I : K.Mod Unit} (_ : Lies T I) (n) : frk (∏ a ∈ .range n, move (g a) I) = frk I ^ n := by
  rw [fibreRank_finsetProd]; simp

end RankTwoForms.ValuedField
