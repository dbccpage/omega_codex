import Gln.GaussianModel.SteinbergRankThree.Adic.SaturatedComplete
import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.HahnBanach

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Matrix

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {α β : Type}

include σ in
private theorem exists_root [Countable α] [Countable β] (F : α → (β → Bop K) → Bop K)
    (a : ∀ j, F j ∈ Submodule.span (Bop K) (insert 1 (.range fun b (x : β → Bop K) => x b)))
    (h : ∀ E : Finset α, ∃ x : β → Bop K, (∀ b, ‖x b‖ ≤ 1) ∧ ∀ j ∈ E, F j x = 0) : ∃ x : β → Bop K, (∀ b, ‖x b‖ ≤ 1) ∧ ∀ j, F j x = 0 := by
  classical
  simp only [Submodule.mem_span_insert, Finsupp.mem_span_range_iff_exists_finsupp, exists_exists_eq_and] at a
  choose b c a using a
  have e (u j x) : ∑ n ∈ (c j).support, u * c j n * x n + u * b j = u * F j x := by simp [a, Finsupp.sum, mul_add, Finset.mul_sum, mul_assoc, add_comm]
  obtain ⟨x, l, k⟩ := Bop.exists_solution (α := α × ℤ) (fun j => (c j.1).support) (fun j n => (Bop.power K j.2).1 * c j.1 n) (fun j => (Bop.power K j.2).1 * b j.1)
    fun E => (h (E.image (·.1))).imp fun x h => ⟨h.1, fun j m => by simp [e, h.2 _ (E.mem_image_of_mem _ m)]⟩
  refine ⟨x, l, fun j => eq_zero_of_forall_rpow fun t => ?_⟩
  obtain ⟨S, -, o⟩ := (F j x).exists_on
  have := k (j, ⌊t⌋)
  rw [e, (Bop.on_power ∅ _).norm_mul o (by simp), Bop.norm_power, Real.rpow_neg ell_pos_real.le, inv_mul_le_one₀ (Real.rpow_pos_of_pos ell_pos_real _)] at this
  exact this.trans (Real.rpow_le_rpow_of_exponent_le one_lt_ell_real.le (Int.floor_le t))

variable {ι : σ → Type} [∀ i, Fintype (ι i)] {R : Chart ι} {Λ Λ' : ∀ i, Set (α → ι i → Cl)} {A D : Set α} {v w : α → Bop K}

def SpannedOn (R : Chart ι) (A : Set α) (Λ : ∀ i, Set (α → ι i → Cl)) (v : α → Bop K) : Prop :=
  Spanned R (fun i => (· ∘ Subtype.val) '' Λ i) fun a : A => v a

def OrdinaryOn (A : Set α) (Λ : ∀ i, Set (α → ι i → Cl)) : Prop :=
  ∀ a ∈ A, ∃ (𝕜 : Coef) (C : ℝ), ∀ᶠ i in σ.𝒰, ∀ v ∈ Λ i, ∀ u, v a u ∈ 𝕜 ∧ ‖v a u‖ ≤ Real.exp (C * σ.N i)

namespace SpannedOn

theorem mono (h : SpannedOn R A Λ v) (s : D ⊆ A) (l : ∀ i, Λ i ⊆ Λ' i) : SpannedOn R D Λ' v :=
  Spanned.comp h (Set.inclusion s) (.of_forall fun i => Set.forall_mem_image.2 fun v m => ⟨v, l i m, rfl⟩)

theorem spanned (h : ∀ A : Finset α, SpannedOn R A Λ v) : Spanned R Λ v := fun A q o l => by
  simp only [← A.sum_attach] at l ⊢
  exact h A A.attach (q ·) (fun a _ => o a a.2) (l.mono fun _ l => Set.forall_mem_image.2 l)

variable [∀ i, DecidableEq (ι i)] (o : ordOp K R (fun _ => 1) = 1)

include o

theorem extend (h : SpannedOn R D Λ w) (f : A.Finite) (b : OrdinaryOn A Λ) : ∃ v, D.EqOn v w ∧ SpannedOn R A Λ v := by
  classical
  have := f.to_subtype
  obtain ⟨n, y, s, k⟩ := Spanned.exists_generators (α := A) (Λ := fun i => (· ∘ Subtype.val) '' Λ i) o (fun a => by simpa using b a a.2)
    (Subtype.val : {a : A // a.1 ∈ D} → A)
  obtain ⟨x, l, e⟩ := k (w ·.1.1) (Spanned.comp h (fun a : {a : A // a.1 ∈ D} => (⟨a.1.1, a.2⟩ : D))
    (.of_forall fun i => Set.forall_mem_image.2 fun v m => ⟨_, ⟨v, m, rfl⟩, rfl⟩))
  refine ⟨fun a => if m : a ∈ A then ∑ j, y j ⟨a, m⟩ * x j else w a, fun a d => dite_eq_right_iff.2 fun m => (e ⟨⟨a, m⟩, d⟩).symm, ?_⟩
  simpa [SpannedOn] using Spanned.sum (F := .univ) fun j _ => (s j).mul_right (l j)

theorem compact [Countable α] [Countable β] (c : β → Bop K) (A : β → Set α) (Λ : β → ∀ i, Set (α → ι i → Cl)) (f : ∀ j, (A j).Finite)
    (b : ∀ j, OrdinaryOn (A j) (Λ j)) (e : ∀ a, ∃ j, a ∈ A j ∧ c j = 1)
    (h : ∀ E : Finset β, ∃ v, D.EqOn v w ∧ ∀ j ∈ E, SpannedOn R (A j) (Λ j) fun a => c j * v a) :
    ∃ v, D.EqOn v w ∧ ∀ j, SpannedOn R (A j) (Λ j) fun a => c j * v a := by
  classical
  have (j : β) := (f j).to_subtype
  choose n y s k using fun j => Spanned.exists_generators (α := A j) (Λ := fun i => (· ∘ Subtype.val) '' Λ j i) o (fun a => by simpa using b j a a.2) id
  choose J m e using e
  let V (j) (a : A j) (x : (Σ j, Fin (n j)) → Bop K) := ∑ u, y j u a * x ⟨j, u⟩
  let v (x a) := V (J a) ⟨a, m a⟩ x
  let M := Submodule.span (Bop K) (insert 1 (.range fun b (x : (Σ j, Fin (n j)) → Bop K) => x b))
  have hV (j a) : V j a ∈ M := by
    convert M.sum_mem (t := .univ) fun u _ => M.smul_mem (y j u a) (Submodule.subset_span (.inr ⟨⟨j, u⟩, rfl⟩)); ext1; simp [V]
  obtain ⟨x, l, r⟩ := exists_root (α := D ⊕ Σ j, A j) (Sum.elim (fun a x => v x a - w a * 1) fun p x => c p.1 * v x p.2 - V p.1 p.2 x)
    (Sum.rec (fun a => M.sub_mem (hV _ _) (M.smul_mem (w a) (Submodule.subset_span (.inl rfl)))) fun p => M.sub_mem (M.smul_mem (c p.1) (hV _ _)) (hV _ _))
    fun E => by
      obtain ⟨u, d, h⟩ := h (E.biUnion (Sum.elim (fun a => {J a}) fun p => {J p.2, p.1}))
      have (j : β) : ∃ x : Fin (n j) → Bop K, (∀ u, ‖x u‖ ≤ 1) ∧ ((SpannedOn R (A j) (Λ j) fun a => c j * u a) → ∀ a, ∑ r, y j r a * x r = c j * u a) := by
        by_cases h : SpannedOn R (A j) (Λ j) fun a => c j * u a
        · exact (k j (fun a => c j * u a) (by simpa [SpannedOn] using h)).imp fun _ h => ⟨h.1, fun _ a => (h.2 a).symm⟩
        · exact ⟨0, by simp [h]⟩
      choose x l r using this
      refine ⟨fun p => x p.1 p.2, fun _ => l .., fun p m => ?_⟩
      have r (j k) := r j (h j (Finset.mem_biUnion.2 ⟨p, m, k⟩))
      obtain a | ⟨j, a⟩ := p
      · simp [v, V, r (J a) (by simp), e, d a.2]
      · simp [v, V, r (J a) (by simp), r j (by simp), e]
  refine ⟨v x, fun a m => by simpa [sub_eq_zero] using r (.inl ⟨a, m⟩), fun j => ?_⟩
  unfold SpannedOn; convert Spanned.sum (F := .univ) fun u _ => (s j u).mul_right (l ⟨j, u⟩) using 2 with a
  exact sub_eq_zero.1 (r (.inr ⟨j, a⟩))

end SpannedOn

end SteinbergRankThree.Lam
