import Mathlib

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.U.GenericTupleIndependence
open MvPolynomial Function

variable {A κ A' κ' : Type} {j : ℕ}

def FormsOverSet (θ : A → κ → ℂ) (K : Set ℂ) : Set (A → ℂ) :=
  {f | ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧ f = fun τ => eval (θ τ) P}

def cl (X : Set A) (θ : A → κ → ℂ) (Y : Set A) : Set A := {τ ∈ X | ∀ f ∈ FormsOverSet θ Set.univ, (∀ y ∈ Y, f y = 0) → f τ = 0}

theorem FormsOverSet.univ {θ : A → κ → ℂ} {K : Set ℂ} {f : A → ℂ} (h : f ∈ FormsOverSet θ K) : f ∈ FormsOverSet θ Set.univ :=
  let ⟨k, P, a, _, b⟩ := h
  ⟨k, P, a, fun _ => trivial, b⟩

theorem FormsOverSet.countable [Finite κ] (θ : A → κ → ℂ) (K : Subfield ℂ) [Countable K] : (FormsOverSet θ K).Countable := by
  have : Countable (MvPolynomial κ K) := Cardinal.mk_le_aleph0_iff.1 (cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  refine (Set.countable_range fun (P : MvPolynomial κ K) τ => eval (θ τ) (map K.subtype P)).mono ?_
  rintro _ ⟨k, P, -, a, rfl⟩
  obtain ⟨Q, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := K.subtype) (x := P)).2 fun c hc => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
    exact ⟨⟨_, a m⟩, rfl⟩
  exact ⟨Q, rfl⟩

theorem scale {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (fun i => s * x i) P = s ^ k * eval x P := by
  simp only [eval_eq, Finset.mul_sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  exact Finset.sum_congr rfl fun d hd => by rw [← h.degree_eq_sum_deg_support hd, mul_left_comm]

variable {X : Set A} {θ : A → κ → ℂ} {X' : Set A'} {θ' : A' → κ' → ℂ} {Sub : Set A → Prop} {dm : Set A → ℕ}
  {Sub' : Set A' → Prop} {dm' : Set A' → ℕ} {β : (Fin j → A) → A'} {π : κ' → Fin j → κ} {W : Fin j → Set A}

variable (X θ) in
def IsFormInEachSlot (f : (Fin j → A) → ℂ) : Prop :=
  ∀ τ : Fin j → A, (∀ i, τ i ∈ X) → ∀ i, ∃ h ∈ FormsOverSet θ Set.univ, ∀ σ ∈ X, f (update τ i σ) = h σ

variable (X θ X' θ' Sub dm Sub' dm' β π) in
structure Hy : Prop where
  gen : ∀ W (K : Set ℂ), Sub W → K.Countable → ∃ p ∈ W, ∀ τ ∈ W, ∀ f ∈ FormsOverSet θ K, f p = 0 → f τ = 0
  sub : ∀ W, Sub W → W.Nonempty ∧ ∃ T ⊆ FormsOverSet θ Set.univ, W = {τ ∈ X | ∀ f ∈ T, f τ = 0}
  drop : ∀ W d, Sub W → dm W = d + 1 → ∃ Y, Sub Y ∧ Y ⊂ W ∧ d ≤ dm Y
  ne : ∀ τ ∈ X, θ τ ≠ 0
  irr : ∀ Y ⊆ X', Y.Nonempty → (∀ f ∈ FormsOverSet θ' Set.univ, ∀ f' ∈ FormsOverSet θ' Set.univ, (∀ τ ∈ Y, f τ * f' τ = 0) →
    (∀ τ ∈ Y, f τ = 0) ∨ ∀ τ ∈ Y, f' τ = 0) → Sub' (cl X' θ' Y)
  lt : ∀ W W', Sub' W → Sub' W' → W ⊂ W' → dm' W < dm' W'
  blk : ∀ τ : Fin j → A, (∀ i, τ i ∈ X) → β τ ∈ X' ∧ ∀ c, θ' (β τ) c = ∏ i, θ (τ i) (π c i)
  onto : π.Surjective

theorem upd {τ : Fin j → A} (h : ∀ i, τ i ∈ W i) {i : Fin j} {σ : A} (h' : σ ∈ W i) : ∀ l, update τ i σ l ∈ W l :=
  (forall_update_iff τ fun l a => a ∈ W l).2 ⟨h', fun l _ => h l⟩

variable [Finite κ] (H : Hy X θ X' θ' Sub dm Sub' dm' β π)
include H

theorem Hy.le {W : Set A} (h : Sub W) : W ⊆ X := by
  obtain ⟨-, T, -, rfl⟩ := H.sub W h
  exact Set.sep_subset _ _

theorem Hy.sl {f : A' → ℂ} (h : f ∈ FormsOverSet θ' Set.univ) : IsFormInEachSlot X θ (f ∘ β) := fun τ hτ i => by
  obtain ⟨k, P, a, -, rfl⟩ := h
  refine ⟨_, ⟨_, _, a.aeval (fun c => C (∏ l ∈ Finset.univ.erase i, θ (τ l) (π c l)) * .X (π c i))
    fun c => isHomogeneous_C_mul_X _ _, fun _ => trivial, rfl⟩, fun σ hσ => ?_⟩
  simp only [comp, ← coe_aeval_eq_eval, RingHom.coe_coe, comp_aeval_apply]
  refine congrArg (aeval · P) (_root_.funext fun c => ?_)
  rw [(H.blk _ (upd (W := fun _ => X) hτ hσ)).2, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self,
    Finset.prod_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)], map_mul, aeval_C, aeval_X]
  rfl

theorem Hy.multi (hW : ∀ i, Sub (W i)) {F : Set ((Fin j → A) → ℂ)} (h1 : F.Countable) (h2 : ∀ f ∈ F, IsFormInEachSlot X θ f) :
    ∃ p : Fin j → A, (∀ i, p i ∈ W i) ∧ ∀ f ∈ F, f p = 0 → ∀ τ, (∀ i, τ i ∈ W i) → f τ = 0 := by
  have := (h1.mono (Set.sep_subset F fun f => ∃ τ, (∀ i, τ i ∈ W i) ∧ f τ ≠ 0)).to_subtype
  have key : ∀ s : Finset (Fin j), ∃ p : Fin j → A, (∀ i, p i ∈ W i) ∧ ∀ f : {f ∈ F | ∃ τ, (∀ i, τ i ∈ W i) ∧ f τ ≠ 0},
      ∃ τ, (∀ i, τ i ∈ W i) ∧ f.1 τ ≠ 0 ∧ ∀ i ∈ s, τ i = p i := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, fun i => (H.sub _ (hW i)).1.some_mem, fun f => f.2.2.imp fun τ a => ⟨a.1, a.2, by simp⟩⟩
    | insert i s _ ih =>
      obtain ⟨p, p1, p2⟩ := ih
      choose τ t1 t2 t3 using p2
      choose h a1 a2 using fun f => h2 f.1 f.2.1 (τ f) (fun l => H.le (hW l) (t1 f l)) i
      choose k P b1 _ b2 using a1
      obtain ⟨q, q1, q2⟩ := H.gen _ _ (hW i) (Set.countable_iUnion fun f => Set.countable_range (P f).coeff)
      refine ⟨_, upd p1 q1, fun f => ⟨_, upd (t1 f) q1, fun e => t2 f ?_, fun l hl => ?_⟩⟩
      · rw [← update_eq_self i (τ f), a2 f _ (H.le (hW i) (t1 f i))]
        exact q2 _ (t1 f i) _ ⟨_, _, b1 f, fun m => Set.mem_iUnion.2 ⟨f, m, rfl⟩, b2 f⟩
          ((a2 f _ (H.le (hW i) q1)).symm.trans e)
      · by_cases e : l = i
        · rw [e, update_self, update_self]
        · rw [update_of_ne e, update_of_ne e, t3 f l ((Finset.mem_insert.1 hl).resolve_left e)]
  obtain ⟨p, p1, p2⟩ := key Finset.univ
  refine ⟨p, p1, fun f hf e τ hτ => by_contra fun c => ?_⟩
  obtain ⟨σ, -, a, b⟩ := p2 ⟨f, hf, τ, hτ, c⟩
  exact a ((_root_.funext fun i => b i (Finset.mem_univ i) : σ = p) ▸ e)

theorem Hy.prod (hW : ∀ i, Sub (W i)) : Sub' (cl X' θ' (β '' {τ | ∀ i, τ i ∈ W i})) := by
  refine H.irr _ (by rintro _ ⟨τ, h, rfl⟩; exact (H.blk τ fun i => H.le (hW i) (h i)).1)
    ⟨_, _, fun i => (H.sub _ (hW i)).1.some_mem, rfl⟩ fun f a f' b c => ?_
  obtain ⟨p, p1, p2⟩ := H.multi hW ((Set.countable_singleton (f' ∘ β)).insert (f ∘ β)) (by
    rintro _ (rfl | rfl); exacts [H.sl a, H.sl b])
  exact (mul_eq_zero.1 (c _ ⟨p, p1, rfl⟩)).imp (fun e => Set.forall_mem_image.2 (p2 _ (.inl rfl) e))
    fun e => Set.forall_mem_image.2 (p2 _ (.inr rfl) e)

theorem Hy.dim (n : ℕ) : ∀ W : Fin j → Set A, (∀ i, Sub (W i)) → n ≤ ∑ i, dm (W i) →
    n ≤ dm' (cl X' θ' (β '' {τ | ∀ i, τ i ∈ W i})) := by
  induction n with
  | zero => exact fun _ _ _ => Nat.zero_le _
  | succ n ih =>
    intro W hW hn
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_zero_of_lt hn)
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hi
    obtain ⟨Y, y1, y2, y3⟩ := H.drop _ d (hW i) hd
    have h1 : ∀ l, Sub (update W i Y l) := (forall_update_iff W fun _ a => Sub a).2 ⟨y1, fun l _ => hW l⟩
    have h2 : ∀ l, update W i Y l ⊆ W l := (forall_update_iff W fun l a => a ⊆ W l).2 ⟨y2.1, fun l _ => subset_rfl⟩
    refine (ih _ h1 ?_).trans_lt (H.lt _ _ (H.prod h1) (H.prod hW) ⟨fun τ a => ⟨a.1, fun f b c => a.2 f b fun y hy =>
      c y (hy.imp fun σ e => ⟨fun l => h2 l (e.1 l), e.2⟩)⟩, fun e => y2.2 fun σ hσ => ?_⟩)
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hn ⊢
      rw [update_self, Finset.sum_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)]]
      omega
    obtain ⟨-, T, t1, rfl⟩ := H.sub Y y1
    refine ⟨H.le (hW i) hσ, fun f hf => ?_⟩
    obtain ⟨k, P, a, -, rfl⟩ := t1 hf
    obtain ⟨τ, t2, rfl⟩ : ∃ τ : Fin j → A, (∀ l, τ l ∈ W l) ∧ τ i = σ :=
      ⟨_, upd (fun l => (H.sub _ (hW l)).1.some_mem) hσ, update_self ..⟩
    choose c hc using fun l => ne_iff.1 (H.ne _ (H.le (hW l) (t2 l)))
    choose u hu using fun b => H.onto (update c i b)
    have h3 : ∀ ρ : Fin j → A, (∀ l, ρ l ∈ W l) → eval (θ' (β ρ)) (rename u P) =
        (∏ l ∈ Finset.univ.erase i, θ (ρ l) (c l)) ^ k * eval (θ (ρ i)) P := fun ρ hρ => by
      rw [eval_rename, ← scale a]
      refine congrArg (eval · P) (_root_.funext fun b => ?_)
      rw [comp, (H.blk _ fun l => H.le (hW l) (hρ l)).2, hu, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
        update_self, Finset.prod_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)]]
    refine (mul_eq_zero.1 ((h3 τ t2).symm.trans ((e ⟨(H.blk τ fun l => H.le (hW l) (t2 l)).1, fun f _ b =>
      b _ ⟨τ, t2, rfl⟩⟩).2 _ ⟨k, _, a.rename_isHomogeneous, fun _ => trivial, rfl⟩ ?_))).resolve_left
        (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hc l))
    rintro _ ⟨ρ, r, rfl⟩
    have r' := r i
    rw [update_self] at r'
    exact (h3 ρ fun l => h2 l (r l)).trans (mul_eq_zero_of_right _ (r'.2 _ hf))

theorem Hy.main [Finite κ'] (hW : ∀ i, Sub (W i)) (K : Subfield ℂ) [Countable K] : ∃ p : Fin j → A,
    (∀ i, p i ∈ W i ∧ W i ⊆ {τ ∈ X | ∀ f ∈ FormsOverSet θ K, f (p i) = 0 → f τ = 0}) ∧
    (∀ τ : Fin j → A, (∀ i, τ i ∈ W i) → β τ ∈ {τ ∈ X' | ∀ f ∈ FormsOverSet θ' K, f (β p) = 0 → f τ = 0}) ∧
    ∃ Y ⊆ {τ ∈ X' | ∀ f ∈ FormsOverSet θ' K, f (β p) = 0 → f τ = 0}, ∑ i, dm (W i) ≤ dm' Y := by
  obtain ⟨p, p1, p2⟩ := H.multi hW (((FormsOverSet.countable θ' K).image (· ∘ β)).union (Set.countable_iUnion fun i =>
    (FormsOverSet.countable θ K).image fun f (τ : Fin j → A) => f (τ i))) (by
      rintro _ (⟨f, a, rfl⟩ | ⟨_, ⟨i, rfl⟩, f, a, rfl⟩)
      · exact H.sl (FormsOverSet.univ a)
      intro τ _ l
      by_cases e : i = l
      · exact ⟨f, FormsOverSet.univ a, fun σ _ => by simp [e]⟩
      · exact ⟨_, ⟨0, C (f (τ i)), isHomogeneous_C _ _, fun _ => trivial, rfl⟩, fun σ _ => by simp [e]⟩)
  refine ⟨p, fun i => ⟨p1 i, fun σ hσ => ⟨H.le (hW i) hσ, fun f a e => ?_⟩⟩, fun τ hτ =>
    ⟨(H.blk τ fun i => H.le (hW i) (hτ i)).1, fun f a e => p2 _ (.inl ⟨f, a, rfl⟩) e τ hτ⟩, _, fun τ a =>
      ⟨a.1, fun f b e => a.2 f (FormsOverSet.univ b) (Set.forall_mem_image.2 (p2 _ (.inl ⟨f, b, rfl⟩) e))⟩, H.dim _ W hW le_rfl⟩
  simpa using p2 _ (.inr (Set.mem_iUnion.2 ⟨i, f, a, rfl⟩)) e _ (upd p1 hσ)

end SiegelEffective.U.GenericTupleIndependence
