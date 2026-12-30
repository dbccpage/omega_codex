import Gln.GaussianModel.Ramanujan.Gaussian.Variables
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section

namespace RamanujanBound
open Entropy Real Finset Filter Topology
open scoped BigOperators

variable {Ω Ω' : Type} {P Q : Var Ω}

namespace Var

def pow (M : ℕ) (P : Var Ω) : Var (Fin M → Ω) := of fun x i => P.val (x i)

@[simp] theorem pow_sup (M) (P Q : Var Ω) : (P ⊔ Q).pow M = P.pow M ⊔ Q.pow M := by ext; simp [pow, funext_iff, forall_and]
@[simp] theorem pow_bot (M) : (⊥ : Var Ω).pow M = ⊥ := by ext; simp [pow, funext_iff]
@[simp] theorem pow_top (M) : (⊤ : Var Ω).pow M = ⊤ := by ext; simp [pow, funext_iff]

variable [Fintype Ω]

theorem H_finsetSup_le {E : Type*} (s : Finset E) (P : E → Var Ω) : (s.sup P).H ≤ ∑ e ∈ s, (P e).H :=
  s.apply_sup_le_sum H_bot (H_sup_le _ _)

variable [Nonempty Ω]

@[simp] theorem H_pow (M) (P : Var Ω) : (P.pow M).H = M * P.H := by rw [pow, H_of, ent_pi fun _ => P.val]; simp [H]

theorem exists_place (h : P ≤ Q) : ∃ R : Var Ω, P ⊔ R = Q ∧ R.H ≤ Q.H - P.H + logb 2 (1 + log (Fintype.card Ω)) := by
  classical
  obtain ⟨code, inj⟩ := Countable.exists_injective_nat Q.Val
  let t (a : Q.Val) := toLex (pr (Q.val · = a), code a)
  let s (x : Ω) := (univ.filter fun y => P.val y = P.val x ∧ t (Q.val x) ≤ t (Q.val y)).image Q.val
  have self x : Q.val x ∈ s x := mem_image_of_mem _ (by simp)
  have pos x : 0 < #(s x) := card_pos.2 ⟨_, self x⟩
  rw [le_def] at h
  refine ⟨of fun x => #(s x), ext fun x y => ?_, ?_⟩
  · simp only [val_sup, val_of]
    refine ⟨fun ⟨a, b⟩ => ?_, fun e => ⟨h x y e, by simp only [s, e, h x y e]⟩⟩
    wlog l : t (Q.val x) ≤ t (Q.val y) generalizing x y
    · exact (this y x ⟨a.symm, b.symm⟩ a.symm b.symm (le_of_not_ge l)).symm
    have e : s y = s x := eq_of_subset_of_card_le (image_subset_image (monotone_filter_right _ fun z _ k => ⟨k.1.trans a.symm, l.trans k.2⟩)) b.le
    obtain ⟨z, m, k⟩ := mem_image.1 (e ▸ self x)
    exact inj (congrArg (ofLex · |>.2) (l.antisymm (k ▸ (mem_filter.1 m).2.2)))
  have a := given_le_of_weights (k := fun x => #(s x)) (k' := fun _ => ()) (N := 1 + log (Fintype.card Ω)) (fun a _ => (a : ℝ)⁻¹) (by simp) (by simpa using pos)
    fun _ => ⟨Icc 1 (Fintype.card Ω), by simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log (Fintype.card Ω),
      fun y _ => mem_Icc.2 ⟨pos y, card_image_le.trans (card_le_univ _)⟩⟩
  have b : 𝔼 x, logb 2 #(s x) ≤ given Q.val P.val := by
    rw [given_eq_expect]
    refine expect_le_expect fun x _ => logb_le_logb_of_le one_lt_two (mod_cast pos x) ((le_div_iff₀ (probability_pos x ⟨rfl, rfl⟩)).2 ?_)
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ _ _ fun a m => ?_).trans ((sum_probability_fibre (k := Q.val) (s := s x) (E := (Q.val · ∈ s x)) fun _ => id).trans_le (probability_mono fun y m => ?_))
    · obtain ⟨y, k, rfl⟩ := mem_image.1 m
      exact (probability_mono fun _ => And.left).trans ((Prod.Lex.monotone_fst _ _ (mem_filter.1 k).2.2).trans (probability_mono fun z e => ⟨e, e ▸ m⟩))
    · obtain ⟨z, k, e⟩ := mem_image.1 m
      exact (h _ _ e.symm).trans (mem_filter.1 k).2.1
  rw [given_eq, of_val, of_val, sup_eq_left.2 (le_def.2 h)] at b
  simp only [given_const, logb_inv, expect_neg_distrib] at a
  rw [H_of]; linarith

theorem exists_complements (h : P ≤ Q) : ∃ R : ∀ M, Var (Fin M → Ω), (∀ M, P.pow M ⊔ R M = Q.pow M) ∧
    Tendsto (fun M => (R M).H / M) atTop (𝓝 (Q.H - P.H)) := by
  choose R e l using fun M => exists_place (P := P.pow M) (Q := Q.pow M) (by rw [← sup_eq_right, ← pow_sup, sup_eq_right.2 h])
  have c := log_natCast_nonneg (Fintype.card Ω)
  have t := ((((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).add
    (tendsto_const_div_atTop_nhds_zero_nat (log (1 + log (Fintype.card Ω)))))).div_const (log 2)).const_add (Q.H - P.H)
  simp only [add_zero, zero_div, Function.comp_apply, id] at t
  refine ⟨R, e, tendsto_const_nhds.squeeze' t ?_ ?_⟩ <;> filter_upwards [eventually_ge_atTop 1] with M m
  · have := H_sup_le (P.pow M) (R M)
    rw [e, H_pow, H_pow] at this; rw [le_div_iff₀ (by positivity)]; linarith
  · have m : (1 : ℝ) ≤ M := mod_cast m
    rw [div_le_iff₀ (by positivity), ← add_div, ← log_mul (by positivity) (by positivity), add_mul, div_right_comm, div_mul_cancel₀ _ (by positivity)]
    refine (l M).trans (add_le_add (by simp only [H_pow]; linarith) ?_)
    simp only [logb, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, log_pow]
    gcongr; linarith

end Var

namespace Gauss

abbrev Inc (Ω : Type) := Var Ω × Var Ω

def Inc.H [Fintype Ω] (e : Inc Ω) : ℝ := (e.1 ⊔ e.2).H - e.1.H

theorem Inc.H_nonneg [Fintype Ω] (e : Inc Ω) : 0 ≤ e.H := sub_nonneg.2 (Var.H_mono le_sup_left)

def Inc.comap (f : Ω' → Ω) (e : Inc Ω) : Inc Ω' := (e.1.comap f, e.2.comap f)

inductive Builds : Set (Inc Ω) → Var Ω → Prop
  | empty : Builds ∅ ⊥
  | insert {A P} (e : Inc Ω) : Builds A P → e.1 ≤ P → Builds (insert e A) (P ⊔ e.2)

namespace Builds
variable {A B : Set (Inc Ω)}

theorem single (P : Var Ω) : Builds {(⊥, P)} P := by simpa using Builds.empty.insert (⊥, P) le_rfl

theorem union (h : Builds A P) (k : Builds B Q) : Builds (A ∪ B) (P ⊔ Q) := by
  induction k with
  | empty => simpa
  | insert e _ l ih => simpa [sup_assoc] using ih.insert e (le_sup_of_le_right l)

theorem comap (h : Builds A P) (f : Ω' → Ω) : Builds (Inc.comap f '' A) (P.comap f) := by
  induction h with
  | empty => simpa using empty
  | insert e _ l ih => rw [Set.image_insert_eq, Var.comap_sup]; exact ih.insert _ (Var.comap_mono f l)

theorem iSup_eq (h : Builds A P) {M} {R : Inc Ω → Var (Fin M → Ω)} (r : ∀ e, e.1.pow M ⊔ R e = (e.1 ⊔ e.2).pow M) : ⨆ e ∈ A, R e = P.pow M := by
  induction h with
  | empty => simp
  | insert e _ l ih => rw [_root_.iSup_insert, ih, sup_comm, ← sup_eq_left.2 l, Var.pow_sup, sup_assoc, r]; simp [sup_assoc]

end Builds

variable [Fintype Ω] {E E' : Type} [Fintype E] [Fintype E'] {e : E → Inc Ω} {e' : E' → Inc Ω}

structure IsFrame (e : E → Inc Ω) (P : Var Ω) : Prop where
  builds : Builds (.range e) P
  sum : ∑ k, (e k).H = P.H

namespace IsFrame

theorem single (P : Var Ω) : IsFrame (fun _ : Unit => (⊥, P)) P := ⟨by simpa using .single P, by simp [Inc.H]⟩

theorem union (h : IsFrame e P) (k : IsFrame e' Q) (i : (P ⊔ Q).H = P.H + Q.H) : IsFrame (Sum.elim e e') (P ⊔ Q) :=
  ⟨by simpa using h.1.union k.1, by simp [h.2, k.2, i]⟩

theorem extend (h : IsFrame e P) (l : P ≤ Q) : IsFrame (Sum.elim e fun _ : Unit => (P, Q)) Q :=
  ⟨by simpa [l] using h.1.insert (P, Q) le_rfl, by simp [h.2]; simp [Inc.H, l]⟩

theorem comp (h : IsFrame e P) (σ : E' ≃ E) : IsFrame (e ∘ σ) P := ⟨by simpa using h.1, (σ.sum_comp _).trans h.2⟩

theorem comap [Fintype Ω'] (h : IsFrame e P) {f : Ω' → Ω} (u : Uniform f) : IsFrame (Inc.comap f ∘ e) (P.comap f) :=
  ⟨Set.range_comp .. ▸ h.1.comap f, by simpa only [Function.comp_apply, Inc.H, Inc.comap, ← Var.comap_sup, Var.H_comap u] using h.2⟩

end IsFrame
end Gauss
end RamanujanBound
