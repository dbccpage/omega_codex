import Gln.GaussianModel.RankTwo.GenericSurface.UltrapowerEmbedding
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.LetterSymmetries

noncomputable section
namespace RankTwoForms.Generic
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology Finset Lin.Sub

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Y : Coordinate W} {Ω : Lin} [Tensor Ω] {S : Members Ω} {α : Type} {p : α → Equiv.Perm Site}

theorem prod_members (d : Pairwise fun a b => Disjoint (p a '' S.sites) (p b '' S.sites)) (m : α → Member) (s : Finset α) :
    ∏ a ∈ s, S.sys (m a) = sys ⊤ (s.sup fun a => perm (p a) (S.member (m a))) := by
  have o a := On.image (S.on_member (m a)) (p a)
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s n h =>
    rw [prod_cons, h, Members.sys, ← sys_perm (p a), Lax.map_top,
      sys_mul (Class.top _) (o a) (Class.top _) (Class.finsetSup _ fun b m => On.compl (o b) (d fun e => n (e ▸ m))), sup_cons, inf_idem]

theorem exists_intersection {A : ℕ → Ω.Sub Unit} {Z} {good : ℕ → Prop} (e : ∀ᶠ i in atTop, good i) (c : ∀ i, S.const (A i))
    (t : ∀ C, S.const C → Tendsto (exc C <| A ·) atTop (𝓝 (exc C Z))) {δ} (pos : 0 < δ) (n : ℕ) :
    ∃ i : Fin n → ℕ, (∀ j, good (i j)) ∧ n * (exc (univ.inf (A ∘ i)) Z - δ) ≤ 1 - rk (univ.inf (A ∘ i)) := by
  induction n with
  | zero => simp
  | succ n h =>
    obtain ⟨i, g, l⟩ := h
    obtain ⟨j, k, d⟩ := (e.and ((t (univ.inf (A ∘ i)) (Class.finsetInf _ fun _ _ => c _)).eventually_const_le (sub_lt_self _ pos))).exists
    refine ⟨Fin.cons j i, Fin.cases k g, ?_⟩
    rw [show univ.inf (A ∘ Fin.cons j i) = univ.inf (A ∘ i) ⊓ A j from eq_of_forall_le_iff (by simp [Fin.forall_fin_succ, and_comm])]
    generalize univ.inf (A ∘ i) = C at *
    have : exc (C ⊓ A j) Z ≤ exc C Z := by gcongr; exact inf_le_left
    grw [this]; push_cast
    linarith [rk_sup_add_inf C (A j), show exc C (A j) = rk (C ⊔ A j) - rk (A j) from rfl]

theorem hull_le (R : S.Realises Y) (h : Y.HasLimits) (E : Y.HasEntropy) {g : ℕ → G} (small : ∀ m, ∀ ξ > 0, ∀ᶠ n in atTop, Y.least (some (g n), m) < ξ)
    (t : TendsToType atTop (fun _ => .refl S.const) (fun n => S.value (g n)) S.member) :
    ∃ C : ℕ, ∀ (s : Multiset Member) (D : Fin 2 → ℝ) (K : ℝ), 2 ≤ K → s.card ≤ K → (∀ i, 1 ≤ D i ∧ Real.log (D i) ≤ K) →
      (∀ m ∈ s, size m.g ≤ K ∧ ∀ i, m.scale i ∈ Set.Icc 1 (D i)) → ∀ Λ ≥ 0, (S.prod s).hull S.const Λ ≤ Λ / K + D 0 * D 1 * K ^ C := by
  classical
  obtain ⟨C, E⟩ := E
  refine ⟨2 * C + 2, fun s D K two card d mem Λ nn => ?_⟩
  have sq : K ≤ K ^ 2 := by nlinarith
  obtain ⟨p, c, -⟩ := exists_copies s Set.countable_empty S.countable Set.countable_empty (by simp)
  obtain ⟨ξ, pos, E⟩ := E s p (↑) D (K ^ 2) (R.sites_eq ▸ c.pairwise) (two.trans sq) (by simpa using card.trans sq) (fun i => ⟨(d i).1, (d i).2.trans sq⟩)
    (fun a => (mem a Multiset.coe_mem).imp_left sq.trans') ⌈Λ⌉₊
  have e : S.prod s = _ := .trans (by simp [Members.prod, prod_eq_multiset_prod, Multiset.map_univ]) (prod_members c.pairwise (fun a : s => a) univ)
  have r := S.rank_prod (s := s)
  rw [e, Sys.rank_sys] at r
  trans 2 * (⌈Λ⌉₊ / K ^ 2 + D 0 * D 1 * (K ^ 2) ^ C)
  swap
  · have a : 1 ≤ D 0 * D 1 * (K ^ 2) ^ C := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (d 0).1 (d 1).1) (one_le_pow₀ (by linarith))
    have b : (Λ + 1) / K ^ 2 ≤ Λ / K / 2 + 1 := by field_simp; nlinarith
    grw [Nat.ceil_lt_add_one nn, b, pow_add, pow_mul]
    nlinarith [show 4 ≤ K ^ 2 by nlinarith]
  rw [e, Sys.hull_sys, r, div_le_iff₀ (by positivity), one_div_pow, mul_one_div, mul_div_assoc]
  refine le_of_forall_pos_le_add fun ε ep => ?_
  obtain ⟨δ, dp, lt⟩ := exists_pos_mul_lt ep (⌈Λ⌉₊ : ℝ)
  let A n := univ.sup fun a : s => perm (p a) (S.value (g n) a)
  have k n : S.const (A n) := Class.finsetSup _ (by simp)
  obtain ⟨i, good, le⟩ := exists_intersection (Z := univ.sup fun a : s => perm (p a) (S.member a)) (eventually_all.2 fun a : s => small a ξ pos) k (fun C c => by
    have y : Tracks atTop (fun _ => .refl S.const) (fun n => S.value (g n)) S.member A (univ.sup fun a : s => perm (p a) (S.member a)) := by
      unfold A
      induction (univ : Finset s) using Finset.cons_induction with
      | empty => exact .const (Class.bot _)
      | cons a s _ h => simp only [sup_cons]; exact .sup (.copy (.gen _) _) h
    exact (t.tendsto_rk (.sup (.const c) y)).sub (t.tendsto_rk y)) dp ⌈Λ⌉₊
  have co : 1 - rk (univ.inf (A ∘ i)) ≤ (⌈Λ⌉₊ / K ^ 2 + D 0 * D 1 * (K ^ 2) ^ C) / 2 ^ s.card := by
    obtain ⟨𝒰, cls⟩ := Ultrafilter.exists_le (principalLimit 1)
    have u := cls.trans principalLimit_le
    have v (g : G) m := R.atProblems_letter (P := id) u (some g, m)
    have : R.atProblems (P := id) u (univ.inf (A ∘ i)) = ulim 𝒰 fun P => univ.inf fun j => univ.sup fun a : s => perm (p a) (Y.letter P (some (g (i j)), a)) := by
      simp only [Members.letter, Option.elim] at v
      simp [A, v, Function.comp_def]
    rw [← (R.atProblems (P := id) u).rk_eq, this, sub_le_comm]
    refine le_rk_ultralimit (cls (eventually_inf_principal.2 ?_))
    filter_upwards [eventually_all.2 fun j => eventually_all.2 fun a => (h.ex 1 _).eventually_le_const (good j a)] with P e z
    simp only [Rules.letter, Letter.problem, Option.elim, Problem.ofPoint, legCls_div, show P.s.cls = _ from z, sub_self, add_zero, Problem.on_zero] at e ⊢
    exact sub_le_comm.1 (s.card_coe ▸ E _ _ _ e)
  refine (rawHull_le nn (K := univ.inf (A ∘ i)) (Class.finsetInf _ fun _ _ => k _)).trans ?_
  have := mul_le_mul_of_nonneg_right (Nat.le_ceil Λ) (exc_nonneg (univ.inf (A ∘ i)) (univ.sup fun a : s => perm (p a) (S.member a)))
  linarith [show exc ⊤ (univ.inf (A ∘ i)) = 1 - rk (univ.inf (A ∘ i)) by simp [exc]]

end RankTwoForms.Generic
