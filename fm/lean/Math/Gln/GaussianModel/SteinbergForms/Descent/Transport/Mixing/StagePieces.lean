import Gln.GaussianModel.SteinbergForms.Descent.Transport.HardFlags.DisjointMeans
import Gln.GaussianModel.SteinbergForms.Descent.Transport.Defs

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset Filter
open GaussianFoundations.Laurent (Op)

variable {L : Lin} [Tensor L] {α ι : Type} [Fintype α] [Finite ι] {P Y : Set Site} {B C N Γ T Δ : L.Sub Unit} {r : ℝ}

theorem shared_indep {X : α → L.Sub ι} (x : ∀ a, On Yᶜ (X a)) (o : On Y C) (p : On Pᶜ C) : ∀ᶠ Z in shared P, ∀ m : Mean L α P Z, Indep (m.of X) C := by
  obtain ⟨A, s, c, h⟩ := On.inter o p
  exact ⟨A, by sites, c, fun Z l m => (On.indep_compl ⟨A, le_rfl, c, h⟩ (m.on_of l fun a => On.mono (x a) (by sites))).symm⟩

omit [Tensor L] in
theorem pow_unit_eq : B.pow Unit = B := by ext; simp

theorem eq_split {X : L.Sub ι} (c : IsCompl N C) (i : Indep X N) (j : Indep X C) : X ⊓ N.pow ι ⊔ X ⊓ C.pow ι = X := by
  rw [← inf_pow_sup i j, c.sup_eq_top]; ext; simp

variable [Complete L] [IsRich L]

theorem exists_compl_off (c : Y.Countable) (o : On Yᶜ N) (p : On Yᶜ B) (d : N ⊓ B = ⊥) : ∃ C, On Yᶜ C ∧ B ≤ C ∧ IsCompl N C := by
  obtain ⟨C, -, l, h⟩ := rich_top.exists_common_compl_ge (Y := fun _ : Unit => N) (D := B) (fun _ => auxiliaryOperator_top) (by simp) trivial fun _ => d
  obtain ⟨g, e, o⟩ := exists_perm_off_family c (X := (cond · N B)) (Bool.rec p o) fun _ : Unit => C
  simp only [Bool.forall_bool, cond] at e
  exact ⟨_, o (), e.1 ▸ (perm g).mono l, e.2 ▸ isCompl_hom (h ()) (perm g).toHom⟩

theorem exists_general_off {X : α → L.Sub Unit} (c : Y.Countable) (o : On Yᶜ N) (x : ∀ a, On Yᶜ (X a)) (lo : 0 ≤ r) (hi : r ≤ rk N) :
    ∃ C, On Yᶜ C ∧ C ≤ N ∧ rk C = r ∧ ∀ a, exc C (X a) = min r (exc N (X a)) := by
  obtain ⟨C, -, l, k, h⟩ := rich_top.exists_general (Y := X) (fun _ => auxiliaryOperator_top) trivial lo hi
  obtain ⟨g, e, o⟩ := exists_perm_off_family c (X := (Option.elim · N X)) (Option.rec o x) fun _ : Unit => C
  simp only [Option.forall, Option.elim] at e
  exact ⟨_, o (), e.1 ▸ (perm g).mono l, by simpa, fun a => by rw [← h, ← (perm g).excess_hom_eq C, e.2]⟩

theorem exists_chain {T : ℕ → L.Sub Unit} (c : Y.Countable) (b : On Yᶜ B) (g : On Yᶜ Γ) (t : ∀ j, On Yᶜ (T j)) (m : Monotone T) :
    ∃ G : ℕ → L.Sub Unit, (∀ j, On Yᶜ (G j)) ∧ Monotone G ∧ (∀ j, G j ⊓ T (j - 1) = G (j - 1)) ∧ (∀ j, T (j - 1) ⊔ G j = T (j - 1) ⊔ T j ⊓ B) ∧
      ∀ q, exc (G q) Γ ≤ ∑ j ∈ range q, exc (B ⊓ T (j + 1)) (Γ ⊔ T j) := by
  have this (j : ℕ) : ∃ C, On Yᶜ C ∧ C ⊓ T j = ⊥ ∧ T j ⊔ C = T j ⊔ T (j + 1) ⊓ B ∧ exc C Γ ≤ exc (B ⊓ T (j + 1)) (Γ ⊔ T j) := by
    set V := T j ⊔ T (j + 1) ⊓ B with hV
    have v : On Yᶜ V := by rw [hV]; in_class
    have l : T j ≤ V := le_sup_left
    obtain ⟨D, -, d, k⟩ := rich_top.exists_isCompl_off (X := T j ⊓ Γ) auxiliaryOperator_top c (by in_class)
    obtain ⟨C, o, le, i⟩ := exists_compl_off (B := Γ ⊓ V ⊓ D) c (t j) (by in_class) (le_bot_iff.1 (le_trans (by order) k.disjoint.le_bot))
    have s : T j ⊔ C ⊓ V = V := by rw [← sup_inf_assoc_of_le _ l, i.sup_eq_top, top_inf_eq]
    have z : C ⊓ V ⊓ T j = ⊥ := (i.disjoint.symm.mono_left inf_le_left).eq_bot
    refine ⟨_, by in_class, z, s, (excess_mono₃ le_rfl (show Γ ⊓ V ⊓ D ≤ Γ by order)).trans ?_⟩
    have r₁ := rk_sup_add_inf (T j) (C ⊓ V)
    have r₂ := rk_sup_add_inf (T j) (Γ ⊓ V)
    have r₃ := excess_sup_right_le (B ⊓ T (j + 1)) (Γ ⊔ T j) (T j)
    rw [s, inf_comm, z, rk_bot] at r₁
    rw [← sup_inf_assoc_of_le _ l, show T j ⊓ (Γ ⊓ V) = T j ⊓ Γ by order] at r₂
    rw [show B ⊓ T (j + 1) ⊔ T j = V by rw [sup_comm, inf_comm], excess_eq_rank_sub_rank_inf₂ V, sup_right_idem, inf_comm V, sup_comm Γ] at r₃
    have r₄ := rk_add_of_isCompl k
    rw [Nat.card_unique, Nat.cast_one] at r₄
    rw [excess_of_ge₂ (le_inf le (by order)), sup_comm Γ]
    linarith [rk_sup_add_inf (Γ ⊓ V) D, rk_le_one (Γ ⊓ V ⊔ D)]
  choose C o z s e using this
  have succ (j) : (range (j + 1)).sup C = (range j).sup C ⊔ C j := by rw [range_add_one, sup_insert, sup_comm]
  have le (j) : (range j).sup C ≤ T j := Finset.sup_le fun i h =>
    (le_sup_right.trans_eq (s i)).trans (sup_le (m (mem_range.1 h).le) (inf_le_left.trans (m (mem_range.1 h))))
  refine ⟨fun j => (range j).sup C, fun _ => by in_class, fun _ _ l => sup_mono (range_mono l), ?_, ?_, fun q => ?_⟩
  · rintro (_ | j); exacts [by simp, by simp only [succ, Nat.add_sub_cancel, sup_inf_assoc_of_le _ (le j), z, sup_bot_eq]]
  · rintro (_ | j); exacts [by simp, by simp only [succ, Nat.add_sub_cancel, ← sup_assoc, sup_eq_left.2 (le j), s]]
  · induction q with
    | zero => exact (excess_eq_zero₂.2 bot_le).le
    | succ q h => simp only [succ, sum_range_succ]; exact (excess_sup_le₂ ..).trans (add_le_add h (e q))

theorem shared_diagonal {N N' : α → L.Sub Unit} (c : P.Countable) (n : ∀ a, On (Y ∩ Pᶜ) (N a)) (t : On (Y ∩ Pᶜ) T) (n' : ∀ a, On (Yᶜ ∩ Pᶜ) (N' a))
    (d : On Pᶜ Δ) (le : ∀ a, Δ ≤ N a ⊔ N' a) (hr : r ∈ Set.Icc 0 1) (e : ∀ a, 1 - rk (N' a) = r) (big : ∀ a, r * rk (T ⊓ Δ) ≤ exc (T ⊓ Δ) (N' a)) :
    ∀ᶠ Z in shared P, ∀ m m' : Mean L α P Z, r * rk (T ⊓ Δ) ≤ r * rk (m.of N ⊓ m'.of N ⊓ T) + exc (m.of N') (m'.of N') * rk T := by
  obtain ⟨U, s, cU, h⟩ := (On _).prod t ((On _).pi n)
  obtain ⟨tU, nU⟩ := (mem_of_prod (Q := On U) ⟨U, le_rfl, cU, h⟩).imp_right mem_of_pi
  have o (a) : On (U ∪ P)ᶜ (N' a) := On.mono (n' a) (by sites)
  obtain ⟨C, oC, -, rC, k⟩ := exists_general_off (N := ⊤) (cU.union c) (On _).top o hr.1 (by simpa using hr.2)
  simp [excess_of_ge₂ le_top, e] at k
  have compl (a) : IsCompl (N' a) C := .symm <| .of_eq (rk_eq_zero.1 (by linarith [excess_eq_rank_sub_rank_inf₂ C (N' a), k a]))
    (eq_of_le_of_rk_le le_top (by have := k a; rw [exc] at this; simp; linarith [e a]))
  have i {X X' : L.Sub Unit} (a : On U X) (b : On (U ∪ P)ᶜ X') : Indep X X' := On.indep a b (by sites)
  filter_upwards [eventually_all.2 fun a => shared_on (On.mono (n a) Set.inter_subset_right), shared_on (On.mono t Set.inter_subset_right), shared_on d,
    eventually_all.2 fun a => shared_on (On.mono (n' a) Set.inter_subset_right), shared_on (P := P) (On.mono oC (by simp)),
    shared_indep (P := P) (fun a => On.mono (nU a) (by rw [compl_compl]; simp)) oC (On.mono oC (by simp)),
    shared_indep (fun a => On.mono (o a) (by simp)) tU (On.mono t Set.inter_subset_right)] with Z zn zt zd zn' zc i₁ i₂ m m'
  replace zn (a) : On (P ∪ Z) (N a) := On.inr (zn a)
  replace zn' (a) : On (P ∪ Z) (N' a) := On.inr (zn' a)
  have zt' : On (P ∪ Z) T := On.inr zt; have zd' : On (P ∪ Z) Δ := On.inr zd; have zc' : On (P ∪ Z) C := On.inr zc
  let V (X : L.Sub Unit) := (X ⊓ T ⊔ T ⊓ Δ) ⊓ C
  have v (m : Mean L α P Z) : m.of (fun a => V (N' a)) = V (m.of N') := by
    simp only [V]; rw [m.of_inf, m.of_sup (fun _ => by in_class) fun _ => by in_class, m.of_inf, m.of_inf, m.of_const zt, m.of_const zd, m.of_const zc]
  have zv (a) : On (P ∪ Z) (V (N' a)) := by simp only [V]; in_class
  have sub (m : Mean L α P Z) : V (m.of N') ≤ m.of N := v m ▸ excess_eq_zero₂.1 ((m.excess_mean_le zv zn fun a _ => (excess_eq_zero₂.2 (by
    have := eq_split (compl a) (i (nU a) (o a)) (i (nU a) oC)
    simp only [pow_unit_eq] at this
    have l : N' a ⊓ T ⊔ T ⊓ Δ ≤ N a ⊓ C ⊔ N' a := by have := le a; order
    exact (inf_le_inf_right C l).trans (by rw [sup_inf_assoc_of_le _ inf_le_right, (compl a).inf_eq_bot]; simp))).le).antisymm (exc_nonneg ..))
  have low : r * rk (T ⊓ Δ) ≤ rk (V (m.of N')) := v m ▸ m.le_rk zv fun a => by
    have a₁ := excess_mono₃ (le_refl (T ⊓ Δ)) (inf_le_left (a := N' a) (b := T))
    have a₂ := excess_mono₃ (show N' a ⊓ T ⊔ T ⊓ Δ ≤ T by order) (le_refl C)
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, (i tU oC).rk_inf, rC] at a₂
    rw [exc.eq_1 _ (_ ⊓ _), sup_comm, (i tU (o a)).symm.rk_inf] at a₁
    linear_combination a₁ + a₂ + big a + rk T * e a
  have near : exc (V (m.of N')) (V (m'.of N')) ≤ exc (m.of N') (m'.of N') * rk T :=
    (excess_inf_right_le ..).trans ((excess_sup_right_le ..).trans (by simpa only [pow_unit_eq] using (excess_inf_pow₃ (i₂ m) (i₂ m')).le))
  have := rk_mono (le_inf (le_inf (inf_le_inf (sub m) (sub m')) (show _ ≤ T by simp only [V]; order)) (show _ ≤ C by simp only [V]; order))
  rw [(((i₁ m).inf_left (i₁ m')).inf_left (i tU oC)).rk_inf, rC] at this
  linarith [excess_eq_rank_sub_rank_inf₂ (V (m.of N')) (V (m'.of N'))]

end SteinbergForms.Descent.Transport
