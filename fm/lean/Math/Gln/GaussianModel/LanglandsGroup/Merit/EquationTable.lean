import Gln.GaussianModel.LanglandsGroup.Merit.RatioOfSections
import Gln.GaussianModel.LanglandsGroup.Lattice.Main
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.MaassForms.RichFields.AmbientField

noncomputable section

namespace LanglandsGroupTheory.SubspaceFromEquations
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Anchored.Displacement Finset

variable {L : Lin} {α : Type} [Fintype α] {S P : Set Site}

theorem exists_cells [Ranked L] [Nonempty α] {K : α → L.Sub Unit} (r : ∀ a, rk (K a) = 1 - (Fintype.card α : ℝ)⁻¹) (z : univ.inf K = ⊥) :
    ∃ T : Partition L α, (∀ a, rk (T a) = (Fintype.card α : ℝ)⁻¹) ∧ (∀ a b, b ≠ a → T a ≤ K b) ∧ ∀ C : Class L, (∀ a, C (K a)) → T.In C := by
  classical
  let T a := (univ.erase a).inf K
  have pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have le a b (n : b ≠ a) : T a ≤ K b := inf_le (by simpa)
  have apart a : K a ⊓ T a = ⊥ := by rw [← z, ← inf_insert, insert_erase (mem_univ a)]
  have rank a : rk (T a) = (Fintype.card α : ℝ)⁻¹ := by
    refine le_antisymm ?_ ?_
    · have := rk_sup_add_inf (K a) (T a)
      rw [apart, rk_bot, r] at this
      linarith [rk_le_one (K a ⊔ T a)]
    · have := exc_finsetInf_le_sum₂ (s := univ.erase a) (a := fun _ => ⊤) (b := K)
      simp only [Finset.inf_top, excess_of_ge₂ le_top, r] at this
      rw [sum_erase_eq_sub (mem_univ a)] at this
      simp [pos.ne'] at this
      linarith
  have total (s : Finset α) : rk (s.sup T) = ∑ a ∈ s, rk (T a) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s n h =>
      have e : T a ⊓ s.sup T = ⊥ :=
        le_bot_iff.1 (apart a ▸ le_inf (inf_le_right.trans (Finset.sup_le fun b m => le _ _ fun e => n (e ▸ m))) inf_le_left)
      rw [sup_cons, sum_cons, ← h, ← rk_sup_add_inf, e, rk_bot, add_zero]
  have one : ∑ a, rk (T a) = 1 := by simp [rank, pos.ne']
  exact ⟨⟨T, eq_of_le_of_rk_le le_top (by simp [total, one]), one⟩, rank, le, fun C h a => C.finsetInf fun b _ => h b⟩

theorem exists_near_mix [Tensor L] [Nonempty α] {K : α → L.Sub Unit} (rank : ∀ a, rk (K a) = 1 - (Fintype.card α : ℝ)⁻¹) (z : univ.inf K = ⊥)
    (k : ∀ a, On P (K a)) : ∃ T : Partition L α, T.In (On P) ∧ (∀ a, rk (T a) = (Fintype.card α : ℝ)⁻¹) ∧
      ∀ {N M : α → L.Sub Unit} {Γ r η}, (∀ a, On Pᶜ (N a)) → (∀ a, On Pᶜ (M a)) → (∀ a, N a ≤ M a) → (∀ a, rk (N a) = r) →
        (∀ a, rk (M a) ≤ r + η) → (∀ a, Γ ≤ K a ⊔ M a) → r - η ≤ rk Γ → dist (T.mix N) Γ ≤ 3 * η := by
  obtain ⟨T, uniform, inside, mem⟩ := exists_cells rank z
  refine ⟨T, mem _ k, uniform, fun {N M Γ r η} n m le rn rm values large => ?_⟩
  have pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  let B := univ.inf fun a => K a ⊔ M a
  have small : rk B ≤ r + η := by
    have := exc_finsetInf_le_sum₂ (s := univ) (a := fun a => K a ⊔ M a) (b := K)
    rw [z, excess_bot₂] at this
    refine this.trans ((sum_le_sum (g := fun _ => (Fintype.card α : ℝ)⁻¹ * (r + η)) fun a _ => ?_).trans (by simp [pos.ne']))
    have h := rk_sup_add_inf (K a) (M a)
    rw [Indep.rk_inf ⟨P, k a, m a⟩] at h
    rw [excess_of_ge₂ le_sup_left]
    rw [rank] at h ⊢
    nlinarith [mul_le_mul_of_nonneg_left (rm a) (inv_pos.2 pos).le]
  have h : T.mix N ≤ B := by
    rw [T.mix_unit]
    refine Finset.sup_le fun a _ => Finset.le_inf fun b _ => ?_
    obtain rfl | ne := eq_or_ne b a
    exacts [le_sup_of_le_right (inf_le_left.trans (le _)), le_sup_of_le_left (inf_le_right.trans (inside _ _ ne))]
  have := dist_triangle_right (T.mix N) Γ B
  rw [dist_of_le h, dist_of_le (Finset.le_inf fun a _ => values a), T.rk_mix_eq (fun a => (mem _ k).off (n a)) rn] at this
  linarith

variable [World L]

structure IsSection (T K N : L.Sub Unit) (J : L.Div) : Prop where
  neutral : Neutral N
  sup_eq : N ⊔ K = T
  inf_eq : N ⊓ K = ⊥
  nonneg : 0 ≤ J
  vanishes : excessLength J N K ≤ 0

theorem IsSection.pow {T K N : L.Sub Unit} {J : L.Div} (h : IsSection T K N J) (ι : Type) [Finite ι] :
    N.pow ι ⊔ K.pow ι = T.pow ι ∧ N.pow ι ⊓ K.pow ι = ⊥ ∧ excessLength J (N.pow ι) (K.pow ι) ≤ 0 := by
  refine ⟨by rw [← h.sup_eq, pow_sup], by rw [← pow_inf, h.inf_eq]; simp, ?_⟩
  have := h.vanishes
  rw [excessLength_eq_red h.nonneg] at this ⊢
  simp only [Lax.map_pow, excess_pow]
  rw [mul_left_comm]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this

theorem exists_table [HasCopies L] {B A : Type} [Finite B] [Finite A] {m : ℕ} {T K N₀ : L.Sub Unit} {N : B → α → A → L.Sub Unit} {J₀ : L.Div}
    {J : B → α → A → L.Div} {Γ : A → L.Sub Unit} {η : ℝ} (count : P.Countable) (t : Neutral T) (k : Bdl K) (one : m * (rk T - rk K) = 1)
    (h₀ : IsSection T K N₀ J₀) (h : ∀ b a y, IsSection T K (N b a y) (J b a y)) (ok : On Pᶜ K) (o₀ : On Pᶜ N₀) (o : ∀ b a y, On Pᶜ (N b a y))
    (near : ∀ b, ∃ Q : Partition L α, Q.In (On P) ∧ (∀ a, rk (Q a) = (Fintype.card α : ℝ)⁻¹) ∧ ∀ y, dist (Q.mix (N b · y)) (Γ y) ≤ η) :
    ∃ G S, IsTable G S P (m * (2 * η)) ∧ ∀ b a y, IsEquation (G b a y) J₀ (J b a y) (m * ht K) := by
  let X (i : Option (B × α × A)) := (i.elim N₀ fun p => N p.1 p.2.1 p.2.2).pow (Fin m)
  have off (i) : On Pᶜ (X i) := Class.pow _ (i.rec o₀ fun _ => o ..)
  have rank (i) : rk (X i) = 1 := by
    have {N J} (h : IsSection T K N J) : m * rk N = 1 := by
      have := rk_sup_add_inf N K
      rw [h.sup_eq, h.inf_eq, rk_bot] at this
      rw [← one]; congr 1; linarith
    cases i
    exacts [by simpa [X] using this h₀, by simpa [X] using this (h ..)]
  obtain ⟨q, neutral, oq, onto⟩ : ∃ q : L.Map (Fin m) Unit, Neutral.HasMap q ∧ (On Pᶜ).HasMap q ∧ ∀ i, rk (q.image (X i)) = 1 := by
    obtain ⟨q, n, -, r⟩ := (Integers.rich (L := L) le_rfl).exists_general_map (Y := X) (F := (⊤ : L.Sub Unit))
      (fun _ => exchangeable_of_constants_le le_rfl _) (Class.top _)
    obtain ⟨g, fixed, oq⟩ := exists_perm_off_family count off fun _ : Unit => q.graph
    have e : (Lin.Map.ofGraph (perm g q.graph) (by rw [← Hom.map_map]; simp) (by rw [← Hom.map_comap]; simp)).graph = _ :=
      Lin.Map.graph_ofGraph ..
    refine ⟨_, (congrArg (Neutral ·) e).mpr ((neutral_perm g).2 n), (congrArg (On Pᶜ ·) e).mpr (oq ()), fun i => ?_⟩
    rw [Lin.Map.image, e, ← fixed i, ← Hom.map_relImage, Emb.rk_eq]
    simpa [rank, Lin.Map.image] using r i
  have inj : X none ⊓ q.ker = ⊥ := rk_eq_zero.1 (by linarith [q.rk_exact (X none), onto none, rank none])
  let G b a y := ratio q (K.pow _) (X none) (X (some (b, a, y)))
  have eq b a y : IsEquation (G b a y) J₀ (J b a y) (m * ht K) := by
    obtain ⟨s, i, v⟩ := (h b a y).pow (Fin m)
    obtain ⟨s₀, i₀, v₀⟩ := h₀.pow (Fin m)
    have := isEquation_ratio (N := X (some (b, a, y))) neutral (eq_of_le_of_rk_le le_top (by simp [onto])) inj (Neutral.pow (h b a y).neutral)
      (Neutral.pow h₀.neutral) (Neutral.pow t) (Bdl.pow k) v v₀ s s₀ i i₀
    rwa [ht_pow k, Nat.card_fin] at this
  have on (p : B × α × A) : On Pᶜ (G p.1 p.2.1 p.2.2) := ratio_mem _ oq (Class.pow _ ok) (off _) (off _)
  choose S sub countable fixed using on
  choose Q oQ uniform close using near
  refine ⟨G, ⋃ p, S p, ⟨⟨Set.countable_iUnion countable, count⟩, Set.subset_compl_iff_disjoint_right.1 (Set.iUnion_subset sub),
    fun _ _ _ => (eq ..).chart, fun b a y => ⟨_, Set.subset_iUnion S (b, a, y), countable _, fixed _⟩, Q, oQ, uniform, fun b b' y => ?_⟩, eq⟩
  have mix b : (Q b).mix (G b · y) = ratio q (K.pow _) (X none) (((Q b).mix (N b · y)).pow _) := by
    rw [← Partition.mix_pow]
    exact mix_ratio ((oQ b).off oq) ((oQ b).off (Class.pow _ ok)) ((oQ b).off (off _)) fun a => (oQ b).off (off (some (b, a, y)))
  grw [mix, mix, dist_ratio_le, GaussianFoundations.dist_pow, Nat.card_fin, dist_triangle_right _ _ (Γ y), close, close, two_mul]

end LanglandsGroupTheory.SubspaceFromEquations
