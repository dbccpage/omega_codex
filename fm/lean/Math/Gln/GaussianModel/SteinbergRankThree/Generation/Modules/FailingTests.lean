import Gln.GaussianModel.SteinbergRankThree.Generation.Modules.Subquotients
noncomputable section
namespace SteinbergRankThree.CoordinateGeneration.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset

variable {N : Lin} [Sited N] {U κ : Type} [Fintype U] [Finite κ] {R S S' : Set Site} {c : ℝ}

def directSumSub₃ (A : U → N.Sub Unit) : N.Sub U := inter fun u => (A u).comap (.pull fun _ => u)

omit [Sited N] in
@[simp] theorem mem_directSumSub₃ {A : U → N.Sub Unit} {x} : x ∈ directSumSub₃ A ↔ ∀ u, (fun _ => x u) ∈ A u := by simp [directSumSub₃]

theorem exc_pow_directSumSub (A : N.Sub Unit) (B : U → N.Sub Unit) : exc (A.pow U) (directSumSub₃ B) = ∑ u, exc A (B u) := by
  rw [← excess_pi₂, ← excess_reindex (X := Lin.Sub.pi _) (e := .prodPUnit U)]; congr 1 <;> ext <;> simp

structure Fails (S : Set Site) (Z : N.Sub Unit) (K : U → N.Sub Unit) (r c : ℝ) : Prop where
  pos : 0 < r
  on_source : On S Z
  on_K (u) : On S (K u)
  exc_eq (u) {Y Y' : N.Sub Unit} : On Sᶜ Y → On Sᶜ Y' → exc (Z ⊓ Y) (K u ⊔ Y') = r * exc Y Y'
  cardMulExcessLe {κ : Type} [Finite κ] {Y Y' : N.Sub κ} : On Sᶜ Y → On Sᶜ Y' → c * (Fintype.card U * r) * exc Y Y' ≤
    exc ((Z.pow κ ⊓ Y).right U) ((Z.pow κ ⊓ Y).map (.pull Prod.snd) ⊔ Lin.Sub.pi fun u => (K u).pow κ ⊔ Y')

theorem le_excess_cokernel_of_small_jets (Z W : N.Sub κ) (K : U → N.Sub κ) :
    ∑ u, (exc Z (K u) - exc W (K u)) - exc Z W ≤ exc (Z.right U) (Z.map (.pull Prod.snd) ⊔ Lin.Sub.pi K) := by
  have l (Z : N.Sub κ) : Z.map (.pull Prod.snd) ≤ Z.right U := map_le_iff.2 fun x h => by simp [h]
  rw [excess_sup_eq_sub_of_le₂ (l Z), sum_sub_distrib, ← excess_pi₂, ← excess_pi₂]
  have := excess_mono₃ (l W) (le_refl (Lin.Sub.pi K))
  unfold Lin.Sub.right at this ⊢
  linarith [excess_triangle₄ (Z.map (.pull Prod.snd)) (W.map (.pull Prod.snd)) (Lin.Sub.pi K), excess_map_le₃ (.pull (Prod.snd (α := U))) Z W]

theorem avoids_of_prod {ι : Type} [Finite ι] {u} {X : N.Sub ι} {Y : N.Sub κ} (h : Sites.Avoids u (X.prod Y)) : Sites.Avoids u X ∧ Sites.Avoids u Y :=
  ⟨map_fst_prod X Y ▸ Class.map _ h, map_snd_prod X Y ▸ Class.map _ h⟩

section
variable {𝒜 ℬ : Class N} (ha : IsFree 𝒜) (hb : IsFree ℬ) {T T' X X' Q : N.Sub Unit}
include ha hb

theorem exc_inf_pow_eq_mul {K K'} {Y Y' : N.Sub κ} (a : 𝒜 T) (a' : 𝒜 K) (b : ℬ T') (b' : ℬ K') (i : Indep (T.prod K) (T'.prod K'))
    (j : Indep ((T.prod K).prod (T'.prod K')) (Y.prod Y')) :
    exc ((T ⊓ T').pow κ ⊓ Y) ((K ⊔ K').pow κ ⊔ Y') = exc T K * exc T' K' * exc Y Y' := by
  rw [Lin.Sub.pow_inf, Lin.Sub.pow_sup, inf_assoc, sup_assoc, ha.excess_mul_right_of_indep a a' (by sites using [→ avoids_of_prod]),
    hb.excess_mul_right_of_indep b b' (by sites using [→ avoids_of_prod]), mul_assoc]

variable (R S S' 𝒜 ℬ T T' X X' Q) in
structure Terms (K K' B : N.Sub Unit) : Prop where
  left : 𝒜 T ∧ 𝒜 T' ∧ 𝒜 X ∧ 𝒜 X' ∧ 𝒜 Q ∧ 𝒜 K ∧ 𝒜 B
  right : ℬ T' ∧ ℬ X' ∧ ℬ K' ∧ ℬ B
  frames : Disjoint S S' ∧ S ∪ S' ⊆ R ∧ On S T ∧ On S K ∧ On S' T' ∧ On S' K'
  others : On (R \ S') X ∧ On (R \ S) X' ∧ On (R \ (S ∪ S')) Q ∧ On (R \ (S ∪ S')) B
  le : X ≤ T ∧ X' ≤ T'

theorem Terms.excess_failing_product_le {K K' B} (h : Terms R S S' 𝒜 ℬ T T' X X' Q K K' B) {Y Y' : N.Sub κ} (o : On Rᶜ Y) (o' : On Rᶜ Y') :
    exc ((X ⊓ T' ⊔ T ⊓ X' ⊔ T ⊓ T' ⊓ Q).pow κ ⊓ Y) ((K ⊔ K').pow κ ⊔ Y') ≤
      ((rk B + rk Q) * (exc T K * exc T' K') + exc X (K ⊔ B) * exc T' K' + exc T K * exc X' (K' ⊔ B)) * exc Y Y' := by
  obtain ⟨⟨t, _, x, _, q, k, b⟩, ⟨t', x', k', b'⟩, ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _⟩, _, _⟩ := h
  have e₀ := exc_inf_pow_eq_mul ha hb (Y := Y) (Y' := Y') t k t' k' (by sites) (by sites)
  have e₁ := exc_inf_pow_eq_mul ha hb (Y := Y) (Y' := Y') x (𝒜.sup k b) t' k' (by sites) (by sites)
  have e₂ := exc_inf_pow_eq_mul ha hb (Y := Y) (Y' := Y') t k x' (ℬ.sup k' b') (by sites) (by sites)
  have e₃ := exc_inf_pow_eq_mul ha hb (Y := Q.pow κ ⊓ Y) (Y' := pow κ ⊥ ⊔ Y') t k t' k' (by sites) (by sites)
  have e₄ := exc_inf_pow_eq_mul ha hb (Y := pow κ ⊤ ⊓ Y) (Y' := B.pow κ ⊔ Y') t k t' k' (by sites) (by sites)
  rw [sup_right_comm K] at e₁
  rw [← sup_assoc K] at e₂
  rw [ha.excess_mul_right_of_indep q 𝒜.bot (by sites), ← inf_assoc, ← Lin.Sub.pow_inf, Lin.Sub.pow_bot, bot_sup_eq, excess_bot₂] at e₃
  rw [ha.excess_mul_right_of_indep 𝒜.top b (by sites), ← sup_assoc, ← Lin.Sub.pow_sup, Lin.Sub.pow_top, top_inf_eq, excess_of_ge₂ (le_top (a := B)), rk_top,
    Nat.card_unique, Nat.cast_one] at e₄
  rw [ha.sup_right (by in_class) (by in_class) (by sites) (by sites), ha.sup_right (by in_class) (by in_class) (by sites) (by sites)]
  have l := excess_sub_le (w := (X ⊓ T').pow κ ⊓ Y ⊔ (T ⊓ X').pow κ ⊓ Y) (x := (T ⊓ T').pow κ ⊓ Y) (y := (K ⊔ K').pow κ ⊔ Y')
    (z := (K ⊔ K' ⊔ B).pow κ ⊔ Y') (sup_le (by gcongr) (by gcongr)) (sup_le_sup_right (Lin.Sub.pow_mono le_sup_left) _)
  refine (excess_sup_le₂ ..).trans ?_
  linarith [excess_sup_le₂ ((X ⊓ T').pow κ ⊓ Y) ((T ⊓ X').pow κ ⊓ Y) ((K ⊔ K' ⊔ B).pow κ ⊔ Y')]

theorem fails {K K' B : U → N.Sub Unit} [Inhabited U] {r : ℝ} (n : R.Countable) (h : ∀ u, Terms R S S' 𝒜 ℬ T T' X X' Q (K u) (K' u) (B u))
    (p : 0 < r) (e : ∀ u, exc T (K u) * exc T' (K' u) = r)
    (jets : ∀ u, (rk (B u) + rk Q) * r + exc X (K u ⊔ B u) * exc T' (K' u) + exc T (K u) * exc X' (K' u ⊔ B u) ≤ (1 - c) * r)
    (dense : exc (T ⊓ T') (X ⊓ T' ⊔ T ⊓ X' ⊔ T ⊓ T' ⊓ Q) ≤ c / 2 * (Fintype.card U * r)) :
    Fails (S ∪ S') (T ⊓ T') (fun u => K u ⊔ K' u) r (c / 2) := by
  have o u : On (S ∪ S') (T ⊓ T') ∧ On (S ∪ S') (K u ⊔ K' u) := by obtain ⟨_, _, _, _, _, _⟩ := (h u).frames; constructor <;> sites
  have k {κ : Type} [Finite κ] {Y Y' : N.Sub κ} u (o : On (S ∪ S')ᶜ Y) (o' : On (S ∪ S')ᶜ Y') :
      exc ((T ⊓ T').pow κ ⊓ Y) ((K u ⊔ K' u).pow κ ⊔ Y') = r * exc Y Y' := by
    obtain ⟨⟨t, -, -, -, -, k, -⟩, ⟨t', -, k', -⟩, ⟨_, _, _, _, _, _⟩, -⟩ := h u
    rw [exc_inf_pow_eq_mul ha hb t k t' k' (by sites) (by sites), e]
  obtain ⟨⟨_, _, _, _, _, -⟩, -, ⟨-, s, _, -, _, -⟩, ⟨_, _, _, -⟩, _, _⟩ := h default
  refine ⟨p, (o default).1, (o · |>.2), fun u _ _ y y' => by simpa using k u y y', fun {κ _ Y Y'} y y' => ?_⟩
  wlog f : On Rᶜ Y ∧ On Rᶜ Y' generalizing Y Y'
  · obtain ⟨A, l, a, z⟩ := On.exists_countable ((On _).prod y y')
    obtain ⟨g, f, d⟩ := exists_copy (n.mono s) a n (Set.subset_compl_iff_disjoint_left.1 l)
    have z₁ : On A Y := map_fst_prod Y Y' ▸ (On A).map z
    have z₂ : On A Y' := map_snd_prod Y Y' ▸ (On A).map z
    have := @this (perm g Y) (perm g Y') (by sites) (by sites) ⟨by sites, by sites⟩
    rw [← (perm g).excess_hom_eq (Lin.Sub.right ..)]
    generalize T ⊓ T' = Z at o this ⊢
    simpa [On.fixed (o default).1 f, fun u => ((perm g).map_sup ..).symm.trans (On.fixed (o u).2 f)] using this
  obtain ⟨f, f'⟩ := f
  refine le_trans ?_ (le_excess_cokernel_of_small_jets _ ((X ⊓ T' ⊔ T ⊓ X' ⊔ T ⊓ T' ⊓ Q).pow κ ⊓ Y ⊔ Y') _)
  have l : X ⊓ T' ⊔ T ⊓ X' ⊔ T ⊓ T' ⊓ Q ≤ T ⊓ T' := sup_le (sup_le (by gcongr) (by gcongr)) inf_le_left
  have w {A : N.Sub Unit} (a : 𝒜 A) (o : On R A) : exc (A.pow κ ⊓ Y) Y' = rk A * exc Y Y' := by
    simpa using ha.excess_mul_right_of_indep (Y := Y) (Y' := Y') a 𝒜.bot (by sites)
  rw [excess_sup_eq_sub_of_le₂ (inf_le_inf_right Y (Lin.Sub.pow_mono l)), w (by in_class) (by sites), w (by in_class) (by sites)]
  refine le_trans ?_ (sub_le_sub_right (sum_le_sum (f := fun _ => c * r * exc Y Y') fun u _ => ?_) _)
  · rw [sum_const, card_univ, nsmul_eq_mul]; rw [excess_of_ge₂ l] at dense
    linarith [mul_le_mul_of_nonneg_right dense (exc_nonneg Y Y')]
  · grw [k u y y', excess_sup_le₂, excess_eq_zero₂.2 (le_sup_right (b := Y')), (h u).excess_failing_product_le ha hb f f', e]
    linarith [mul_le_mul_of_nonneg_right (jets u) (exc_nonneg Y Y')]

end
end SteinbergRankThree.CoordinateGeneration.Modules
