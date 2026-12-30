import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.GeneralPosition
import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.SimpleLinks

noncomputable section
namespace GaussianFoundations.Points.Construction.Recording
open Finset Lin.Sub Maass Function
variable {L : Lin} [World L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {n k K K' : ℕ} {C ε ε' : ℝ} (h : HardFlag L C n)

structure Ends where
  S : Set Site
  (A B : Fin h.R → Set Site)
  pos : 0 < C
  on_H : h.partition.In (On S)
  on_F (u) : On S (h.F u)
  roomA (i) : ¬(A i).Countable
  roomB (j) : ¬(B j).Countable
  apart (i j) : Disjoint (A i ∪ B j) S
  across (i j) : Disjoint (A i) (B j)
  disjoint : Pairwise fun i j => Disjoint (B i) (B j)

def hat (i : Fin h.R) (T : Fin h.R → L.Map ι κ) : L.Map ι κ := op h.partition fun π => T (π i)

def matched (i : Fin h.R) (U : Fin h.R → L.Sub ι) : L.Sub ι := h.partition.mix fun π => U (π i)

theorem rk_projAlong_sub {Z E Z' E' : L.Sub Unit} (c : IsCompl Z E) (c' : IsCompl Z' E') (d : dist E E' ≤ rk (Z ⊓ E') + exc ⊤ (Z ⊔ E')) :
    rk (projAlong c - projAlong c').range ≤ 2 * dist Z Z' := by
  have l : Z ⊓ Z' ⊔ E ⊓ E' ≤ (projAlong c - projAlong c').ker := sup_le
    (fun x m => by simp [(projAlong_eq_self c).2 m.1, (projAlong_eq_self c').2 m.2]) fun x m => by simp [(projAlong_eq_zero c).2 m.1, (projAlong_eq_zero c').2 m.2]
  have a := (excess_mono₃ le_rfl l).trans (excess_sup_sup Z E ..)
  have b := add_le_add (excess_inf_right_le Z Z' E') (excess_sup_right_le Z' Z E')
  rw [c'.inf_eq_bot, c'.sup_eq_top, excess_bot₂, ← dist_eq_excess_add_excess] at b
  rw [c.sup_eq_top, excess_of_ge₂ inf_le_left, excess_of_ge₂ inf_le_left, ← excess_eq_rank_sub_rank_inf₂, ← excess_eq_rank_sub_rank_inf₂] at a
  rw [Lin.Map.rk_image]; linarith [excess_le_dist₂ Z Z', excess_le_dist₂ E E']

namespace Ends
variable {h} (e : Ends h) {F : Flag (L.Sub Unit)} {i j : Fin h.R} {φ ψ : Flag (L.Sub Unit) → Fin h.R → ℝ}

abbrev Pair (i j : Fin h.R) : Class L := On (e.A i ∪ e.B j)

theorem off {X : L.Sub ι} : e.Pair i j X → h.partition.Off X := e.on_H.off_of_disjoint (e.apart i j)

theorem hat_comp {T : Fin h.R → L.Map ι κ} (o : ∀ j, (e.Pair i j).HasMap (T j)) (U : Fin h.R → L.Map κ μ) :
    (hat h i fun j => (U j).comp (T j)) = (hat h i U).comp (hat h i T) := op_comp (fun _ => e.off (o _)) _

theorem image_hat {T : Fin h.R → L.Map ι κ} (o : ∀ j, (e.Pair i j).HasMap (T j)) {U : Fin h.R → L.Sub ι} (u : ∀ j, e.Pair i j (U j)) :
    (hat h i T).image (matched h i U) = matched h i fun j => (T j).image (U j) := image_op (fun _ => e.off (o _)) _ fun _ => e.off (u _)

theorem bias_exact (F) {T : Fin h.R → L.Map ι κ} (o : ∀ j, (e.Pair i j).HasMap (T j)) {U : Fin h.R → L.Sub ι} (u : ∀ j, e.Pair i j (U j)) :
    bias F (matched h i U) ≤ bias F (matched h i fun j => U j ⊓ (T j).ker) + bias F (matched h i fun j => (T j).image (U j)) + lag F (hat h i T) := by
  rw [← e.image_hat o u]; unfold matched
  rw [Partition.mix_inf, ← ker_op fun _ => e.off (o _)]; exact Recording.bias_exact ..

section
variable {U V : Fin h.R → L.Sub Unit} (u : ∀ j, e.Pair i j (U j)) (v : ∀ j, e.Pair i j (V j)) (c : ∀ j, IsCompl (U j) (V j))
include u v c

theorem isCompl : IsCompl (matched h i U) (matched h i V) := .of_eq ((Partition.mix_inf ..).symm.trans (by simp [(c _).inf_eq_bot]))
  ((Partition.mix_sup _ (fun _ => e.off (u _)) fun _ => e.off (v _)).symm.trans (by simp [(c _).sup_eq_top]))

theorem projAlong_matched : projAlong (e.isCompl u v c) = hat h i fun j => projAlong (c j) := Lin.Map.ext fun x => by
  simp [projAlong_eq_iff, matched, hat, mem_mix, proj_op fun π : Equiv.Perm _ => e.off (hasMap_projAlong (c (π i)) (u _) (v _))]

end

structure Good (F : Flag (L.Sub Unit)) : Prop where
  off (i u) : On (e.A i)ᶜ (F u)
  lowers (i : Fin h.R) (T : Fin h.R → L.Map Unit Unit) : (∀ j, (e.Pair i j).HasMap (T j)) → Lowers F (C / √h.R) (hat h i T)

def Small (K : ℕ) (ε : ℝ) (φ : Flag (L.Sub Unit) → Fin h.R → ℝ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (T : σ → Fin h.R → L.Map Unit Unit), Fintype.card σ ≤ K ∧ (∀ s j, (On (e.B j)).HasMap (T s j)) ∧
    ∀ F, e.Good F → ∀ i, φ F i ≤ ∑ s, lag F (hat h i (T s)) + C / √h.R * ε

variable {e}

theorem Small.add (a : e.Small K ε φ) (b : e.Small K' ε' ψ) : e.Small (K + K') (ε + ε') fun F i => φ F i + ψ F i := by
  obtain ⟨σ, _, T, k, o, l⟩ := a
  obtain ⟨σ', _, T', k', o', l'⟩ := b
  exact ⟨σ ⊕ σ', inferInstance, Sum.elim T T', by simp; omega, Sum.forall.2 ⟨o, o'⟩, fun F g i => by simp; linarith [l F g i, l' F g i]⟩

theorem Small.card_le (a : e.Small K ε φ) (l : K ≤ K') : e.Small K' ε φ := let ⟨σ, f, T, k, o⟩ := a; ⟨σ, f, T, k.trans l, o⟩

theorem Small.mono (a : e.Small K ε φ) (l : ∀ F, e.Good F → ∀ i, ψ F i ≤ φ F i + C / √h.R * (ε' - ε)) : e.Small K ε' ψ :=
  let ⟨σ, f, T, k, o, l'⟩ := a
  ⟨σ, f, T, k, o, fun F g i => by linarith [l F g i, l' F g i]⟩

namespace Good
variable (g : e.Good F)
include g

theorem flagCovariance_hat_left_eq_zero {T : L.Map ι κ} (o : (On (e.A i)).HasMap T) : lag F (hat h i fun _ => T) = 0 := by
  rw [hat, op_const]; exact flagCovariance_eq_zero_of_indep fun u => ⟨_, o, g.off i u⟩

theorem bias_left {X : L.Sub ι} (o : On (e.A i) X) : bias F (matched h i fun _ => X) = 0 := by
  rw [matched, Partition.mix_const _ (e.off (j := i) (On.inl o))]; exact bias_indep fun u => ⟨_, o, g.off i u⟩

theorem flagCovariance_hat_sum_le {σ : Type} [Fintype σ] {l : σ → L.Map Unit κ} {r : σ → L.Map ι Unit} {T : σ → Fin h.R → L.Map Unit Unit}
    (ol : ∀ s, (On (e.A i)).HasMap (l s)) (or : ∀ s, (On (e.A i)).HasMap (r s)) (o : ∀ s j, (On (e.B j)).HasMap (T s j)) :
    lag F (hat h i fun j => ∑ s, ((l s).comp (T s j)).comp (r s)) ≤ ∑ s, lag F (hat h i (T s)) := by
  rw [hat, op_sum]; refine (flagCovarianceLag_sum_le ..).trans (sum_le_sum fun s _ => ?_)
  change lag F (hat h i fun j => ((l s).comp (T s j)).comp (r s)) ≤ _
  rw [e.hat_comp fun _ => On.inl (or s), e.hat_comp fun j => On.inr (o s j)]
  grw [flagCovariance_comp_le, flagCovariance_comp_le]; simp [g.flagCovariance_hat_left_eq_zero, ol, or]

theorem flagCovariance_hat_le_of_rk_sub_le {T U : Fin h.R → L.Map Unit Unit} (t : ∀ j, (e.Pair i j).HasMap (T j)) (u : ∀ j, (e.Pair i j).HasMap (U j))
    (r : ∀ j, rk (T j - U j).range ≤ ε) : lag F (hat h i T) ≤ lag F (hat h i U) + C / √h.R * ε := by
  have o (j) := (t j).sub (u j)
  have := e.pos
  rw [show hat h i T = hat h i U + hat h i fun j => T j - U j by simp [hat, ← op_add]]
  grw [flagCovariance_add_le, (g.lowers i _ o).flagCovarianceLag_le (by positivity)]; gcongr
  rw [Lin.Map.range, ← h.partition.mix_top]; erw [e.image_hat o fun _ => Class.top _]
  exact (Partition.rk_mix _ fun _ => e.off ((o _).image (Class.top _))).trans_le (Partition.mean_le _ fun _ _ => r _)

end Good

variable (e)

theorem small_matrix {T : Fin h.R → L.Map κ κ} (o : ∀ j, (On (e.B j)).HasMap (T j)) (c : Nat.card κ ≤ K) : e.Small (K * K) 0 fun F i => lag F (hat h i T) := by
  classical
  have := Fintype.ofFinite κ
  let inj (a : κ) : L.Map Unit κ := .ofMat (.of fun x b => if b = a then x () else 0)
  let pr (a : κ) : L.Map κ Unit := .ofMat (.pull fun _ => a)
  have t (s : κ × κ) (j) : (On (e.B j)).HasMap ((pr s.1).comp ((T j).comp (inj s.2))) := .comp (.ofMat _) ((o j).comp (.ofMat _))
  refine ⟨κ × κ, inferInstance, _, by simpa using Nat.mul_le_mul c c, t, fun F g i => ?_⟩
  rw [mul_zero, add_zero]
  convert g.flagCovariance_hat_sum_le (i := i) (l := (inj ·.1)) (r := (pr ·.2)) (fun _ => .ofMat _) (fun _ => .ofMat _) t with j
  ext x a
  conv_lhs => rw [show x = ∑ b, inj b (pr b x) by ext; simp [inj, pr], map_sum]
  simp [Fintype.sum_prod_type, inj, pr]

variable (sw : (Neutral : Class L).HasSwaps) (pos : 0 < ε) (big : 1 ≤ k * ε ^ 2)
include sw pos big

theorem exists_small_compl {U : Fin h.R → Fin h.R → L.Sub Unit} (o : ∀ i j, e.Pair i j (U i j)) (r : ∀ i j, rk (U i j) = rk (U i i)) :
    ∃ E : Fin h.R → Fin h.R → L.Sub Unit, (∀ i j, e.Pair i j (E i j)) ∧ (∀ i j, IsCompl (U i j) (E i j)) ∧
      e.Small k (8 * ε) fun F i => -bias F (matched h i (E i)) := by
  obtain ⟨x, H⟩ := exists_position sw e.roomA e.roomB o pos big r
  choose Q E₀ oQ oE rE H using H
  let Θ (i j) := op (Q i) fun s => ((x s).l i).comp ((x s).r j)
  replace H (i j) : Injective (Θ i j) ∧ rk ((Θ i j).image (U i j) ⊓ E₀ i) ≤ 4 * ε := H i j
  have oΘ (i j) : (e.Pair i j).HasMap (Θ i j) :=
    .sum fun s _ => .comp (.comp (On.inl ((x s).left i)) (On.inr ((x s).right j))) (On.inl (hasMap_proj _ (oQ i) s))
  have room (i j) : ¬(e.A i ∪ e.B j).Countable := by simp [e.roomA]
  have o₁ (i j) := (oΘ i j).preimage (On.inl (oE i))
  have im (i j) : (Θ i j).image ((Θ i j).preimage (E₀ i)) = E₀ i := by
    rw [Lin.Map.image_preimage, (Θ i j).surjective_iff.1 (((Θ i j).injective_iff_surjective rfl).1 (H i j).1), top_inf_eq]
  have r₁ (i j) : rk ((Θ i j).preimage (E₀ i)) = 1 - rk (U i j) := by rw [← (Θ i j).rk_image_eq _ (H i j).1, im, rE, r i j]
  choose E oE' c d using fun i j => exists_compl sw (room i j) (o i j) (o₁ i j)
  refine ⟨E, oE', c, Fin k, inferInstance, fun s => (x s).r, by simp, fun s => (x s).right, fun F g i => ?_⟩
  choose θ oθ iθ eθ rθ using fun j => exists_auto sw (room i j) (oE' i j) (o₁ i j) (by simpa [r₁, eq_sub_iff_add_eq'] using rk_add_of_isCompl (c i j))
  have b₁ := bias_image_le F (matched h i (E i)) (T := hat h i θ) (injective_op (fun _ => e.off (oθ _)) fun _ => iθ _)
  have b₂ := bias_image_le F (matched h i fun j => (Θ i j).preimage (E₀ i)) (T := hat h i (Θ i)) (injective_op (fun _ => e.off (oΘ i _)) fun _ => (H i _).1)
  simp only [e.image_hat oθ (oE' i), e.image_hat (oΘ i) (o₁ i), eθ, im, g.bias_left (oE i)] at b₁ b₂
  have l₁ := g.flagCovariance_hat_le_of_rk_sub_le (ε := 8 * ε) oθ (fun _ => .one) fun j => (rθ j).trans <| (excess_le_dist₂ ..).trans <| (d i j).trans <| by
    have := (H i j).2
    rw [← Lin.Map.image_inf_preimage, Lin.Map.rk_image_eq _ _ (H i j).1] at this
    simp only [excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one]
    linarith [rk_sup_add_inf (U i j) ((Θ i j).preimage (E₀ i)), r₁ i j]
  have l₂ : lag F (hat h i (Θ i)) ≤ _ := g.flagCovariance_hat_sum_le (fun s => (x s).left i) (hasMap_proj _ (oQ i)) fun s => (x s).right
  rw [g.flagCovariance_hat_left_eq_zero .one] at l₁; linarith

theorem small_bias {U : Fin h.R → Fin h.R → L.Sub κ} (o : ∀ i j, e.Pair i j (U i j)) (r : ∀ i j, rk (U i j) = rk (U i i)) :
    e.Small (Nat.card κ * k) (Nat.card κ * (8 * ε)) fun F i => bias F (matched h i (U i)) := by
  cases isEmpty_or_nonempty κ
  · exact ⟨Empty, inferInstance, nofun, by simp, nofun, fun F _ i => (bias_indep (by simp [show matched h i (U i) = ⊥ by ext x; simp [Subsingleton.elim x 0]])).trans_le (by simp)⟩
  obtain ⟨N, n, u⟩ := exists_on_family fun p : _ × _ => U p.1 p.2
  choose Φ p oΦ using fun i => exists_packing (L := L) (room_diff (e.roomA i) n) κ
  have ind (i j) : Indep (U i j) (Φ i) := On.indep (u (i, j)) (oΦ i) Set.disjoint_sdiff_right
  have a (i) : On (e.A i) (Φ i) := On.mono (oΦ i) sdiff_le
  obtain ⟨E, oE, c, σ, _, T, card, oT, l⟩ := e.exists_small_compl sw pos big (fun i j => (e.Pair i j).pack (On.inl (a i)) (o i j))
    fun i j => by rw [(p i).rk_pack (ind i j), (p i).rk_pack (ind i i), r]
  refine ⟨Fin (Nat.card κ) × σ, inferInstance, (T ·.2), by simpa using card, (oT ·.2), fun F g i => ?_⟩
  have off := e.off (j := i) (On.inl (a i))
  have c := e.isCompl (fun j => (e.Pair i j).pack (On.inl (a i)) (o i j)) (oE i) (c i)
  have b := (flagCovarianceLag_nonneg ..).trans (flagCovariance_projAlong_le F c)
  rw [matched, Partition.mix_pack _ off fun _ => e.off (o i _), bias_pack (p i) (Partition.In.mix (P := Apart (Φ i)) (fun π => (off π).symm) fun _ => ind i _)
    fun u => Indep.symm ⟨_, a i, g.off i u⟩] at b
  have := (inv_mul_le_iff₀ (c := (Nat.card κ : ℝ)) (b := bias F (matched h i (U i))) (by simp)).1 (le_trans (by unfold matched at *; linarith) (l F g i))
  simp [Fintype.sum_prod_type]; linarith

theorem exists_small_proj {Z : Fin h.R → Fin h.R → L.Sub Unit} (o : ∀ i j, e.Pair i j (Z i j)) (s : Simple K ε' e.A e.B Z) :
    ∃ (E : Fin h.R → Fin h.R → L.Sub Unit) (c : ∀ i j, IsCompl (Z i j) (E i j)), (∀ i j, e.Pair i j (E i j)) ∧
      e.Small (K * k + K * k + K * K + k) ((16 * K + 8) * ε + 2 * ε') fun F i => lag F (hat h i fun j => projAlong (c i j)) := by
  obtain ⟨κ, _, f, X, Y, a, b, card, oX, oY, H⟩ := s
  choose d ra rb using H
  have room (i j) : ¬(e.A i ∪ e.B j).Countable := by simp [e.roomA]
  have oXY (i j) : e.Pair i j (X i ⊓ Y j) := (On _).inf (On.inl (oX i)) (On.inr (oY j))
  choose Y' oY' cY _ using fun j => exists_compl sw (e.roomB j) (oY j) (oY j)
  have oq (j) := hasMap_projAlong (cY j).symm (oY' j) (oY j)
  have s₁ := e.small_bias sw pos big (U := fun i j => (projAlong (cY j).symm).image (X i)) (fun i j => Class.HasMap.image (On.inr (oq j)) (On.inl (oX i)))
    (by simp [Lin.Map.rk_image, excess_eq_rank_sub_rank_inf₂, ra])
  have s₂ := e.small_bias sw pos big (U := fun i j => X i ⊓ Y j ⊓ ker f) (fun i j => (On _).inf (oXY i j) (by in_class))
    (by simp [fun X : L.Sub κ => eq_sub_of_add_eq (rk_exact f X), ra, rb])
  have oZ (i j) : e.Pair i j ((X i ⊓ Y j).map f) := (On _).map (oXY i j)
  obtain ⟨E', oE', c', s₃⟩ := e.exists_small_compl sw pos big oZ (by simp [rb])
  choose E oE c dE using fun i j => exists_compl sw (room i j) (o i j) (oE' i j)
  refine ⟨E, c, oE, Small.card_le (((s₁.add s₂).add (e.small_matrix oq card)).add s₃ |>.mono fun F g i => ?_) (by gcongr)⟩
  have b₁ := e.bias_exact F (i := i) (fun j => On.inr (oq j)) fun _ => On.inl (oX i)
  have b₂ := e.bias_exact F (T := fun _ => .ofMat f) (fun _ => .ofMat f) (oXY i)
  simp only [g.bias_left (oX i), g.flagCovariance_hat_left_eq_zero (.ofMat f), ker_projAlong, Lin.Map.preimage_ofMat, Lin.Map.image_ofMat] at b₁ b₂
  have b₃ := flagCovariance_projAlong_le F (e.isCompl (oZ i) (oE' i) (c' i))
  rw [e.projAlong_matched (oZ i) (oE' i) (c' i)] at b₃
  have b₄ := g.flagCovariance_hat_le_of_rk_sub_le (ε := 2 * ε') (fun j => hasMap_projAlong (c i j) (o i j) (oE i j)) (fun j => hasMap_projAlong (c' i j) (oZ i j) (oE' i j))
    fun j => (rk_projAlong_sub _ _ (dE i j)).trans (by linarith [d i j])
  have := e.pos
  linarith [show C / √h.R * (Nat.card κ * ε) ≤ C / √h.R * (K * ε) by gcongr]

end Ends
end GaussianFoundations.Points.Construction.Recording
