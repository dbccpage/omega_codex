import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Poles
import Gln.GaussianModel.RankTwo.BaseChange.Slopes.Gauge

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Hulls RankTwoForms.Slopes
variable {Ω : Lin} [Tensor Ω] {A G K S S' X Y Q : Ω.Sub Unit} {θ e x y w w' u v m ε Λ : ℝ}

theorem excess_inf_indep (i : Indep X Q) (j : Indep Y Q) : exc (X ⊓ Q) Y = exc X Y * rk Q := by
  simpa [inf_comm Y, excess_inf_right_of_le₂] using excess_inf_pow₃ i j

theorem excess_sup_left_of_le (l : A ≤ Y) (X : Ω.Sub Unit) : exc (X ⊔ A) Y = exc X Y := by simp [exc, sup_assoc, l]

variable [Complete Ω] {V : Variety Ω} {ξ : V.Cl}

structure Inverse (ξ : V.Cl) (A K S S' : Ω.Sub Unit) (θ e : ℝ) : Prop where
  knife : V.Sheaf K
  const : V.const S
  sheaf : V.Sheaf S'
  le : S' ≤ S
  inside : S' ≤ K ⊔ A
  near : exc S S' ≤ θ
  spans : exc K (S ⊔ A) ≤ θ
  height : ξ ⬝ V.poles S' ≤ e

theorem Tilted.copy (h : Tilted ξ u v m Y) (g) : Tilted ξ u v m (perm g Y) := fun X x => by
  simpa [← (perm g).excess_hom_eq _ Y, ← (perm g).excess_hom_eq Y] using h _ (x.perm g⁻¹)

theorem poles_inf_le (n : Nef ξ) (c : V.const S) (x : V.Sheaf X) : ξ ⬝ V.poles (S ⊓ X) ≤ ξ ⬝ V.poles X - ξ ⬝ V.poles (S ⊔ X) := by
  simpa [poles_const c, le_sub_iff_add_le] using poles_submod n (.const c) x

theorem Tilted.le_poles (t : Tilted ξ u v x K) (n : Nef ξ) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (h : V.Sheaf K) (g : V.Sheaf G) (i : Indep G K) (z : V.Sheaf X)
    (lo : G ≤ X) (hi : X ≤ G ⊔ K) : (1 - rk K) * (ξ ⬝ V.poles G) + (1 - rk G) * x ≤ ξ ⬝ V.poles X + v * exc K X := by
  obtain ⟨R, T, -, cT, d, oG, oK⟩ := i.exists_countable
  obtain ⟨Q, c, o, q⟩ := V.polarised_const_rich.exists_isCompl_off (V.old g.field) cT (On.compl oG d.symm)
  have j := On.indep_compl oK o
  have r : rk Q = 1 - rk G := by have := rk_sup_add_inf G Q; simp [q.sup_eq_top, q.inf_eq_bot] at this; linarith
  have k := h.inf (.const c)
  have eq : X ⊔ K ⊓ Q = G ⊔ K := by
    have s := i.symm.inf_sup j
    rw [q.sup_eq_top, inf_top_eq] at s
    order
  have s := poles_submod n z k
  have b := t.mul_le n u0 v0 h.field c j (z.inf k)
  rw [eq, poles_sup g h i, poles_inf_const h c j, dot_add, dot_smul, dot_smul, dot_smul, r] at s
  rw [excess_eq_zero₂.2 (by order), excess_inf_self₂, r] at b
  linear_combination s + b + v * excess_mono₃ (inf_le_left (a := K) (b := Q)) (le_refl X)

namespace Inverse
variable (h : Inverse ξ A K S S' θ e)
include h

theorem copy (g) : Inverse ξ (perm g A) (perm g K) (perm g S) (perm g S') θ e :=
  ⟨h.knife.perm g, V.const.perm_mem g h.const, h.sheaf.perm g, by simpa using h.le, by simpa using (perm g).mono h.inside, by simpa using h.near,
    by simpa only [← Hom.map_sup, Emb.excess_hom_eq] using h.spans, by simpa using h.height⟩

theorem exists_section (n : Nef ξ) (a : V.field A) : ∃ T T', Inverse ξ A K T T' θ e ∧ A ⊓ T = ⊥ := by
  obtain ⟨T, c, l, z, s, -⟩ := V.polarised_const_rich.exists_compl_in (V.old a) h.const
  refine ⟨T, T ⊓ S', ⟨h.knife, c, (Sheaf.const c).inf h.sheaf, inf_le_left, inf_le_right.trans h.inside, by grw [excess_self_inf₃, l, h.near], ?_, ?_⟩, z⟩
  · exact (excess_mono₃ le_rfl (s ▸ by order)).trans h.spans
  · linarith [poles_inf_le n c h.sheaf, poles_nonneg n (T ⊔ S'), h.height]

theorem excess_sup_le_add_self (l : A ≤ G) : exc K (G ⊔ S') ≤ θ + θ := by grw [excess_triangle₄ K (S ⊔ A), h.spans, l, sup_comm G, excess_sup_right_le, h.near]

theorem poles_le (n : Nef ξ) (w1 : 0 ≤ w') (w0 : 0 ≤ w) (t : Tilted ξ w' w x K) (g : V.Sheaf G) (l : A ≤ G) (i : Indep G K) :
    ξ ⬝ V.poles (G ⊓ S') + (1 - rk G) * x ≤ rk K * (ξ ⬝ V.poles G) + e + 2 * w * θ := by
  linear_combination poles_submod n g h.sheaf + t.le_poles n w1 w0 h.knife g i (g.sup h.sheaf) le_sup_left (by have := h.inside; order) +
    w * h.excess_sup_le_add_self l + h.height

theorem exc_sup_sup_le₃ : exc (S ⊔ A) (K ⊔ A) ≤ θ := by grw [excess_sup_left_of_le le_sup_right, ← h.inside, h.near]

theorem exc_inf_left_le (z : A ⊓ S = ⊥) (l : A ≤ G) (i : Indep G K) (j : Indep (Y ⊔ A) K) (a : Indep Y A) (s : Indep Y S) :
    exc (G ⊓ S') Y ≤ exc G (Y ⊔ A) * rk K + θ := by
  have e : S ⊓ (Y ⊔ A) ≤ Y := by simpa [inf_comm S] using (sup_pow_inf a s z).trans_le inf_le_left
  have t := excess_triangle₄ ((S ⊔ A) ⊓ G) ((K ⊔ A) ⊓ G) (Y ⊔ A)
  grw [excess_inf_right_le, h.exc_sup_sup_le₃, inf_comm (K ⊔ A), ← inf_sup_assoc_of_le _ l, excess_sup_left_of_le le_sup_right, excess_inf_indep i j] at t
  grw [add_comm, ← t, h.le, ← le_sup_left (a := S), inf_comm G, ← excess_inf_right_of_le₂ (inf_le_left (a := S)) (Y ⊔ A), e]

theorem exc_inf_inf_le₃ (l : A ≤ G) (i : Indep G K) (j : Indep (Y ⊔ A) K) : exc (Y ⊓ S) (G ⊓ S') ≤ exc Y G * rk K + 2 * θ := by
  have t := excess_triangle₄ ((S ⊔ A) ⊓ (Y ⊔ A)) ((K ⊔ A) ⊓ (Y ⊔ A)) G
  grw [excess_inf_right_le, h.exc_sup_sup_le₃, inf_comm (K ⊔ A), ← inf_sup_assoc_of_le K le_sup_right, excess_sup_left_of_le l, excess_inf_indep j i, excess_sup_left_of_le l] at t
  linarith [excess_inf_le₂ (Y ⊓ S) G S', excess_mono₃ (inf_le_right (a := Y) (b := S)) (le_refl S'), h.near,
    excess_mono₃ (show Y ⊓ S ≤ (S ⊔ A) ⊓ (Y ⊔ A) by order) (le_refl G)]

theorem raisesSlopes_quotient (n : Nef ξ) (a : V.field A) (i : Indep K A) (k0 : 0 < rk K) (w1 : 0 ≤ w') (w0 : 0 ≤ w) (t : Tilted ξ w' w (rk K * (y - ε)) K)
    (e0 : 0 ≤ ε) (small : e + (2 * w + 4 * Λ) * θ ≤ 2 * ε * rk K * (1 - rk A)) : RaisesSlopes ξ A y Λ (3 * ε) := by
  intro Y G u v m ⟨u0, u1⟩ ⟨v0, v1⟩ f iY H g l
  wlog m0 : 0 ≤ m generalizing m
  · have := @this 0 (fun X _ => by have := poles_nonneg n X; have := exc_nonneg X Y; have := exc_nonneg Y X; positivity) le_rfl
    nlinarith [show rk A ≤ 1 by simpa using rk_le_card A]
  have m1 : m ≤ Λ := (H ⊥ (.const (by simp))).trans <| by
    simpa [poles_const (V := V) (C := ⊥), excess_eq_zero₂.2] using (mul_le_of_le_one_right v0 (by simpa using rk_le_card Y)).trans v1
  obtain ⟨K', S, S', h, t, z, iK, iS, iG, r⟩ : ∃ K' S S', Inverse ξ A K' S S' θ e ∧ Tilted ξ w' w (rk K * (y - ε)) K' ∧ A ⊓ S = ⊥ ∧
      (Indep Y K' ∧ Indep A K') ∧ Indep Y S ∧ Indep G K' ∧ rk K' = rk K := by
    obtain ⟨S, S', h, z⟩ := h.exists_section n a
    obtain ⟨U, T, -, cT, dis, oU, oA⟩ := (show Indep (Y.prod K) A by indep).exists_countable
    obtain ⟨R, cR, oY, oG⟩ := Sys.exists_sites Y G
    obtain ⟨σ, fix, o⟩ := exists_keeping cT cR (S.prod K)
    replace oU := On.compl oU dis.symm
    rw [Lax.map_prod] at o
    rw [class_prod_iff] at o oU
    have fA := On.fixed oA fix; have oK := off_of_keeping fix oU.2 o.2
    exact ⟨_, _, _, fA ▸ h.copy σ, t.copy σ, by simpa [fA] using congr(perm σ $z), ⟨On.indep_compl oY oK, fA ▸ i.symm.perm σ⟩,
      On.indep (On.inter oU.1 oY) o.1 (by grind), On.indep_compl oG oK, by simp⟩
  have e₁ := h.exc_inf_left_le z l iG (iK.1.sup_left iK.2) iY iS
  have e₂ := h.exc_inf_inf_le₃ l iG (iK.1.sup_left iK.2)
  have p := h.poles_le n w1 w0 t g l iG
  have rS : (1 - rk A) * rk K' - θ ≤ rk S := by
    have s := h.spans
    rw [← excess_sup_left_of_le le_sup_right, excess_eq_rank_sub_rank_inf₂] at s
    linarith [rk_mono (inf_le_right (a := K' ⊔ A) (b := S ⊔ A)), rk_sup_le S A, iK.2.symm.rk_sup]
  have θ0 := (exc_nonneg ..).trans h.near
  rw [r] at e₁ e₂ p rS
  refine le_of_mul_le_mul_left ?_ k0
  linear_combination H.mul_le n u0 v0 f h.const iS (g.inf h.sheaf) + m * rS + u * e₁ + v * e₂ + p + small + θ * (m1 + u1 + 2 * v1) + rk K * ε * rk_mono l

end Inverse
end SteinbergRankThree.Hodge.Variety
