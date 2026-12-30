import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Hull
import Gln.GaussianModel.RankTwo.Foundations.Weights.Basic
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub
variable {L : Lin} {ι κ P : Type} [Finite ι] [Finite κ]

def Flat [Sited L] (Q : L.Sub Unit) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Indep X Q → rk (X ⊓ Q.pow ι) = rk X * rk Q

theorem flat_of_tensor [Tensor L] (Q : L.Sub Unit) : Flat Q := fun _ _ _ => rk_inf_pow

variable [Sited L] {Q N G G' : L.Sub Unit} {X Y Z : L.Sub ι} {S : Set Site}

namespace Flat
variable (q : Flat Q)
include q

protected theorem perm (g) : Flat (perm g Q) := fun ι _ X i => by
  rw [← (perm g⁻¹).rk_eq, Hom.map_inf, Lax.map_pow, perm_inv_perm, q (by simpa using i.perm g⁻¹)]; simp

theorem rk_sup (i : Indep X Q) : rk (Q.pow ι ⊔ X) = Nat.card ι * rk Q + rk X * (1 - rk Q) := by
  have := rk_sup_add_inf X (Q.pow ι)
  rw [q i, sup_comm, rk_pow] at this; linarith

theorem excess_inf_pow (i : Indep X Q) (j : Indep Y Q) : exc (X ⊓ Q.pow ι) Y = exc X Y * rk Q := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, q i, q (i.inf_left j), sub_mul]

theorem excess_pow_sup (i : Indep X Q) (j : Indep Y Q) : exc X (Q.pow ι ⊔ Y) = exc X Y * (1 - rk Q) := by
  rw [exc, exc, sup_left_comm, q.rk_sup j, q.rk_sup (i.sup_left j)]; ring

theorem sup_inf (i : Indep X Q) (j : Indep Y Q) : Q.pow ι ⊔ X ⊓ Y = (Q.pow ι ⊔ X) ⊓ (Q.pow ι ⊔ Y) := by
  refine eq_of_le_of_rk_le sup_inf_le ?_
  have := rk_sup_add_inf (Q.pow ι ⊔ X) (Q.pow ι ⊔ Y)
  rw [← sup_sup_distrib_left, q.rk_sup i, q.rk_sup j, q.rk_sup (i.sup_left j)] at this
  rw [q.rk_sup (i.inf_left j)]; linear_combination this - (1 - rk Q) * rk_sup_add_inf X Y

theorem comap_sup (i : Indep X Q) (f : Mat κ ι) : (Q.pow ι ⊔ X).comap f = Q.pow κ ⊔ X.comap f := by
  refine (eq_of_le_of_rk_le (sup_le ((pow_le_comap Q f).trans (comap_mono f le_sup_left)) (comap_mono f le_sup_right)) ?_).symm
  rw [q.rk_sup (by indep), rk_comap, rk_comap, q.excess_pow_sup (by indep) i]; linarith

theorem relImage_sup_le {R : L.Sub (ι ⊕ κ)} (i : Indep X Q) (j : Indep R Q) : R.relImage (Q.pow ι ⊔ X) ≤ Q.pow κ ⊔ R.relImage X := by
  refine (Lin.Sub.map_mono _ (inf_le_inf_left _ (le_sup_right (a := Q.pow _)))).trans ?_
  rw [q.comap_sup i, ← q.sup_inf (by indep) j, Lin.Sub.map_sup]
  exact sup_le_sup_right (map_le_iff.2 (pow_le_comap ..)) _

theorem excess_pow_sup_le_of_flat (n : Flat N) (l : Q ≤ N) (o : On S Q) (o' : On S N) (x : On Sᶜ X) (y : On Sᶜ Y) (z : Z ≤ N.pow ι) :
    exc Z (Q.pow ι ⊔ Y) ≤ exc Z (Q.pow ι ⊔ X) + (rk N - rk Q) * exc X Y := by
  have l' : Q.pow ι ≤ N.pow ι := Lin.Sub.pow_mono l
  have e (X) : exc Z (Q.pow ι ⊔ X) = exc Z (Q.pow ι ⊔ X ⊓ N.pow ι) := by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← sup_inf_assoc_of_le _ l', ← inf_assoc, inf_of_le_left (inf_le_of_left_le z)]
  have r {X} (x : On Sᶜ X) : rk (Q.pow ι ⊔ X ⊓ N.pow ι) = rk (Q.pow ι) + rk X * (rk N - rk Q) := by
    have := rk_sup_add_inf (X ⊓ N.pow ι) (Q.pow ι)
    rw [inf_assoc, inf_of_le_right l', q (by sites), n (by sites), sup_comm] at this; linarith
  calc _ ≤ exc Z (Q.pow ι ⊔ X ⊓ Y) := by gcongr; exact inf_le_right
    _ ≤ _ := by
      rw [e, e X]
      grw [excess_triangle₄ Z (Q.pow ι ⊔ X ⊓ N.pow ι), excess_of_ge₂ (a := _ ⊔ _) (by gcongr; exact inf_le_left), r x, r (Class.inf _ x y), excess_eq_rank_sub_rank_inf₂ X]; linarith

end Flat

theorem mul_hull_le (w : Weight P) {Λ : ℝ} {X : L.Sub Unit} {A : P → L.Sub Unit} (c : S.Countable) (x : On S X) (a : ∀ z, On S (A z)) (o : On Sᶜ G')
    (q : Flat G') (l : 0 ≤ Λ) (G) : (1 - rk G') * w.hull Λ X A ≤ w.hull Λ (X ⊓ G) A + exc X (X ⊓ G ⊔ X ⊓ G') := by
  suffices w.hull Λ (X ⊓ G') A ≤ rk G' * w.hull Λ X A by
    linarith [w.hull_le_add_excess Λ X (X ⊓ G ⊔ X ⊓ G') A, w.hull_sup_le (X ⊓ G) (X ⊓ G') A l]
  rw [Weight.hull.eq_1 w Λ X, Real.mul_iInf_of_nonneg (rk_nonneg _)]
  refine le_ciInf fun J => ?_
  obtain ⟨T, s, t, o⟩ := On.exists_countable o
  obtain ⟨g, R, e, -, -, d, j⟩ := exists_perm_fresh c t J
  rw [← (perm g).excess_hom_eq, ← w.share_emb (perm g)]
  simp only [On.fixed x e, On.fixed (a _) e]
  generalize perm g J = J at j
  have e {X Y : L.Sub Unit} (i : Indep X G') (j : Indep Y G') : exc (X ⊓ G') Y = exc X Y * rk G' := by simpa using q.excess_inf_pow i j
  have e' : exc (X ⊓ G') (J ⊓ G') = exc (X ⊓ G') J := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 2; order
  grw [w.hull_le Λ _ A (J ⊓ G'), e', e (by sites) (by sites), Weight.share, w.congr fun z => e (by sites) (by sites [a z])]
  simp only [Weight.mul_const, Weight.share]; linarith

theorem Flat.excess_sup_le_of_le {Z A B : L.Sub Unit} (q : Flat Q) (n : Flat N) (l : Q ≤ N) (o : On S Q) (o' : On S N) (p : Flat A) (a : On Sᶜ A) (b : On Sᶜ B)
    (g : On Sᶜ G) (i : Indep B A) (j : Indep G A) (z : Z ≤ N ⊓ G) :
    exc Z (Q ⊔ A) ≤ exc Z (Q ⊔ (A ⊔ B)) + (rk N - rk Q) * (rk (B ⊓ G) * (1 - rk A)) := by
  have h := q.excess_pow_sup_le_of_flat (X := A ⊔ B ⊓ G) (Z := Z) n l o o' (by sites) a (by simpa using z.trans inf_le_left)
  have e := p.sup_inf i j
  have e' := q.sup_inf (X := A ⊔ B) (Y := A ⊔ G) (by sites) (by sites)
  have r := p.rk_sup (i.inf_left j)
  simp only [pow_unit, Nat.card_unique, Nat.cast_one, one_mul] at h e e' r
  rw [excess_of_ge₂ (le_sup_left (a := A)), r, e, e'] at h
  linarith [excess_inf_le₂ Z (Q ⊔ (A ⊔ B)) (Q ⊔ (A ⊔ G)), excess_eq_zero₂.2 (show Z ≤ Q ⊔ (A ⊔ G) by order)]

end RankTwoForms.Descent
