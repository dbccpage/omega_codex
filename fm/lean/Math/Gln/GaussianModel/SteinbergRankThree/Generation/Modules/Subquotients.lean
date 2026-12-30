import Gln.GaussianModel.Foundations.Galois.Roots.FreeSubquotients
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.RichFields.Subfield
noncomputable section
namespace SteinbergRankThree.CoordinateGeneration.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

section
variable {α β γ : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β] [Lattice γ] [OrderBot γ]
  [RankLattice γ] {x y z w : γ}

theorem excess_sup_eq_sub_of_le₂ (l : y ≤ x) (z : γ) : exc x (y ⊔ z) = exc x z - exc y z := by simp [exc, ← sup_assoc, sup_eq_left.2 l]

theorem excess_sub_le (l : w ≤ x) (k : y ≤ z) : exc w y - exc w z ≤ exc x y - exc x z := by
  simpa [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 k] using excess_mono₃ (inf_le_inf_right z l) (le_refl y)

theorem excess_product₄ {I : α → β → Prop} {t : α → β → γ} (p : IsProduct I t) {a a' b b'} (h : I a b) (h' : I a b') (k : I a' b) (k' : I a' b') :
    exc (t a b) (t a' ⊤ ⊔ t ⊤ b') = exc a a' * exc b b' := by
  have := RankLattice.isModular (α := γ)
  have l : t ⊤ b' ≤ t ⊤ (b ⊔ b') := p.mono le_rfl le_sup_right
  have e : t ⊤ b' ⊔ t a' (b ⊔ b') = t ⊤ (b ⊔ b') ⊓ (t ⊤ b' ⊔ t a' ⊤) := by rw [inf_comm, sup_inf_assoc_of_le _ l, p.inf]; simp
  refine .trans ?_ (p.excess_layer₂ (p.right h h').1 h' (p.right k k').1 k' le_sup_right)
  rw [e, excess_eq_rank_sub_rank_inf₂ (_ ⊔ _), ← inf_assoc, inf_eq_left.2 (sup_le l (p.mono le_top le_rfl)), ← excess_eq_rank_sub_rank_inf₂, p.flip.sup h h', sup_comm (t a b), ← sup_assoc,
    sup_eq_left.2 (p.mono le_top le_rfl), exc, exc]
  congr 2 <;> ac_rfl

end

variable {Ω N : Lin} [Sited Ω] [Sited N] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {S : Set Site}

def IsFree (𝒞 : Class N) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : N.Sub ι⦄, 𝒞 A → Free A

namespace IsFree
variable {𝒞 : Class N} (h : IsFree 𝒞)
include h

theorem excess_product_of_indep (t : N.Sub ι → N.Sub κ → N.Sub μ) (i : ∀ A A' Y Y', t A Y ⊓ t A' Y' = t (A ⊓ A') (Y ⊓ Y'))
    (r : ∀ A Y, rk (t A Y) = rk (A.tens Y)) {A A' Y Y'} (a : 𝒞 A) (a' : 𝒞 A') (d : Indep (A.prod A') (Y.prod Y')) :
    exc (t A Y) (t A' ⊤ ⊔ t ⊤ Y') = exc A A' * exc Y Y' := by
  have p : IsProduct (fun (A : 𝒞.lin.Sub ι) (Y : N.Sub κ) => Indep (𝒞.incl A) Y) fun A => t (𝒞.incl A) :=
    ⟨by simp [i], fun d => by rw [r, h (𝒞.incl_mem _) d, 𝒞.rk_incl], fun a b => by rw [Hom.map_sup, Hom.map_inf]; exact ⟨a.sup_left b, a.inf_left b⟩,
      fun a b => ⟨a.sup_right b, a.inf_right b⟩, by simp, by simp⟩
  obtain ⟨S, o, o'⟩ := d
  have k {ι : Type} [Finite ι] {A B : N.Sub ι} {S} (o : On S (A.prod B)) : On S A ∧ On S B :=
    ⟨map_fst_prod A B ▸ (On S).map o, map_snd_prod A B ▸ (On S).map o⟩
  have e := excess_product₄ p (a := 𝒞.toLin A a) (a' := 𝒞.toLin A' a') (b := Y) (b' := Y')
  simp only [← 𝒞.emb.excess_hom_eq, Class.emb_apply, Class.incl_toLin, Lax.map_top] at e
  exact e ⟨S, (k o).1, (k o').1⟩ ⟨S, (k o).1, (k o').2⟩ ⟨S, (k o).2, (k o').1⟩ ⟨S, (k o).2, (k o').2⟩

section
variable {A A' : N.Sub Unit} {Y Y' : N.Sub κ}

theorem excess_mul_right_of_indep (a : 𝒞 A) (a' : 𝒞 A') (d : Indep (A.prod A') (Y.prod Y')) : exc (A.pow κ ⊓ Y) (A'.pow κ ⊔ Y') = exc A A' * exc Y Y' := by
  simpa using h.excess_product_of_indep (fun A Y => A.pow κ ⊓ Y) (by intros; rw [Lin.Sub.pow_inf]; ac_rfl)
    (fun A Y => by rw [inf_comm, ← tens_unit, ← tens_comm]; simp) a a' d

theorem rk_right (a : 𝒞 A) (d : Indep A Y) : rk (A.pow κ ⊓ Y) = rk A * rk Y := by
  simpa using h.excess_mul_right_of_indep (Y := Y) (Y' := ⊥) a 𝒞.bot (by sites)

theorem sup_right (a : 𝒞 A) (a' : 𝒞 A') (d : Indep A Y) (d' : Indep A' Y) : (A ⊔ A').pow κ ⊓ Y = A.pow κ ⊓ Y ⊔ A'.pow κ ⊓ Y := by
  refine (eq_of_le_of_rk_le (sup_le (by gcongr; simp) (by gcongr; simp)) ?_).symm
  have e := rk_sup_add_inf (A.pow κ ⊓ Y) (A'.pow κ ⊓ Y)
  rw [← inf_inf_distrib_right, ← Lin.Sub.pow_inf, h.rk_right a d, h.rk_right a' d', h.rk_right (𝒞.inf a a') (d.inf_left d')] at e
  rw [h.rk_right (𝒞.sup a a') (d.sup_left d')]
  linear_combination rk Y * rk_sup_add_inf A A' - e

end

variable {A A' : N.Sub ι} {Y Y' : N.Sub Unit}

theorem excess_mul_left_of_indep (a : 𝒞 A) (a' : 𝒞 A') (d : Indep (A.prod A') (Y.prod Y')) : exc (A ⊓ Y.pow ι) (A' ⊔ Y'.pow ι) = exc A A' * exc Y Y' := by
  simpa using h.excess_product_of_indep (fun A Y => A ⊓ Y.pow ι) (by intros; rw [Lin.Sub.pow_inf]; ac_rfl) (fun A Y => by rw [← tens_unit]; simp) a a' d

theorem rk_inf (a : 𝒞 A) (d : Indep A Y) : rk (A ⊓ Y.pow ι) = rk A * rk Y := by
  simpa using h.excess_mul_left_of_indep (Y := Y) (Y' := ⊥) a 𝒞.bot (by sites)

theorem rk_sup (a : 𝒞 A) (d : Indep A Y) : rk (A ⊔ Y.pow ι) = Nat.card ι * rk Y + rk A * (1 - rk Y) := by
  linear_combination rk_sup_add_inf A (Y.pow ι) - h.rk_inf a d + rk_pow (ι := ι) Y

theorem inf_sup (a : 𝒞 A) (d : Indep A Y) (d' : Indep A Y') : A ⊓ (Y ⊔ Y').pow ι ≤ A ⊓ Y.pow ι ⊔ Y'.pow ι := by
  have e := h.excess_mul_left_of_indep (Y := Y) (Y' := Y') a 𝒞.bot (by sites)
  have e' := h.excess_mul_left_of_indep (Y := Y ⊔ Y') (Y' := Y') a 𝒞.bot (by sites)
  rw [bot_sup_eq] at e e'
  rw [← excess_eq_zero₂, excess_sup_eq_sub_of_le₂ (by gcongr; simp), e, e']; simp [exc]

theorem sup_inf (a : 𝒞 A) (a' : 𝒞 A') (d : Indep A Y) (d' : Indep A' Y) : A ⊓ A' ⊔ Y.pow ι = (A ⊔ Y.pow ι) ⊓ (A' ⊔ Y.pow ι) := by
  refine eq_of_le_of_rk_le (le_inf (by gcongr; simp) (by gcongr; simp)) ?_
  have e := rk_sup_add_inf (A ⊔ Y.pow ι) (A' ⊔ Y.pow ι)
  rw [← sup_sup_distrib_right, h.rk_sup a d, h.rk_sup a' d', h.rk_sup (𝒞.sup a a') (d.sup_left d')] at e
  rw [h.rk_sup (𝒞.inf a a') (d.inf_left d')]
  linear_combination e - (1 - rk Y) * rk_sup_add_inf A A'

theorem map_inf (a : 𝒞 A) (d : Indep A Y) (f : Mat ι κ) : (A ⊓ Y.pow ι).map f = A.map f ⊓ Y.pow κ := by
  refine eq_of_le_of_rk_le (le_inf (map_mono f inf_le_left) (map_le_iff.2 (inf_le_right.trans (pow_le_comap ..)))) ?_
  have e := rk_exact f (A ⊓ Y.pow ι)
  rw [inf_right_comm, h.rk_inf a d, h.rk_inf (by in_class) (by sites)] at e
  rw [h.rk_inf (𝒞.map a) (by sites)]
  linear_combination rk Y * rk_exact f A - e

theorem comap_sup (a : 𝒞 A) (d : Indep A Y) (f : Mat κ ι) : A.comap f ⊔ Y.pow κ = (A ⊔ Y.pow ι).comap f := by
  refine eq_of_le_of_rk_le (sup_le (comap_mono f le_sup_left) ((pow_le_comap ..).trans (comap_mono f le_sup_right))) ?_
  have e := h.excess_mul_left_of_indep (A := map f ⊤) (Y := ⊤) (Y' := Y) (by in_class) a (by sites)
  rw [Lin.Sub.pow_top, inf_top_eq, excess_of_ge₂ (le_top (a := Y))] at e
  rw [h.rk_sup (𝒞.comap a) (by sites), rk_comap, rk_comap, e, rk_top, Nat.card_unique (α := Unit), Nat.cast_one]
  linarith

end IsFree
end SteinbergRankThree.CoordinateGeneration.Modules
