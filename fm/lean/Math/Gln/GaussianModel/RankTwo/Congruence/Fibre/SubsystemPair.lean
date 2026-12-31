import Gln.GaussianModel.RankTwo.Congruence.Fibre.Generation

noncomputable section
namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub
variable {E K : Lin} [Tensor E] [Tensor K] {P : Type}

structure Pair (T : Set Site) (sh : E.Sub Unit → ℝ) (r ε : ℝ) (Y : Fin 2 → E.Sub Unit) (Z : E.Sub Unit) where
  part : Bool → Fin 2 → E.Sub Unit
  le (b j) : part b j ≤ Y j
  off (b j) : On Tᶜ (part b j)
  far : Z ≤ part true 0
  reference : part false 1 = Y 1
  sum_le (b) : sh (part b 0) + sh (part b 1) ≤ r
  excessPartLe (b) : exc (part b 0 ⊔ part b 1) (cond b Z (Y 1)) ≤ 2 * r
  generates (b) : sh (Y 0 ⊔ Y 1) ≤ sh (part b 0 ⊔ part b 1) + ε

variable {S : Set Site} {sh : E.Sub Unit → ℝ} {r ε : ℝ} {Y : Fin 2 → E.Sub Unit} {Z : E.Sub Unit}

theorem Uniform.exists_pair [Complete E] [IsRich E] [Complete K] {σ : SitedFieldEmbedding E K} {w : Weight P} [w.IsMean] {A} [HasLim A] (h : Uniform σ w A S)
    (y : ∀ j, On Sᶜ (Y j)) (z : On Sᶜ Z) (le : Z ≤ Y 0) (all : w.share A ⊤ = r) (e : 0 < ε) : Nonempty (Pair S (w.share A <| σ ·) r ε Y Z) := by
  obtain ⟨Y', i, G, g, o, o', a, b, c⟩ := h.exists_completion (y 0) (y 1) z le rfl e
  obtain ⟨R, i', H, g', -, o'', a', b', c'⟩ := h.exists_completion (y 1) (y 0) (y 1) le_rfl (congrArg _ (sup_comm ..)) e
  obtain rfl := i'.2.antisymm i'.1
  have := w.share_le_share A (le_top (a := σ (Y 0) ⊔ σ (Y 1)))
  rw [sup_comm (Y 1)] at b'; rw [sup_comm (σ (Y 1))] at c'
  refine ⟨(cond · ![Y', G] ![H, Y 1]), by simp [i.2, g, g'], by simp [o, o', o'', y], i.1, rfl, ?_, ?_, by simp [c, c']⟩ <;>
    rintro (_ | _) <;> simp <;> linarith

namespace Pair
variable (p : Pair S sh r ε Y Z)

def sys (b : Bool) : E.Sub Unit := p.part b 0 ⊔ p.part b 1

def factor : ℝ := (sh (p.part true 0) - sh (p.part false 0)) / r

theorem off_sys (b) : On Sᶜ (p.sys b) := Class.sup _ (p.off b 0) (p.off b 1)

theorem le_sys : ∀ b, cond b Z (Y 1) ≤ p.sys b
  | true => le_sup_of_le_left p.far
  | false => le_sup_of_le_right p.reference.ge

theorem rk_sys (b) : rk (p.sys b) - rk (cond b Z (Y 1)) ≤ 2 * r := excess_of_ge₂ (p.le_sys b) ▸ p.excessPartLe b

theorem factor_mem (r0 : 0 < r) (mono : Monotone sh) (pos : ∀ Z, 0 ≤ sh Z) : p.factor ∈ Set.Icc ((sh Z + sh (Y 1)) / r - 1) 1 := by
  have := p.sum_le false
  rw [p.reference] at this
  rw [factor, Set.mem_Icc, div_sub_one r0.ne', div_le_div_iff_of_pos_right r0, div_le_one r0]
  constructor <;> linarith [mono p.far, p.sum_le true, pos (p.part true 1), pos (p.part false 0)]

end Pair
end RankTwoForms.Congruence.Fibre
