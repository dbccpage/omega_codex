import Gln.GaussianModel.RankTwo.Multipliers.IdealMultipliers.LayerAbsorption
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Algebra

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Finset Hulls
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] {k F : SubField Ω} {k' : SubField Ω'} {X Y : Sys Ω} {Λ Λ' δ : ℝ} {α : Type*}

theorem hull_mul_le_add (x : X.Over k F) (y : Y.Over k F) (l : 0 ≤ Λ) (l' : 0 ≤ Λ') : (X * Y).hull k (Λ * Λ') ≤ Λ' * X.hull k Λ + Λ * Y.hull k Λ' := by
  have a := Sys.raw_le_mul_rank x.source l
  obtain ⟨N, A, M, B, S, -, n, o, m, b, rfl, rfl⟩ := X.exists_pair Y
  rw [Sys.over_sys] at x y
  have p := isMinimiser (k := k) (N := N) (A := A) x.1 l
  have q := isMinimiser (k := k) (N := M) (A := B) y.1 l'
  have := x.2.2; have := y.2.2
  rw [sys_mul n o m b, Sys.hull_sys, Sys.hull_sys, Sys.hull_sys, excess_inf_sup_of_on_compl₂ n o m b]
  grw [unnormalisedHull_inf_sup_le (mul_nonneg l l') x.1 y.1 p.mem q.mem n o (on_minimiser l n o) m b (on_minimiser l' m b)]
  replace a := p.corank_le_unnormalisedHull.trans (by simpa using a : _ ≤ Λ * exc N A)
  have := exc_nonneg M (minimiser k Λ' M B); have := exc_nonneg N (minimiser k Λ N A)
  rw [p.eq, q.eq]
  grw [show exc N (minimiser k Λ N A) * exc M (minimiser k Λ' M B) ≤ Λ * exc N A * exc M (minimiser k Λ' M B) + Λ' * exc N (minimiser k Λ N A) * exc M B from
    le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right a (by positivity)) (by positivity)]
  apply le_of_eq; field_simp; ring

theorem hull_prod_le {X : α → Sys Ω} (x : ∀ a, (X a).Over k F) (l : 0 ≤ Λ) (h : ∀ a, (X a).hull k Λ ≤ δ * Λ) {s : Finset α} (ne : s.Nonempty) :
    (∏ a ∈ s, X a).hull k (Λ ^ #s) ≤ #s * δ * Λ ^ #s := by
  induction ne using Nonempty.cons_induction with
  | singleton a => simpa using h a
  | cons a s n _ ih =>
    grw [prod_cons, card_cons, pow_succ', hull_mul_le_add (x a) (.prod fun a _ => x a) l (by positivity), h, ih]
    apply le_of_eq; push_cast; ring

omit [Complete Ω] in
theorem hull_sysMap_le (σ : SitedFieldEmbedding Ω Ω') (c : ∀ Y : Ω.Sub Unit, k Y → k' (σ Y)) (l : 0 ≤ Λ) : (σ.sysMap X).hull k' Λ ≤ X.hull k Λ := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  simp only [SitedFieldEmbedding.sysMap_sys, Sys.hull_sys, Emb.excess_hom_eq]
  exact div_le_div_of_nonneg_right (le_rawHull fun K h => (rawHull_le l (c K h)).trans_eq (by simp)) (exc_nonneg ..)

end RankTwoForms.Hybrid
