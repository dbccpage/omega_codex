import Gln.GaussianModel.Foundations.Limit.StrictConstants
import Gln.GaussianModel.RationalPoints.Statement.Theorems

noncomputable section
namespace GaussianFoundations.Points.H1
open Filter Topology Integers ComplexConjugate Set
variable {k : Type} [Field k] [Ground k] {L : Lin} [World L] [Module k L.M] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {h : H1 k N H} (one : RationalPointsTheorem k N) (sharp : ∀ u, ∃ P, h.Sharp P u)
include one sharp

theorem exists_sharpOn {A : Set Site} (c : A.Countable) : ∃ (S : Set Site) (g : Equiv.Perm Site), S.Countable ∧ A ⊆ S ∧ Disjoint S (g '' S) ∧
    ∀ {n} (u : Fin n → H), ∃ P, h.SharpOn (S \ A) P u := by
  have inf {A : Set Site} (c : A.Countable) : Aᶜ.Infinite := fun f => not_countable_univ (union_compl_self A ▸ c.union f.countable)
  have into {A F : Set Site} (c : A.Countable) (i : F.Infinite) : ∃ g : Equiv.Perm Site, g '' A ⊆ F := by
    simpa using Limit.exists_into (T := ∅) (F := F) countable_empty c (by simpa)
  obtain ⟨f, inj, off⟩ : ∃ f : ℕ × ℕ → Site, f.Injective ∧ ∀ p, f p ∉ A :=
    ⟨_, Subtype.val_injective.comp ((inf c).natEmbedding.injective.comp Nat.pairEquiv.injective), fun _ => Subtype.prop (p := (· ∈ Aᶜ)) _⟩
  have count := c.union (countable_range f)
  obtain ⟨g, d⟩ := into count (inf count)
  refine ⟨_, g, count, subset_union_left, subset_compl_iff_disjoint_left.1 d, fun {n} u => ?_⟩
  choose P s using fun j => sharp (u j)
  have key (r) (j : Fin n) : ∃ Q ∈ rational k N, On (range fun i => f (j, i)) (Q line) ∧ h.cls Q = h.cls (P j r) ∧ Q.naive = (P j r).naive := by
    obtain ⟨T, c, o⟩ := exists_on (P j r line)
    obtain ⟨g, sub⟩ := into c (infinite_range_of_injective (inj.comp (Prod.mk_right_injective j.1)))
    obtain ⟨Q, m, e⟩ := one.copy g ((s j).mem r)
    exact ⟨Q, m, e ▸ On.mono (On.image o g) sub, h.copy g ((s j).mem r) e, by simp [Point.naive, e, ht_perm g ((s j).mem r).bdl]⟩
  choose Q m o cls naive using key
  refine ⟨Q, fun j => ⟨(m · j), by simpa only [cls] using (s j).cls, by simpa only [naive] using (s j).naive⟩,
    fun r j => On.mono (o r j) (range_subset_iff.2 fun _ => ⟨.inr ⟨_, rfl⟩, off _⟩), fun r j l ne => On.indep (o r j) (o r l) ?_⟩
  exact disjoint_range_iff.2 fun _ _ e => ne (Fin.ext congr($(inj e).1))

theorem IsCup.eq (C : CurveOf k N) (e : Presentation (line (k := k))) {ω ω' ε ε'} (a : h.IsCup ω ε) (b : h.IsCup ω' ε') (u u' v v') :
    ε' * conj (ω' u u') * ω' v v' = ε * conj (ω u u') * ω v v' := by
  obtain ⟨S, g, c, sub, d, all⟩ := exists_sharpOn one sharp C.c.σ.countable
  have re (v') : (ε' * conj (ω' u u') * ω' v v').re = (ε * conj (ω u u') * ω v v').re := by
    obtain ⟨P, p⟩ := all ![u, u']
    obtain ⟨Q, q⟩ := all ![v, v']
    obtain ⟨w, x⟩ := a.volume C e c sub d p q
    obtain ⟨w', y⟩ := b.volume C e c sub d p q
    obtain ⟨X, ex, x⟩ := x (w + w') (by omega) (w + w') (by omega)
    obtain ⟨Y, ey, y⟩ := y (w + w') (by omega) (w + w') (by omega)
    obtain rfl : X = Y := funext fun r => SetLike.coe_injective ((ex r).trans (ey r).symm)
    have := tendsto_nhds_unique x y
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, a.alternating, b.alternating, mul_zero, Complex.add_re,
      ← LinearMap.IsAlt.neg a.alternating u u', ← LinearMap.IsAlt.neg a.alternating v v', ← LinearMap.IsAlt.neg b.alternating u u',
      ← LinearMap.IsAlt.neg b.alternating v v', map_neg, mul_neg, neg_mul, neg_neg] at this
    linarith
  refine Complex.ext (re v') ?_
  simpa only [map_smul, smul_eq_mul, mul_left_comm _ Complex.I, Complex.I_mul_re, neg_inj] using re (Complex.I • v')

end GaussianFoundations.Points.H1
