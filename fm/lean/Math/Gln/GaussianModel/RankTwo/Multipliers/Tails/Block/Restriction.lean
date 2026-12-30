import Gln.GaussianModel.RankTwo.Multipliers.Tails.Block.ConstantQuotients
import Gln.GaussianModel.RankTwo.TameSystems.Norm.SubspaceTails

namespace RankTwoForms.Tails.Block
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Cut Lin.Sub Filter Equiv

section Term
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {N Q W A B M D R : Ω.Sub Unit} {X : Sys Ω} {S : Set Site} {e u v Λ : ℝ}

structure Splits (k : SubField Ω) (N Q W : Ω.Sub Unit) : Prop where
  rel : k Q
  const : k W
  inf : Q ⊓ W = ⊥
  sup : Q ⊔ W = N

namespace Splits
variable (s : Splits k N Q W)
include s

theorem source : k N := s.sup ▸ Class.sup _ s.rel s.const

theorem exc_complement_eq_of_le (l : Q ≤ A) : exc W A = exc N A := by rw [exc, exc, ← s.sup, show Q ⊔ W ⊔ A = W ⊔ A by order]

theorem rk_eq : rk W = exc N Q := by simp [← s.exc_complement_eq_of_le le_rfl, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, inf_comm W, s.inf]

theorem skew_eq (h : Height k F) (a : F A) (lo : Q ≤ A) (hi : A ≤ N) (p : 0 ≤ u) (q : 0 ≤ v) : Norms.skew h (sys W A) u v = Norms.skew h (sys N A) u v := by
  have ⟨w, r, n⟩ := And.intro (h.le s.const) (And.intro (h.le s.rel) (h.le s.source))
  have e : N ⊓ A = W ⊓ A ⊔ Q := by rw [← s.sup, sup_inf_assoc_of_le _ lo, sup_comm]
  rw [Norms.skew_sys h w a, Norms.skew_sys h n a, s.exc_complement_eq_of_le lo, ← h.emb.map_inf n a, e, h.emb.map_sup (F.inf w a) r, h.emb.map_inf w a,
    Norms.skewHt_sup_neutral p q (h.neutral s.const) (h.neutral s.rel) inf_le_left (by rw [← h.emb.map_inf r w, s.inf, PHom.map_bot])]

theorem hull_le [Complete Ω] (rich : k.Rich) (x : X.Over k F) (z : (sys M D).Over k F) (r : k R) (le : R ≤ M ⊓ N) (qa : Q ≤ A) (qb : Q ≤ B) (bn : B ≤ N)
    (o : On S N ∧ On S Q ∧ On S A ∧ On S B ∧ On Sᶜ M ∧ On Sᶜ D) (l : 0 ≤ Λ) (small : exc R (D ⊔ A) ≤ e * exc M D)
    (spans : exc (M ⊓ B) (D ⊔ (R ⊔ Q)) ≤ e * exc M D) :
    exc N A * (X * sys W A).hull k Λ ≤ exc N B * X.hull k Λ + exc N Q * ((X * sys M D).hull k Λ - X.hull k Λ) + 2 * e * Λ := by
  obtain ⟨n, q, a, b, m, d⟩ := o
  have ⟨km, _, z0⟩ := Sys.over_sys.1 z
  have x0 := x.pos
  have e0 : 0 ≤ e := nonneg_of_mul_nonneg_left ((exc_nonneg ..).trans small) z0
  have prod {Y} (y : On S Y) : sys N Y * X * sys M D = sys (M ⊓ N) (D ⊔ Y) * X := by rw [← sys_mul m d (by sites) (by sites)]; ac_rfl
  have sub := Sys.unnormalizedHull_mul_mono (k := k) l (le_sup_right.trans s.sup.le) (le_refl A) X
  have big := Sys.unnormalizedHull_le_mul rich (Sys.source_mem_mul (X := sys N A) (Sys.source_mem_sys.2 s.source) x.source) z.source l
  have move := Sys.mul_le_quot_add l (k.inf km s.source) x.source (D ⊔ A) R
  have quot := Sys.unnormalizedHull_mul_mono (k := k) l (le_refl (M ⊓ N)) (show D ⊔ Q ⊔ R ≤ D ⊔ A ⊔ R by gcongr) X
  have pieces := Sys.mul_add_quot r l le (D ⊔ Q) X
  have many := Sys.unnormalizedHull_le_mul rich x.source (Y := sys R (D ⊔ Q)) (Sys.source_mem_sys.2 r) l
  have all := Sys.unnormalizedHull_mul_const rich (x.mul z).source (Y := sys N Q) (Sys.source_mem_sys.2 s.source) (Sys.kernel_mem_sys.2 s.rel) l
  have rank : exc M D * (exc N Q - exc N B - e) ≤ exc R (D ⊔ Q) := by
    have := Maass.excess_inf_sup_of_on_compl₂ (N' := B) (A' := Q) m d (by sites) (by sites)
    have le := rk_mono (show M ⊓ B ⊔ (D ⊔ Q) ≤ M ⊓ B ⊔ (D ⊔ (R ⊔ Q)) by order)
    rw [excess_of_ge₂ qb, exc] at this
    rw [exc, sup_left_comm D] at spans
    rw [sup_left_comm D R] at le
    rw [excess_of_ge₂ bn, excess_of_ge₂ (qb.trans bn), show exc R (D ⊔ Q) = _ - _ from rfl]
    linarith
  rw [prod a, Sys.rank_sys] at big
  rw [mul_comm X, x.raw_eq_rank_mul_hull, Sys.rank_sys] at many
  rw [mul_comm, ← mul_assoc, prod q, (x.mul z).raw_eq_rank_mul_hull, Sys.rank_mul, Sys.rank_sys, Sys.rank_sys] at all
  rw [← Sys.rank_mul_hull (Sys.source_mem_mul (Sys.source_mem_sys.2 s.const) x.source) l, Sys.rank_mul, Sys.rank_sys, s.exc_complement_eq_of_le qa, mul_comm _ X] at sub
  have h0 := Sys.hull_nonneg (X := X) (k := k) l
  refine le_of_mul_le_mul_left ?_ (mul_pos x0 z0)
  linear_combination exc M D * sub + big + move + quot + pieces + many + all + X.rank * X.hull k Λ * rank + Λ * X.rank * small + X.rank * exc M D * e * x.hull_le l

end Splits
end Term

theorem Splits.rigidAt {K : Ground} {p : Probe K} {N Q W A B M D R : (Fun K.k).Sub Unit} {S : Set Site} {μ η : ℝ} (s : Splits K.S.V.const N Q W) (km : K.S.V.const M)
    (r : K.S.V.const R) (le : R ≤ M ⊓ N) (qb : Q ≤ B) (ab : A ≤ B) (o : On S N ∧ On S Q ∧ On S A ∧ On S B ∧ On Sᶜ M ∧ On Sᶜ D)
    (spans : exc (M ⊓ A) (D ⊔ (R ⊔ Q)) ≤ η * (exc M D * rk W))
    (dies : ∀ g, letI q := p.copy g; On q.sitesᶜ M → On q.sitesᶜ D → On q.sitesᶜ R → On q.sitesᶜ N → On q.sitesᶜ B →
      exc (q.part ⊓ R) (q.value M D ⊔ B) ≤ η * μ * (exc M D * rk W)) : RigidAt p μ η (sys M D) (sys W A) (sys W B) := by
  obtain ⟨n, q, a, b, m, d⟩ := o
  obtain ⟨T, t, _, _⟩ := Sys.exists_sites M D
  obtain ⟨g, fix, off⟩ := exists_perm_off_family (t.mono (Set.sdiff_subset (t := S))) (X := ![N, Q, A, B])
    (fun i => On.mono (S := S) (by fin_cases i <;> assumption) (by sites)) fun _ : Unit => W
  obtain ⟨fn : perm g N = N, fq : perm g Q = Q, fa : perm g A = A, fb : perm g B = B⟩ := And.intro (fix 0) (And.intro (fix 1) (And.intro (fix 2) (fix 3)))
  replace s : Splits K.S.V.const N Q (perm g W) :=
    ⟨s.rel, by simpa using s.const, by simpa [fq] using congr(perm g $s.inf), by simpa [fq, fn] using congr(perm g $s.sup)⟩
  replace off := off ()
  rw [← sys_perm g W A, ← sys_perm g W B, fa, fb]
  rw [← show rk (perm g W) = rk W by simp] at spans dies
  generalize perm g W = W at *
  clear fix fn fq fa fb
  obtain ⟨V, v, _, _, _, _, _, _, _, _⟩ := Site.exists_large
    (show ∀ᶠ V in Site.large, On V N ∧ On V Q ∧ On V W ∧ On V A ∧ On V B ∧ On V M ∧ On V D ∧ On V R by on_large)
  obtain ⟨g, apart : Disjoint V (p.copy g).sites⟩ := Site.exists_disjoint p.countable v
  refine .of_copy (g := g) ?_ (Sys.source_mem_sys.2 km)
  specialize dies g
  generalize p.copy g = p at *
  have part := p.on_part
  have inside : (R ⊔ M ⊓ Q) ⊓ W ≤ M ⊓ W := by order
  refine Witness.rigid (R := (R ⊔ M ⊓ Q) ⊓ W) ⟨inf_le_of_right_le ab, Class.inf _ (Class.sup _ r (Class.inf _ km s.rel)) s.const, inside, le_trans ?_ spans,
    le_trans ?_ (by apply dies <;> sites)⟩ (T \ S ∩ V)
  · refine (exc_le_exc_of_inf_le_of_le (N := M ⊓ W) (A := D ⊔ (R ⊔ Q)) ?_ (by order)).trans (by gcongr; exact inf_le_right)
    rw [← s.sup, Indep.inf_sup (by sites) (by sites)] at le
    have : R ≤ M ⊓ Q ⊔ W ⊓ (R ⊔ M ⊓ Q) := by rw [← sup_inf_assoc_of_le _ le_sup_right]; order
    calc _ ≤ ((R ⊔ M ⊓ Q) ⊓ W ⊔ (D ⊔ Q)) ⊓ (M ⊓ W) := by order
      _ ≤ _ := by rw [sup_inf_assoc_of_le _ inside, inf_comm (D ⊔ Q), Degree.kernel_mul (S := T \ S) (by sites) (by sites) off (by sites), inf_comm W Q, s.inf]; order
  · refine sub_le_sub_right (rk_mono (sup_le ((inf_le_inf_left _ inf_le_left).trans ?_) le_sup_right)) _
    rw [Indep.inf_sup (by sites) (by sites)]; order

end RankTwoForms.Tails.Block
