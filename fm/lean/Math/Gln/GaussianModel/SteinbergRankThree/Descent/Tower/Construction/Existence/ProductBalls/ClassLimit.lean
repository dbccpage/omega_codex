import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Defs
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Ideals.Pullback
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.HammingThickness
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.NefProperty
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Growth.ExtensionComparison
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.SmallBalls.Mass
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.ProductBalls.Defs

set_option linter.unusedSectionVars false
namespace RankTwoForms.Hybrid.Origins₃
open GaussianFoundations GaussianFoundations.Galois Maass Multi Filter Topology
variable {A A' L : Multi} {n l : ℕ} [NeZero n] {O : Origins₃ A} {u : ℕ → ℕ} {s : Finset (Fin n)} {B : Ball} {ξ : NS (A.scaled u n)} {t : ℝ}

theorem hamming_eq_around₂ (O : Origins₃ A) (s : Finset (Fin n)) (B) : O.ham s B = around (s.val.map (O.vanishing B.members)) B.radius := rfl

theorem hamming_map₂ (O : Origins₃ A) (g : A.Hom A') (s : Finset (Fin n)) (B m) : (O.map g).ham s B m = (MultiSurfaceFunctions.map n (g.upow _).emb).subsystemMap (O.ham s B m) := by
  rw [ham, ham, map_among, Multiset.map_nsmul, Multiset.map_map]
  congr 3; funext j
  have a : (A'.point j).restrict (g.ground j) = (A.point j).push ((g.upow _).ground j) := Centre.ext_value fun _ _ X => (MultiSurfaceFunctions.map_value g.emb j X).symm
  have b : (MultiSurfaceFunctions.map n (g.upow (Fun.tuples n)).emb).comp (Fun.value _ j) = (Fun.value _ j).comp (Fun.map (g.upow _).emb) := SitedFieldEmbedding.ext fun _ _ => MultiSurfaceFunctions.map_value _ j
  have := (A.point j).vanishing_push ((g.upow _).ground j) ((O.of j).prod B.members)
  rw [← a, Centre.vanishing_restrict _ _ ((O.of j).fixed_prod _).isOver, ← Origin₃.prod_map] at this
  rw [Function.comp, vanishing, vanishing, ← SitedFieldEmbedding.subsystemMap_comp, b, SitedFieldEmbedding.subsystemMap_comp]
  exact congrArg _ this

theorem hamming_singleton₂ (O : Origins₃ A) (j : Fin n) (B m) : O.ham {j} B m = (Fun.value (A.gen n).k j).subsystemMap ((O.of j).ham (A.point j) B m) := by
  rw [ham, Finset.singleton_val, Multiset.map_singleton, Multiset.nsmul_singleton, among_replicate, Origin₃.ham, SitedFieldEmbedding.subsystemMap_hamming, vanishing]

theorem Small.map (h : O.Small B) (g : A.Hom A') : (O.map g).Small B := fun j => (h j).map _

theorem carries_neronSeveri₂ (f : A.Hom L) : Carries (A.scaled u n) (L.scaled u n) (MultiSurfaceFunctions.map n f.emb) f.ns where
  filter := rfl
  const _ C (c : (A.var n).const C) := show (L.var n).const _ by
    rw [var_const] at c ⊢; obtain ⟨C, -, rfl⟩ := c; exact ⟨_, trivial, (MultiSurfaceFunctions.map_const ..).symm⟩
  rational := (f.arrow u n).rational
  cls := f.numericalMap_cls

theorem Small.factors (h : O.Small B) (s : Finset (Fin n)) : ∀ X ∈ s.val.map (O.vanishing B.members),
    X.Over ((A.gen n).var n).const ((A.gen n).var n).field ∧ (A.gen n).Fixed X.whole ∧ 3 * B.radius < X.share := by
  refine Multiset.forall_mem_map_iff.2 fun j _ => ?_
  have x := (O.of j).fixed_prod B.members
  have y := (A.point j).fixed_vanishing x
  rw [vanishing, SitedFieldEmbedding.whole_subsystemMap, SitedFieldEmbedding.share_subsystemMap, (A.point j).share_vanishing (A.ground j).centre x.isOver]
  have w := fixed_value (A := A.gen n) (j := j) y.whole
  refine ⟨?_, w, lt_trans (by linarith [B.pos]) (h j).proper⟩
  obtain ⟨C, N, D, e⟩ := ((A.point j).vanishing ((O.of j).prod B.members)).exists_rep
  obtain ⟨c, l, -⟩ := SubsystemClass.over_subsystemClassMk.1 (e ▸ y.isOver)
  rw [← e, SubsystemClass.whole_subsystemClassMk, SitedFieldEmbedding.sysMap_sys] at w
  rw [← e, SitedFieldEmbedding.subsystemMap_subsys]
  exact SubsystemClass.over_subsystemClassMk.2 ⟨const_pull (A := A.gen n) c, (Fun.value _ j).mono l, Sys.over_sys.1 (Powers.isOver w)⟩

theorem Small.seed (h : O.Small B) (ne : s.Nonempty) : Seed ((A.gen n).var n) (s.val.map (O.vanishing B.members)) B.radius :=
  .of_share (h.factors s) (by simpa using ne.ne_empty) B.pos

section
variable (O s B) (pos : ∀ i, 0 < u i) (top : Tendsto u (hyperfilter ℕ) atTop)
include pos top

theorem neronSeveri_whole_eq₂ (f : A.Hom L) : f.ns (O.whole u s B) = (O.map f).whole u s B := by
  refine (map_sum ..).trans (Finset.sum_congr rfl fun j _ => (f.numericalMap_pullback pos top j (Surf.nef_cls _)).trans (congrArg _ ?_))
  exact ((congrArg _ ((O.of j).prod_map ..)).trans (Balls.cls_map (f.ground j) ((O.of j).fixed_prod _))).symm

theorem whole_steady : Steady (O.whole u s B) := .sum pos fun _ _ => steady_pullback pos top (Surf.nef_cls _)

theorem cls_whole_mul (l : ℕ) : (NS.cls ((A.gen n).scaled u n) fun i => (O.ham s B (l * u i)).whole) = (l : ℝ) • (A.diag _).ns (O.whole u s B) := by
  have x (j : Fin n) := ((O.map (A.diag (Fun.tuples n))).of j).fixed_prod B.members
  have r (j) := rational_line (fixed_value (A := A.gen n) (j := j) (x j)) u
  have : (fun i => (O.ham s B (l * u i)).whole) = 
      (∏ j ∈ s, fun i => (Fun.value (A.gen n).k j).sysMap (((O.map (A.diag (Fun.tuples n))).of j).prod B.members) ^ u i : ℕ → Sys (MultiSurfaceFunctions n (A.gen n).k)) ^ l := by
    ext i
    erw [hamming_eq_around₂, whole_around, Multiset.map_map, Pi.pow_apply, Finset.prod_apply, Finset.prod_pow, ← pow_mul', Finset.prod_map_val]
    congr 2; funext j
    rw [Function.comp, vanishing, SitedFieldEmbedding.whole_subsystemMap]
    exact congrArg (Fun.value (A.gen n).k j).sysMap (((A.point j).whole_vanishing _).trans ((O.of j).prod_map ..).symm)
  have prod {X : Fin n → _} (r : ∀ j, ((A.gen n).scaled u n).Rational (X j)) (s : Finset (Fin n)) :
      ((A.gen n).scaled u n).Rational (∏ j ∈ s, X j) ∧ NS.cls ((A.gen n).scaled u n) (∏ j ∈ s, X j) = ∑ j ∈ s, NS.cls _ (X j) := by
    induction s using Finset.induction with
    | empty => simp [NS.cls]
    | insert j s m ih => rw [Finset.prod_insert m, Finset.sum_insert m, ← ih.2]; exact ⟨(r j).mul ih.1, NS.cls_mul (r j) ih.1⟩
  rw [this, NS.cls_pow (prod r s).1, (prod r s).2, O.neronSeveri_whole_eq₂ s B pos top]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => (pullback_cls (A := A.gen n) (j := j) pos (x j)).symm)

end

namespace Small
variable (h : O.Small B) (ne : s.Nonempty) (pos : ∀ i, 0 < u i) (top : Tendsto u (hyperfilter ℕ) atTop)
include h ne pos top

theorem isIdeal_hamming₃ (p : 0 < l) : IsIdeal ((A.gen n).scaled u n) fun i => O.ham s B (l * u i) := (h.seed ne).isIdeal_mul top p (h.seed ne).le

theorem rest_eq_cls : (A.diag _).ns (O.whole u s B) - O.ball u s B = NS.cls ((A.gen n).scaled u n) fun i => (O.ham s B (u i)).sub := by
  have := (h.isIdeal_hamming₃ ne pos top one_pos).divisor_eq
  rw [O.cls_whole_mul s B pos top] at this
  simp only [one_mul, Nat.cast_one, one_smul] at this
  rw [ball, this, sub_sub_cancel]

theorem divisor_hamming₂ (p : 0 < l) : divisor ((A.gen n).scaled u n) (fun i => O.ham s B (l * u i)) = (l : ℝ) • O.ball u s B := by
  rw [(h.isIdeal_hamming₃ ne pos top p).divisor_eq, O.cls_whole_mul s B pos top, hamming_eq_around₂, (h.seed ne).cls_mul top pos (Growth.exists_big _ top) p,
    ← hamming_eq_around₂, ← h.rest_eq_cls ne pos top, ← smul_sub, sub_sub_cancel]

theorem neronSeveri_ball₂ (g : A.Hom A') : (g.upow _).ns (O.ball u s B) = (O.map g).ball u s B := by
  simp only [ball, hamming_map₂]; exact ((carries_neronSeveri₂ _).divisor ((h.seed ne).isPart top _)).symm

theorem mass_map (g : A.Hom A') : (O.map g).mass u s B = O.mass u s B := by
  rw [mass, mass, ← h.neronSeveri_ball₂ ne pos top, Hom.Same.deg (f := g.upow _) (((Hom.Same.of _).pow _).mul (.prod fun j _ => .pt j))]

theorem eventually_fixed : ∀ᶠ m in atTop, (A.gen n).Fixed (O.ham s B m).sub := (h.seed ne).eventually_fixed.mono fun _ => And.left

theorem tendsto_terms : Tendsto (fun m : ℕ => (m : ℝ)⁻¹ • NS.mk ((A.gen n).line u (O.ham s B m).sub)) atTop (𝓝 ((A.diag _).ns (O.whole u s B) - O.ball u s B)) :=
  h.rest_eq_cls ne pos top ▸ (h.seed ne).tendsto top pos (Growth.exists_big _ top)

theorem steady_rest : Steady ((A.diag _).ns (O.whole u s B) - O.ball u s B) :=
  mem_closure_of_tendsto (h.tendsto_terms ne pos top) ((h.eventually_fixed ne pos top).mono fun m x => ⟨_, x, _, by positivity, rfl⟩)

theorem le_hull {Z} {Λ : ℝ} (z : (A.gen n).Fixed (n := n) Z) (l : 0 ≤ Λ) : min (NS.mk ((A.gen n).line u Z) + ((A.diag _).ns (O.whole u s B) - O.ball u s B)).vol Λ ≤
    ((A.gen n).scaled u n).hull (fun i => Z ^ u i * (O.ham s B (u i)).sub) Λ := by
  have x := Exact.pow top z (Powers.tendsto_self top)
  have y := (h.seed ne).exact top pos (Growth.exists_big _ top)
  rw [h.rest_eq_cls ne pos top]
  exact (NS.cls_mul x.1 y.1 ▸ (x.mul y).hull_eq top l :).ge

theorem line_sup_le : ∀ ε > (0 : ℝ), ∃ σ > 0, ∀ᶠ m : ℕ in atTop, ∀ {P C J N D}, (A.gen n).Fixed P → subsystemClassMk C N D = .full P * O.ham s B m →
    ((A.gen n).var n).const J → J ≤ N → exc J D ≤ σ * exc N D → N ≤ C ⊔ J ⊔ D → NS.mk ((A.gen n).line u (sys (C ⊔ J) D)) ≤
      NS.mk ((A.gen n).line u P) + (m : ℝ) • ((A.diag _).ns (O.whole u s B) - O.ball u s B + ε • NS.H _) := fun _ e =>
  h.rest_eq_cls ne pos top ▸ (h.seed ne).line_sup_le top pos (Growth.exists_big _ top) e

end Small
end RankTwoForms.Hybrid.Origins₃
