import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Monotonicity.Defs
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FlatSystems.Flat
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Projections
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.HullAsTest
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.CostMonotonicity

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter

variable {E k k' P Ω Ω' : Lin} [Tensor E] [Tensor k] [Tensor k'] [Tensor P] [Tensor Ω] [Tensor Ω'] {f : SitedFieldEmbedding E k} {f' : SitedFieldEmbedding E k'} {R S : Set Site} {ι I : Type} {Λ : ℝ}

theorem Falling.raw_top_mul_eq_add [Complete Ω] {c : SubField Ω} {N : Ω.Sub Unit} {M : Sys Ω} (r : c.Rich) (n : c N) (m : c M.source) (l : 0 ≤ Λ) (Y) :
    (sys ⊤ (N ⊓ Y) * M).raw c Λ = (sys N Y * M).raw c Λ + M.raw c Λ * (1 - rk N) := by
  obtain ⟨N', n', h⟩ := r.exists_isCompl (Nullstellensatz.Constants.le_baseConstantPart n)
  have a := Sys.mul_add_quot n l le_top (N ⊓ Y) M
  have b := Change.preHull_mul_submodular (k := c) l N (N ⊓ Y) N' ⊥ M
  rw [sup_of_le_right inf_le_left, mul_comm (sys ⊤ N), Sys.unnormalizedHull_mul_const r m (by simp) (by simpa) l, Sys.rank_sys, excess_of_ge₂ le_top] at a
  rw [h.sup_eq_top, sup_bot_eq, mul_comm (sys N' ⊥), Sys.unnormalizedHull_mul_const r m (by simpa) (by simp) l, Sys.rank_sys, excess_of_ge₂ bot_le] at b
  have e := rk_sup_add_inf N N'
  rw [h.sup_eq_top, h.inf_eq_bot] at e
  simp only [rk_top, rk_bot, Nat.card_unique, Nat.cast_one] at a b e
  rw [Sys.unnormalizedHull_mul_congr (A := Y) (A' := N ⊓ Y) n m l (by simp)]
  exact le_antisymm (by linear_combination b + Sys.unnormalised_nonneg (X := sys (N ⊓ N') (N ⊓ Y ⊓ ⊥) * M) (k := c) l - M.raw c Λ * e) a

theorem Falling.map_inf (δ : Deg f f' R) {N Y} (n : On Rᶜ N) (y : On Rᶜ Y) (e : (sys (δ N) (δ Y)).rank = (sys N Y).rank) : δ (N ⊓ Y) = δ N ⊓ δ Y :=
  dist_eq_zero.1 ((δ.dist_inf n y).trans (by simpa [sub_eq_zero] using e.symm))

namespace Deg.Rises
variable {δ : Deg f f' R} {i : SitedFieldEmbedding k Ω} {i' : SitedFieldEmbedding k' Ω'} {p : SitedFieldEmbedding P Ω} {p' : SitedFieldEmbedding P Ω'} (h : δ.Rises i i' p p')
include h

theorem excess_pi_le [Fintype ι] {y : ι → k.Sub Unit} {a : ι → P.Sub Unit} {Z} (r : ∀ j, On Rᶜ (y j)) (s : ∀ j, On S (y j)) (o : ∀ j, On (S ∪ R)ᶜ (a j)) (z : On Rᶜ Z) :
    exc (p' Z) (.pi fun j => p' (a j) ⊔ i' (δ (y j))) ≤ exc (p Z) (.pi fun j => p (a j) ⊔ i (y j)) := by
  have pi {L : Lin} (a b : ι → L.Sub Unit) : (Lin.Sub.pi fun j => a j ⊔ b j) = .pi a ⊔ .pi b := by simp [pi_sup]
  refine sub_le_sub ?_ ?_
  · have := h (Class.pi _ r) (Class.sup _ z (Class.pi _ (X := a) fun j => by sites [o j]))
    have u := rk_sup_add_inf (i (.pi y)) (p (Z ⊔ .pi a)); have v := rk_sup_add_inf (i' (δ (.pi y))) (p' (Z ⊔ .pi a))
    rw [Emb.rk_eq, Emb.rk_eq, sup_comm] at u v
    rw [pi, pi, ← sup_assoc, ← sup_assoc, ← p.map_pi, ← p'.map_pi, ← i.map_pi, ← i'.map_pi, ← δ.map_pi r, ← Hom.map_sup, ← Hom.map_sup]
    linarith [δ.rk_eq (Class.pi _ r)]
  rw [rk_pi, rk_pi]
  refine Finset.sum_le_sum fun j _ => ?_
  simp [(On.indep_compl (On.inl (i.on (s j))) (p.on (o j))).symm.rk_sup, (On.indep_compl (i'.on (δ.on (r j) (s j))) (p'.on (o j))).symm.rk_sup, δ.rk_eq (r j)]

variable [Complete P] [IsRich P] [Complete Ω] [Complete Ω']

theorem hull_le (w : Weight I) [w.IsMean] {y : I → k.Sub Unit} {a : I → P.Sub Unit} {N T} (c : S.Countable) (t : T.Countable) (d : Disjoint (S ∪ R) T)
    (r : ∀ j, On Rᶜ (y j)) (s : ∀ j, On S (y j)) (o : ∀ j, On T (a j)) (n : On T N) (l : 1 ≤ Λ) :
    w.hull Λ (p' N) (fun j => p' (a j) ⊔ i' (δ (y j))) ≤ w.hull Λ (p N) fun j => p (a j) ⊔ i (y j) := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨m, pos, small⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_div_atTop_nhds_zero_nat Λ).sqrt.const_mul 3).eventually_lt_const (u := ε) (by simpa))).exists
  obtain ⟨_, ⟨G, -, rfl⟩, g, price, test⟩ := exists_mean_hullTest p'.rich_range ((c.union δ.countable).union t) l pos small
  rw [SitedFieldEmbedding.on_iff] at g; rw [Emb.rk_eq] at price
  refine (test w (On.inr (p'.on n)) fun j => Class.sup _ (On.inr (p'.on (o j))) (On.inl (i'.on (δ.on (r j) (s j))))).trans
    (add_le_add ?_ (mul_le_of_le_one_right e.le (rk_le_one _)))
  have mean := mean_hullTest_le w pos (On.inr (p.on n)) (fun j => Class.sup _ (On.inr (p.on (o j))) (On.inl (On.inl (i.on (s j))))) (p.on g)
  rw [Emb.rk_eq, price] at mean
  refine mean.trans' (Weight.mono _ fun z => ?_)
  have e {L : Lin} [Tensor L] (p : SitedFieldEmbedding P L) (A : Fin m → _) : exc ((p N).tens (p G)) (kernels A) = exc (p ((N.tens G).reindex (.prodComm ..))) (.pi A) := by
    rw [← excess_reindex (e := Equiv.prodComm ..), kernels]; simp [tens, show (Equiv.prodComm (Fin m) Unit).trans (.prodComm ..) = .refl _ from rfl]
  rw [hullTest, hullTest, Emb.rk_eq, Emb.rk_eq, e, e]
  exact div_le_div_of_nonneg_right (h.excess_pi_le (fun _ => r _) (fun _ => s _) (fun _ => On.compl (o _) d) (Class.reindex _ (Class.tens _ (by sites) (by sites)))) (rk_nonneg _)

variable [Complete E] [Complete k] {n : ℕ} {M : Sys (MultiSurfaceFunctions n P)}

theorem raw_degeneration_le {Y} (r : On Rᶜ Y) (m : (MultiSurfaceFunctions.const n P).range M.source) (l : 1 ≤ Λ) :
    (sys ⊤ (MultiSurfaceFunctions.map n i' (δ.upow _ Y)) * (MultiSurfaceFunctions.map n p').sysMap M).raw (MultiSurfaceFunctions.const n _).range Λ ≤
      (sys ⊤ (MultiSurfaceFunctions.map n i Y) * (MultiSurfaceFunctions.map n p).sysMap M).raw (MultiSurfaceFunctions.const n _).range Λ := by
  obtain ⟨y, _, o, rfl⟩ := exists_ultralimit_on r
  obtain ⟨S, c, s⟩ := HasLim.exists_on y
  obtain ⟨N, A, T, t, d, oN, oA, rfl⟩ := M.exists_off (c.union δ.countable)
  obtain ⟨N, -, rfl⟩ := Sys.source_mem_sys.1 m
  have s' := on_ultralimit (𝒰 := Fun.tuples n) (.of_forall s)
  rw [SitedFieldEmbedding.sysMap_sys, SitedFieldEmbedding.sysMap_sys, sys_mul_of_disjoint d (Class.top _) (SitedFieldEmbedding.on _ ((δ.upow _).on r s')) (SitedFieldEmbedding.on _ oN) (SitedFieldEmbedding.on _ oA),
    sys_mul_of_disjoint d (Class.top _) (SitedFieldEmbedding.on _ (On.inl s')) (SitedFieldEmbedding.on _ oN) (SitedFieldEmbedding.on _ oA), δ.degenerationUltrapower_ultralimit _ o]
  obtain ⟨a, _, oa, rfl⟩ := exists_ultralimit_on oA
  simp only [top_inf_eq, MultiSurfaceFunctions.map_const, SitedFieldEmbedding.uprod_ultralimit, ← ultralimit_sup, Sys.raw_sys_eq_unnormalisedHull, MultiSurfaceFunctions.rawHull_eq, sup_comm (i _), sup_comm (i' _)]
  exact h.hull_le _ c t d o s oa ((SitedFieldEmbedding.on_iff _).1 oN) l

theorem hull_mul_le [IsRich Ω] [IsRich Ω'] {X : Sys (MultiSurfaceFunctions n k)} {X'} (t : δ.Takes X X') (x : X.Over (MultiSurfaceFunctions.const n _).range ⊤) (m : M.Over (MultiSurfaceFunctions.const n _).range ⊤) (l : 0 ≤ Λ) :
    ((MultiSurfaceFunctions.map n p').sysMap M * (MultiSurfaceFunctions.map n i').sysMap X').hull (MultiSurfaceFunctions.const n _).range Λ ≤ ((MultiSurfaceFunctions.map n p).sysMap M * (MultiSurfaceFunctions.map n i).sysMap X).hull (MultiSurfaceFunctions.const n _).range Λ := by
  have map {k L : Lin} [Tensor k] [Tensor L] [Complete k] [Complete L] (i : SitedFieldEmbedding k L) {X : Sys _} (x : X.Over (MultiSurfaceFunctions.const n _).range ⊤) : ((MultiSurfaceFunctions.map n i).sysMap X).Over (MultiSurfaceFunctions.const n _).range ⊤ := by
    obtain ⟨N, A, rfl⟩ := X.exists_rep
    obtain ⟨⟨N, -, rfl⟩, -, p⟩ := Sys.over_sys.1 x
    rw [SitedFieldEmbedding.sysMap_sys, Sys.over_sys, Emb.excess_hom_eq, MultiSurfaceFunctions.map_const]
    exact ⟨SitedFieldEmbedding.range_self .., trivial, p⟩
  obtain ⟨N, Y, oN, oY, rfl, rfl, e⟩ := t
  have c : (MultiSurfaceFunctions.const n _).range (MultiSurfaceFunctions.map n i' (δ.upow _ N)) := by
    obtain ⟨N, -, rfl⟩ := Sys.source_mem_sys.1 x.source
    rw [δ.degenerationUltrapower_diag _ ((SitedFieldEmbedding.on_iff _).1 oN), MultiSurfaceFunctions.map_const]; exact SitedFieldEmbedding.range_self ..
  obtain o | o := le_total Λ 1
  · rw [((map p m).mul (map i x)).hull_of_le_one l o]
    exact Sys.hull_le (Sys.source_mem_mul (map p' m).source (by rwa [SitedFieldEmbedding.sysMap_sys, Sys.source_mem_sys])) l
  have key := h.raw_degeneration_le (Class.inf _ oN oY) m.source o
  have raw {L : Lin} [Tensor L] [Complete L] (p : SitedFieldEmbedding P L) : ((MultiSurfaceFunctions.map n p).sysMap M).raw (MultiSurfaceFunctions.const n _).range Λ = M.raw (MultiSurfaceFunctions.const n _).range Λ := by
    obtain ⟨N, A, rfl⟩ := M.exists_rep
    obtain ⟨N, -, rfl⟩ := Sys.source_mem_sys.1 m.source
    rw [SitedFieldEmbedding.sysMap_sys, Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, MultiSurfaceFunctions.map_const, MultiSurfaceFunctions.rawHull_map _ _ _ l]
  rw [Falling.map_inf (δ.upow _) oN oY e, Hom.map_inf, Hom.map_inf,
    Falling.raw_top_mul_eq_add (SitedFieldEmbedding.rich_range _) c (map p' m).source l, Falling.raw_top_mul_eq_add (SitedFieldEmbedding.rich_range _) (by simpa only [SitedFieldEmbedding.sysMap_sys, Sys.source_mem_sys] using (map i x).source) (map p m).source l,
    raw, raw, Emb.rk_eq, Emb.rk_eq, (δ.upow _).rk_eq oN, add_le_add_iff_right] at key
  simp only [Sys.hull_eq_div, Sys.rank_mul, SitedFieldEmbedding.rank_sysMap, e]
  exact div_le_div_of_nonneg_right (by simpa only [SitedFieldEmbedding.sysMap_sys, mul_comm] using key) (mul_pos m.pos x.pos).le

end Deg.Rises
end RankTwoForms.Hybrid
