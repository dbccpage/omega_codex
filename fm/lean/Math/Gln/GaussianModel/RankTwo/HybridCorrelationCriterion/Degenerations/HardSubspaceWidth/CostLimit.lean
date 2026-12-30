import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.HardSubspaceWidth.CostFunction
import Gln.GaussianModel.MaassForms.Variety.Order.Main

noncomputable section
namespace RankTwoForms.Hybrid.Narrow
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Finset Filter Topology
open Change (cost cost_functional_eq_div_rank_sub_hull preHull_mul_submodular)

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {K F : SubField Ω} {M : Sys Ω} {Λ : ℝ}

theorem cost_exists_sys_eq_hull_sub_hull (r : K.Rich) (le : K ≤ F) (m : M.Over K ⊤) (l : 0 ≤ Λ) : ∃ c : Cost K F, ∀ X : Sys Ω, X.Over K F → c.sys X = (X * M).hull K Λ - M.hull K Λ := by
  have o {A} (p : 0 < exc ⊤ A) {F : SubField Ω} (a : F A) := (Sys.over_sys (k := K)).2 ⟨K.top, a, p⟩
  have sup {A Q} (q : K Q) (i : Indep A Q) : cost K M Λ (A ⊔ Q) = (1 - rk Q) * cost K M Λ A := by
    obtain z | p := (exc_nonneg ⊤ Q).eq_or_lt
    · simp [cost, top_unique (excess_eq_zero₂.1 z.symm)]
    rw [cost, cost, Cut.excess_sup_of_indep₃ (by simp) i, ← top_inf_eq ⊤, ← Cut.sys_mul (by sites), top_inf_eq, mul_right_comm _ _ M,
      Sys.hull_mul_const r (Sys.source_mem_mul (by simp) m.source) (o p q) l]; ring
  refine ⟨⟨cost K M Λ, ⟨r, le, fun A => ?_, fun q => ?_, fun {A B} _ _ => ?_, fun _ => sup⟩, fun g A _ => ?_⟩, fun X x => ?_⟩
  · obtain z | p := (exc_nonneg ⊤ A).eq_or_lt
    · simp [cost, ← z]
    exact mul_nonneg p.le (sub_nonneg.2 (mul_comm M _ ▸ Sys.hull_le_mul r m.source (o p (F := ⊤) trivial) l))
  · simpa [cost, ← Sys.one_def] using sup (A := ⊥) q (by simp)
  · have h := div_le_div_of_nonneg_right (preHull_mul_submodular (k := K) l ⊤ A ⊤ B M) m.pos.le
    simp only [cost_functional_eq_div_rank_sub_hull m l, excess_eq_rank_sub_rank_inf₂, add_div, sup_idem, top_inf_eq] at h ⊢
    linear_combination h + M.hull K Λ * rk_sup_add_inf A B
  · rw [cost, cost, ← sys_perm g ⊤ A, ← (perm g).excess_hom_eq ⊤ A, Lax.map_top]
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, a, p⟩ := Sys.over_sys.1 x
  obtain ⟨D, d, -, compl⟩ := r.exists_isCompl_off (le_baseConstantPart n) Set.countable_empty (by simp)
  have const {N A} (n : K N) (a : K A) : (sys N A * M).raw K Λ = M.rank * M.hull K Λ * exc N A := by
    rw [mul_comm, Sys.unnormalizedHull_mul_const r m.source (by simpa) (by simpa) l, m.raw_eq_rank_mul_hull, Sys.rank_sys]
  have lo := Sys.mul_add_quot n l le_top (N ⊓ A) M
  have hi := preHull_mul_submodular (k := K) l N (N ⊓ A) D ⊥ M
  have e := Sys.unnormalizedHull_mul_congr (A := N ⊓ A) (A' := A) n m.source l (by simp)
  have rD : exc D ⊥ = exc ⊤ N := by simpa [excess_eq_rank_sub_rank_inf₂, eq_sub_iff_add_eq'] using rk_add_of_isCompl compl
  rw [sup_of_le_right inf_le_left, const K.top n, e] at lo
  rw [compl.sup_eq_top, sup_bot_eq, const d K.bot, e, rD] at hi
  have := m.pos
  rw [Cost.sys_eq _ n a, Cost.eq_unit _ (Class.inf _ (le n) a)]
  dsimp only
  rw [cost_functional_eq_div_rank_sub_hull m l, lo.antisymm' ((le_add_of_nonneg_right (Sys.unnormalised_nonneg l)).trans hi), (x.top.mul m).raw_eq_rank_mul_hull, Hulls.excess_inf_eq_add₂, top_inf_eq, Sys.rank_mul, Sys.rank_sys]
  field_simp; ring

theorem tiltHt_submodular {L : Lin} [World L] (l : 0 ≤ Λ) (A A' : L.Sub Unit) : tiltHt Λ (A ⊔ A') + tiltHt Λ (A ⊓ A') ≤ tiltHt Λ A + tiltHt Λ A' := by
  obtain ⟨B, b, -, e⟩ := exists_tiltHt' l A
  obtain ⟨B', b', -, e'⟩ := exists_tiltHt' l A'
  grw [← e, ← e', tiltHt_le l (Class.sup _ b b') (A ⊔ A'), tiltHt_le l (Class.inf _ b b') (A ⊓ A')]
  simp only [dist_eq_excess_add_excess]
  linear_combination ht_sup_add_inf b b' + Λ * Hulls.excess_submodular₄ B A B' A' + Λ * Hulls.excess_submodular₄ A B A' B'

theorem cost_exists_sys_eq_tilt (r : K.Rich) (h : Height K F) (l : 0 ≤ Λ) : ∃ c : Cost K F, ∀ X : Sys Ω, X.Over K F → c.sys X = h.tilt X Λ := by
  refine ⟨⟨fun A => tiltHt Λ (h.emb A), ⟨r, h.le, fun _ => tiltHt_nonneg l _, fun q => tiltHt_neutral l (h.neutral q), fun a b => ?_, fun {A Q} a q i => ?_⟩,
    fun g A a => by rw [h.emb.map_perm _ a, tiltHt_perm]⟩, fun X x => congrArg (· / X.rank) (Cost.eq_unit _ (Class.inf _ (h.le x.source) x.kernel))⟩
  · rw [h.emb.map_sup a b, h.emb.map_inf a b]; exact tiltHt_submodular l ..
  obtain ⟨R, U, c, -, _, _, _⟩ := i.exists_countable
  obtain ⟨D, d, _, compl⟩ := r.exists_isCompl_off (le_baseConstantPart q) c (by sites)
  have j : Indep A D := by sites
  have compl' : IsCompl (h.emb D) (h.emb Q) := .of_eq (by simp [← h.emb.map_inf (h.le d) (h.le q), compl.symm.inf_eq_bot, -PHom.map_inf])
    (by simp [← h.emb.map_sup (h.le d) (h.le q), compl.symm.sup_eq_top, -PHom.map_sup])
  have := tiltHt_inf_pow l (h.neutral d) (h.neutral q) compl' (h.indep a (h.le d) j) (h.indep a (h.le q) i)
  rw [Cut.pow_unit, h.emb.rk_eq (h.le d)] at this
  rw [show A ⊔ Q = A ⊓ D ⊔ Q by rw [eq_comm, ← sup_of_le_right (inf_le_right (a := A) (b := Q)), ← sup_assoc, ← j.inf_sup i, compl.symm.sup_eq_top]; simp,
    h.emb.map_sup (Class.inf _ a (h.le d)) (h.le q), h.emb.map_inf a (h.le d), tiltHt_sup l (h.neutral d) (h.neutral q) inf_le_right le_rfl compl'.disjoint,
    tiltHt_neutral l (h.neutral q), this, add_zero, show rk D = 1 - rk Q by simpa [eq_sub_iff_add_eq'] using rk_add_of_isCompl compl]

end

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι J : Type} [Fintype ι] [Fintype J] {𝓕 : Varieties Ω ι} {X Y : ∀ n, Sys (Ω n)}
  {Z : J → ∀ n, Sys (Ω n)} {p : I → ℝ} {d : J → I → ℝ} {P : ℝ} {D : J → ℝ}

theorem cost_rational_and_cls_sub_le_of_sys_le (x : 𝓕.Over X) (y : 𝓕.Rational Y) (z : ∀ j, 𝓕.Rational (Z j)) (tp : Tendsto p 𝓕.𝒰 (𝓝 P)) (pos : 0 < P) (td : ∀ j, Tendsto (d j) 𝓕.𝒰 (𝓝 (D j)))
    (d0 : ∀ j, 0 ≤ D j) (h : ∀ᶠ n in 𝓕.𝒰, ∀ c : Cost (𝓕.const n) (𝓕.field n), p n * (c.sys (X n) - c.sys (Y n)) ≤ ∑ j, d j n * (c.sys (Z j n) - c.sys (Y n))) :
    𝓕.Rational X ∧ P • (𝓕.cls X - 𝓕.cls Y) ≤ ∑ j, D j • (𝓕.cls (Z j) - 𝓕.cls Y) := by
  replace h := h.and (x.and (y.over.and (eventually_all.2 fun j => (z j).over)))
  have r : 𝓕.Rational X := by
    refine (x.rational (a := fun i => (∑ j, D j * 𝓕.deg (Z j) i) / P + 𝓕.deg Y i) fun i Λ => ?_).1
    have l := Λ.cast_nonneg (α := ℝ)
    have := le_of_tendsto_of_tendsto (tp.mul ((x.tendsto_tilt i l).sub (y.over.tendsto_tilt i l)))
      (tendsto_finsetSum univ fun j _ => (td j).mul (((z j).over.tendsto_tilt i l).sub (y.over.tendsto_tilt i l))) <| h.mono fun n ⟨h, x, y, z⟩ => by
        obtain ⟨c, e⟩ := cost_exists_sys_eq_tilt (𝓕.term n).rich ((𝓕.term n).height i) (𝓕.mul_unit_nonneg_for_price l n)
        simpa only [e _ x, e _ y, e _ (z _), sum_div, mul_div_assoc, sub_div] using div_le_div_of_nonneg_right (h c) (𝓕.unit_pos n).le
    rw [← sub_le_iff_le_add, le_div_iff₀' pos]
    grw [← y.tilt_le i Λ, this]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by linarith [(z j).tilt_le i Λ, y.over.tilt_nonneg i l]) (d0 j)
  have := Varieties.sum_cls_nonneg (𝓕 := 𝓕) (X := Sum.elim Z fun b => bif b then X else Y) (p := Sum.elim d fun b => bif b then fun n => -p n else fun n => p n - ∑ j, d j n)
    (q := Sum.elim D fun b => bif b then -P else P - ∑ j, D j) (by simp; ring) (by simp [r, y, z]) (by simp [td, tp.neg, tp.sub (tendsto_finsetSum _ fun j _ => td j)])
    (h.mono fun n ⟨h, x, y, z⟩ M m Λ l => by
      obtain ⟨c, e⟩ := cost_exists_sys_eq_hull_sub_hull (𝓕.term n).rich (𝓕.term n).le m l
      have := h c
      simp only [e _ x, e _ y, e _ (z _), mul_sub, sum_sub_distrib, ← sum_mul] at this
      simp; linarith) (h.mono fun n ⟨_, x, y, z⟩ => by simp [x.source, y.source, (z _).source])
  refine ⟨r, sub_nonneg.1 (this.trans_eq ?_)⟩
  simp [smul_sub, ← sum_smul]; module

end RankTwoForms.Hybrid.Narrow
