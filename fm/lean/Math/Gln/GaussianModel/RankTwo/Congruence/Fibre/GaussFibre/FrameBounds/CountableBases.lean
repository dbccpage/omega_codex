import Gln.GaussianModel.RankTwo.GenericSurface.Bases.Main
import Gln.GaussianModel.RankTwo.Points.Values.Products
import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Counting.MultiplicityDistribution

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Set
open TopologicalSpace renaming IsSeparable → Sep
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {ν ν' : ℝ}

theorem rankModulo_minimiser_le_dist (p : 0 < ν) (lt : ν < ν') (A B : Ω.Sub Unit) :
    exc (minimiser k ν' ⊤ B) (minimiser k ν ⊤ A) ≤ ν * ν' / (ν' - ν) * dist A B := by
  have a := isMinimiser (k := k) (N := ⊤) (by simp) p.le A
  have b := isMinimiser (k := k) (N := ⊤) (by simp) (p.trans lt).le B
  generalize minimiser k ν ⊤ A = C at *; generalize minimiser k ν' ⊤ B = D at *
  have : exc (B ⊔ C) (A ⊔ C) ≤ dist A B := (excess_sup_sup ..).trans (by simpa [dist_comm] using excess_le_dist₂ B A)
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 lt)]
  have q := p.trans lt
  linear_combination ν' * a.exc_le_mul_exc_sup b.mem le_top + ν * b.mul_exc_sup_le_exc a.mem + ν * ν' * (this + excess_triangle₄ D (B ⊔ C) (A ⊔ C))

variable (k) in
theorem separable_minimisers {𝒜 : Set (Ω.Sub Unit)} (h : Sep 𝒜) : ∃ 𝒞, Sep 𝒞 ∧ ∀ A ∈ 𝒜, ∀ ν > 0, minimiser k ν ⊤ A ∈ 𝒞 := by
  obtain ⟨D, c, sub⟩ := h
  refine ⟨_, (c.image2 countable_univ fun B (q : ℚ) => minimiser k q ⊤ B).isSeparable.closure, fun A m ν p => Metric.mem_closure_iff.2 fun ε e => ?_⟩
  obtain ⟨μ, near, μ0, lt⟩ := ((Metric.tendsto_nhds.1 (Varieties.Printed.Counting.tendsto_minimiser (k := k) (N := ⊤) (by simp) p A) ε e).and (Ioo_mem_nhdsLT p)).exists
  obtain ⟨q, lo, hi⟩ := exists_rat_btwn lt
  obtain ⟨B, b, small⟩ := ((mem_closure_iff_frequently.1 (sub m)).and_eventually <| ContinuousAt.eventually_lt (g := fun _ => ε)
    (f := fun B => (q * ν / (ν - q) + μ * q / (q - μ)) * dist A B + dist (minimiser k μ ⊤ A) (minimiser k ν ⊤ A)) (by fun_prop) continuousAt_const (by simpa)).exists
  refine ⟨_, mem_image2_of_mem b (mem_univ q), ?_⟩
  grw [dist_eq_excess_add_excess, rankModulo_minimiser_le_dist (μ0.trans lo) hi, excess_triangle₄ (minimiser k q ⊤ B) (minimiser k μ ⊤ A), rankModulo_minimiser_le_dist μ0 lo, excess_le_dist₂, dist_comm B]
  linarith

variable (S : GenericSurface Ω)

theorem separable_bases : ∃ 𝒞 : Set (Ω.Sub Unit × Ω.Sub Unit), Sep 𝒞 ∧
    ∀ s t, ∀ ν > 0, ∀ ν' > 0, ∃ p ∈ 𝒞, sys p.1 p.2 = layerOf S.const (S.prod s) ν ν' * S.prod t := by
  obtain ⟨𝒜, a, prod⟩ : ∃ 𝒜, Sep 𝒜 ∧ ∀ s, ∃ A ∈ 𝒜, sys ⊤ A = S.prod s := by
    have : SecondCountableTopology Member := TopologicalSpace.secondCountableTopology_induced ..
    refine ⟨_, .iUnion fun n => TopologicalSpace.isSeparable_range (f := fun u : Fin n → Member => Points.Stable.prodKer S u S.member)
      (Continuous.finset_sup_apply fun _ _ => (perm _).continuous.comp (S.continuous_member.comp (continuous_apply _))), fun s => ?_⟩
    obtain ⟨s, rfl⟩ : ∃ l : List Member, l = s := Quot.exists_rep s
    exact ⟨_, mem_iUnion.2 ⟨_, s.get, rfl⟩, (Points.Stable.sys_prodKer S _ S.on_member).trans (Fin.prod_univ_fun_getElem s S.sys)⟩
  obtain ⟨𝒞, c, mem⟩ := separable_minimisers S.const a
  obtain ⟨T, count, on⟩ := exists_on_of_separable (a.union c)
  obtain ⟨g, d⟩ := Site.exists_disjoint count count
  refine ⟨_, ((c.prod c).prod (a.prod a)).image (f := fun p => (p.1.1, p.2.1 ⊔ p.1.2 ⊔ perm g p.2.2)) (by fun_prop), fun s t ν p ν' q => ?_⟩
  obtain ⟨⟨A, a, e⟩, B, b, e'⟩ := And.intro (prod s) (prod t)
  have m := mem A a ν p; have m' := mem A a ν' q
  refine ⟨_, ⟨((_, _), A, B), ⟨⟨m, m'⟩, a, b⟩, rfl⟩, ?_⟩
  have : layerOf S.const (sys ⊤ A) ν ν' = sys (minimiser S.const ν ⊤ A) (A ⊔ minimiser S.const ν' ⊤ A) := by
    obtain ⟨u, x, y⟩ := Sys.exists_perm ⊤ A
    have le (u) {ν} (p : 0 < ν) (A : Ω.Sub Unit) := ((isMinimiser (k := S.const) (N := ⊤) (by simp) p.le A).perm u).le_minimiser
    have eq {ν} (p : 0 < ν) := (le u p A).antisymm (by simpa [← perm_mul] using (perm u).mono (le u⁻¹ p (perm u A)))
    rw [layerOf, x, y, ← eq p, ← eq q, ← Hom.map_sup, sys_perm]
  rw [← e, ← e', this, ← sys_perm g ⊤ B, show perm g (⊤ : Ω.Sub Unit) = ⊤ by simp,
    sys_mul_of_disjoint d (on _ (.inr m)) (Class.sup _ (on _ (.inl a)) (on _ (.inr m')))
    (Class.top _) (On.image (on _ (.inl b)) g), inf_top_eq]

theorem whole_source {N A Z : Ω.Sub Unit} (x : S.spanning.Alg (sys N A)) (z : S.const Z) (c : IsCompl N Z) : letI X := sys ⊤ (N ⊓ A ⊔ Z)
    S.spanning.Alg X ∧ X.rank = exc N A ∧ (∀ i, ∀ Λ ≥ 0, (S.height i).tilt X Λ ≤ (S.height i).tilt (sys N A) Λ) ∧
    ∀ M : Sys Ω, M.Over S.const ⊤ → ∀ Λ ≥ 0, (X * M).hull S.const Λ = (sys N A * M).hull S.const Λ := by
  obtain ⟨n, f, p⟩ := Bases.Spanning.alg_sys.1 x
  have add {X Y : Ω.Sub Unit} (d : Disjoint X Y) : rk (X ⊔ Y) = rk X + rk Y := by simpa [d.eq_bot] using rk_sup_add_inf X Y
  have eq : N ⊓ (N ⊓ A ⊔ Z) = N ⊓ A := by rw [sup_comm, ← inf_sup_assoc_of_le _ inf_le_left, c.inf_eq_bot, bot_sup_eq]
  have sum := add c.1
  rw [c.sup_eq_top] at sum
  have rank : exc ⊤ (N ⊓ A ⊔ Z) = exc N A := by rw [excess_of_ge₂ le_top, add (c.1.mono_left inf_le_left), excess_eq_rank_sub_rank_inf₂]; linarith
  refine ⟨Bases.Spanning.alg_sys.2 ⟨by simp, Class.sup S.Formula (S.Formula.inf (S.formula_const n) f) (S.formula_const z), rank ▸ p⟩,
    by rwa [Sys.rank_sys], fun i Λ l => ?_, fun M m Λ l => ?_⟩
  · rw [Height.tilt_sys _ trivial trivial, Height.tilt_sys _ trivial trivial, rank, ← PHom.map_inf _ trivial trivial, top_inf_eq,
      PHom.map_sup _ trivial trivial, PHom.map_inf _ trivial trivial]
    gcongr; exact tiltHt_sup_neutral l ((S.height i).neutral z) _
  obtain ⟨⟨T, t, on, oa⟩, U, u, oz⟩ := And.intro (Sys.exists_sites N A) (exists_on Z)
  obtain ⟨N', A', V, -, d, on', oa', rfl⟩ := M.exists_off (t.union u)
  rw [disjoint_union_left] at d; obtain ⟨d, d'⟩ := d
  have n' := (Sys.over_sys.1 m).1
  have on : On Vᶜ N := by sites
  have oa : On Vᶜ A := by sites
  have ob : On Vᶜ (N ⊓ A ⊔ Z) := by sites
  have mul {X : Ω.Sub Unit} (o : On Vᶜ X) : rk (N' ⊓ X) = rk N' * rk X := by simpa using excess_inf_sup_of_on_compl₂ on' (Class.bot _) o (Class.bot _)
  have split : N' ⊓ N ⊔ N' ⊓ Z = N' ⊓ ⊤ := eq_of_le_of_rk_le (by simp) <| by
    rw [add (c.1.mono inf_le_right inf_le_right), mul on, mul (X := Z) (by sites), mul (Class.top _), sum, mul_add]
  rw [mul_comm, mul_comm (sys N A), sys_mul on' oa' (Class.top _) ob, sys_mul on' oa' on oa, Sys.hull_sys, Sys.hull_sys,
    excess_inf_sup_of_on_compl₂ on' oa' (Class.top _) ob, excess_inf_sup_of_on_compl₂ on' oa' on oa, rank, ← split,
    unnormalisedHull_sup_of_le (S.const.inf n' z) l (inf_le_right.trans (le_sup_right.trans le_sup_right)),
    unnormalisedHull_congr (A' := A' ⊔ A) (S.const.inf n' n) l (by rw [← inf_inf_sup on' oa' on ob, eq, inf_inf_sup on' oa' on oa])]

theorem exists_base_list : ∃ 𝒟 : Set (Ω.Sub Unit), 𝒟.Countable ∧ ∀ s t, ∀ ν > 0, ∀ ν' > 0, ∀ X, layerOf S.const (S.prod s) ν ν' * S.prod t = X →
    S.spanning.Alg X → ∀ ε > 0, ∃ B ∈ 𝒟, S.spanning.Alg (sys ⊤ B) ∧ (∀ i, ∀ Λ ≥ 0, (S.height i).tilt (sys ⊤ B) Λ ≤ Bases.deg S.height X i + ε) ∧
      ∀ M : Sys Ω, M.Over S.const ⊤ → ∀ Λ ≥ 0, |(sys ⊤ B * M).hull S.const Λ - (X * M).hull S.const Λ| ≤ ε * Λ := by
  obtain ⟨𝒞, c, mem⟩ := separable_bases S
  choose! Z z compl using fun (N : Ω.Sub Unit) (n : S.const N) => S.rich.exists_isCompl (le_baseConstantPart (k := S.const) n)
  obtain ⟨D, sub, count, dense⟩ := ((c.prod (.of_separableSpace univ)).mono
    (u := {p | p.1 ∈ 𝒞 ∧ S.spanning.Alg (sys p.1.1 p.1.2) ∧ Bases.deg S.height (sys p.1.1 p.1.2) = p.2}) fun _ h => ⟨h.1, trivial⟩).exists_countable_dense_subset
  refine ⟨_, count.image fun p => p.1.1 ⊓ p.1.2 ⊔ Z p.1.1, fun s t ν p ν' q X eq x ε e => ?_⟩
  obtain ⟨⟨N, A⟩, m, rfl⟩ := eq ▸ mem s t ν p ν' q
  dsimp only at x ⊢
  obtain ⟨n, -, pos⟩ := Bases.Spanning.alg_sys.1 x
  obtain ⟨⟨⟨N', A'⟩, d⟩, m, near⟩ := Metric.mem_closure_iff.1 (@dense ((N, A), Bases.deg S.height (sys N A)) ⟨m, x, rfl⟩)
    (min ε (ε * exc N A / 3)) (by positivity)
  obtain ⟨-, y, rfl : Bases.deg S.height (sys N' A') = d⟩ := sub m
  simp only [Prod.dist_eq, max_lt_iff, lt_min_iff] at near y
  have n' := (Bases.Spanning.alg_sys.1 y).1
  obtain ⟨C, c, i, le⟩ := S.rich.exists_isCompl_near (le_baseConstantPart (k := S.const) n) (z N' n')
  obtain ⟨⟨-, rank, -, hull⟩, alg, -, tilt, hull'⟩ := And.intro (whole_source S x c i) (whole_source S y (z _ n') (compl _ n'))
  refine ⟨_, ⟨_, m, rfl⟩, alg, fun i Λ l => (tilt i Λ l).trans ((y.rat.tilt_le i l).trans ?_), fun M o Λ l => le_of_mul_le_mul_left ?_ pos⟩
  · linarith [(abs_lt.1 ((dist_le_pi_dist _ _ i).trans_lt near.1.2)).1]
  have key := Varieties.Stable.abs_hull_sub_le (N := ⊤) (A := N ⊓ A ⊔ C) (A' := N' ⊓ A' ⊔ Z N') (by simp) o l
  have a : rk (N ⊓ Z N') ≤ exc N N' := by simpa [(compl _ n').inf_eq_bot] using excess_inf_inf N (Z N') N' (Z N')
  have b : exc ⊤ (N ⊔ Z N') ≤ exc N' N := by simpa [(compl _ n').sup_eq_top] using excess_sup_sup N' (Z N') N (Z N')
  grw [← Sys.rank_sys, rank, hull M o Λ l, top_inf_eq, top_inf_eq, dist_sup_sup, dist_inf_inf, le, a, b, ← dist_eq_excess_add_excess] at key
  linear_combination key + Λ * (2 * near.2.1.1.le + near.2.1.2.le)

end RankTwoForms.Congruence.Fibre
