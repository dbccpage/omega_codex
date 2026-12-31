import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.UpperBound.ShortTestFunctions
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.UpperBound.Coefficients
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.UpperBound.TranslatedJets
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.Tiling
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.CellRank

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta.Upper
open Filter Topology GaussianFoundations Maass RankTwoForms Half Lam MulOpposite MeasureTheory
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {J n : Type} [Finite J] [Fintype n] {ε w₀ w w' η c c' : ℝ}
  {L : Lam.Label K AffineLeaf Aff AffineTransversal} {Z : Set G} {V : Set Addr} {A A' : J → Addr → ℝ} {z : Hs}

theorem mostly_tile (mZ : MeasurableSet Z) (e : 0 < η) (p : 0 ≤ w) (l : w < w') (lc : c < c') {y : J → Bop K} (oy : ∀ a, Avoids L.toCuts (y a))
    (ny : ∀ a, ‖y a‖ ≤ 1) (len : ∀ᶠ M in atTop, ∀ᶠ m in atTop, w' ^ 3 * Many.length (fun a => (y a).val.ker) M (thinJetTests σ z η m w' A') / M ≤ c)
    {x : n → L.Fun} (hx : ∀ j, L.Le (x j) (weight w₀ w)) {α : Type} [Finite α] (mark : α → J) {r : α → ℝ} (pr : ∀ k, 0 < r k) (pt : α → AffineLeaf) (t : ℝ) :
    ∀ᶠ m in atTop, ∀ T (F : Finset D), IsTile m T → tileOver Z T ⊆ L.window → Mostly (cellUnit L.toCuts Z η * c') fun v =>
      ∀ k, ∀ a ∈ F, matL a ∈ matricesWithRowsInSubgroup m → r k < A' (mark k) (addr a) →
        ‖y (mark k) * box L.toCuts (tileOver Z T) z η (r k) (substitutionOp _ a (combine K x v)) (pt k)‖ ≤ (ℓ : ℝ) ^ t := by
  obtain ⟨C, coef⟩ := exists_coefficients σ p l w₀ η (1, 0) z A'
  obtain ⟨C', jets⟩ := (eventually_all.2 fun k => eventually_jet_le L.toJets z η (r k) (pt k)).exists
  have log := Real.log_pos Bop.one_lt
  have p' := p.trans_lt l
  obtain ⟨τ, len, pτ, pos, ratio⟩ := (((tendsto_id.const_mul_atTop log).eventually len).and <| (eventually_gt_atTop 0).and <|
    (eventually_gt_atTop (C + C' - t)).and ((tendsto_id.const_mul_atTop (sub_pos.2 lc)).eventually_ge_atTop (c' * (C + C' - t)))).exists
  filter_upwards [len, coef τ] with m len ⟨R, coef⟩ T F tile win
  let β := {k : α × F // matL k.2 ∈ matricesWithRowsInSubgroup m ∧ r k.1 < A' (mark k.1) (addr k.2)}
  have oper (k : β) := (isOper_boxPoly (σ := σ) η (r k.1.1) z).comp (isOper_slide (matL k.1.2))
  obtain ⟨𝕜, hz, has, le, lin⟩ := ((Coef.eventually_has z).and <| (eventually_all.2 fun k => Coef.eventually_has (pt k)).and <|
    (eventually_all.2 fun j => (hx j).eventually).and (eventually_all.2 fun k => eventually_ge_atTop (oper k).linear.choose)).exists
  refine (mostly_app (u := τ - C - C') (M := Real.log ℓ * τ) (R := R) (ρ := fun i => weight w₀ w i (1, 0)) L.toCuts
    (measurableSet_tileOver mZ tile.measurable) ny oy (over_thinJetTests hz e p' m A') (tendsto_card e p' m)
    (by have := Bop.one_lt; positivity) (sub_pos.2 pos) (fun k : β => mark k.1.1) (fun j => (hx j).1) le (isMetric_weight ..).toIsWeight oper
    (fun k => (oper k).linear.choose_spec.mono fun _ h => h _ (lin k)) (fun k => has k.1.1) ?_).mono ?_ fun v _ h k a mem cl lt => ?_
  · filter_upwards [coef, eventually_all.2 jets, eventually_all.2 fun k : β => eventually_exponent_lt_mul ((pr _).trans k.2.2) k.2.2] with i coef jets lt
    refine (coef 𝕜 hz).imp fun θ h f => ⟨(h f).1, fun k tests u => ?_⟩
    refine (jets k.1.1 𝕜 (fun y => f.1 (slide (matL k.1.2) y)) (C - τ) (f.2.1.comp (isFn_slide _)) (fun d e a b => ?_) u).trans
      (Lam.size_mono (le_of_eq (by ring)))
    exact NNReal.coe_le_coe.1 ((h f).2 _ tests (k.1.2, e) ⟨k.2.1, (Nat.cast_lt.2 b).trans (lt k)⟩ ⟨d, a⟩)
  · rw [Set.inter_eq_left.2 win, tile.real_tileOver mZ, div_le_iff₀ (sub_pos.2 pos), mul_assoc _ c']
    have := cellUnit_nonneg (L := L.toCuts) (Z := Z) (η := η)
    have one := Bop.one_lt
    simp only [id] at len ratio
    grw [← show c * τ ≤ c' * (τ - (C + C' - t)) by linarith, ← len, cellUnit]
    exact le_of_eq (by field_simp)
  · rw [box_substitutionOp]; exact (h ⟨(k, ⟨a, mem⟩), cl, lt⟩).trans_eq (congrArg _ (by ring))

omit [Datum] in
theorem dim_span_quot_le {M : Type} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] {S : Set M} {N : Submodule (Bop K)ᵐᵒᵖ M} {d}
    (h : ∀ (n : Type) [Fintype n] (x : n → M), (∀ j, x j ∈ S) → dim (Submodule.map (N.comap (combine K x)).mkQ ⊤) ≤ d) :
    dim ((Submodule.span _ S).map N.mkQ) ≤ d := by
  have : Submodule.span (Bop K)ᵐᵒᵖ S ≤ ⨆ F : Finset S, .span _ (.range fun j : F => j.1.1) :=
    Submodule.span_le.2 fun x m => Submodule.mem_iSup_of_mem {⟨x, m⟩} (Submodule.subset_span ⟨⟨_, Finset.mem_singleton_self _⟩, rfl⟩)
  refine (dim_mono (Submodule.map_mono this)).trans ?_
  rw [Submodule.map_iSup, dim_iSup_map (Monotone.directed_le fun _ _ l => by
    exact Submodule.span_mono (Set.range_subset_iff.2 fun j => ⟨⟨_, l j.2⟩, rfl⟩))]
  refine iSup_le fun F => ?_
  rw [← range_combine, ← Submodule.map_top, ← Submodule.map_comp, ← dim_map_ker, LinearMap.ker_comp, N.ker_mkQ]
  exact h _ _ fun j => j.1.2

theorem conditions_le (mZ : MeasurableSet Z) (mA : ∀ a, Measurable (A a)) (e : 0 < η) (p : 0 ≤ w) (l : w < w') (lc : c < c') (pc : 0 ≤ c')
    {Y : J → K.Sub Unit} (o : ∀ a, On (L.sites ∪ L.chart.sites)ᶜ (Y a)) (near : V ∈ 𝓝 0) (win : tileOver Z V ⊆ L.window)
    (thick : ∀ g ∈ Z, ∀ v ∈ V, ∀ a u, 0 < A a ((u - v) * g.1.1) → A a ((u - v) * g.1.1) < A' a u)
    (len : ∀ᶠ M in atTop, ∀ᶠ m in atTop, w' ^ 3 * Many.length Y M (thinJetTests σ z η m w' A') / M ≤ c) :
    conditions L.toCuts Z z η (thetas L w₀ w) A Y ≤ cellUnit L.toCuts Z η * c' := by
  classical
  choose y oy idem ny ker using fun a => exists_avoids (o a)
  obtain rfl := funext ker
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg cellUnit_nonneg pc) <|
    (dim_mono (Submodule.map_mono (thetas_le_span L))).trans (dim_span_quot_le fun n _ x hx => ?_)
  let f (k : J × Set.Ioi (0 : ℝ) × AffineLeaf) := L.jetAt k.2.2 ∘ₗ box L.toCuts (Z ×ˢ {u | k.2.1 ≤ A k.1 (-u)}) z η k.2.1 ∘ₗ L.left (y k.1) ∘ₗ combine K x
  refine (dim_quot_anti _ fun v h => ?_).trans (dim_quot_le_of_mostly f fun F ε pε => ?_)
  · rw [Submodule.mem_iInf] at h
    refine Submodule.mem_comap.2 ((Submodule.mem_iInf _).2 fun a => ?_)
    rw [(oy a).cell_sup_valued (idem a), Submodule.mem_comap, mem_cell]
    intro r
    obtain n | p := le_or_gt r 0
    exacts [by simp [box_of_nonpos (.inr n)], Jets.Fun.ext fun y => h (a, ⟨r, p⟩, y)]
  choose S carry using fun k : F => exists_points L w₀ w z η k.1.2.1 k.1.2.2 pε
  obtain ⟨t, carry⟩ := (eventually_all.2 carry).exists
  obtain ⟨m, most, T, sub, tile⟩ := ((mostly_tile mZ e p l lc oy ny len (fun j => (hx j).2) (fun k : Σ k, S k => k.1.1.1) (fun k => k.1.1.2.1.2)
    (·.2) t).and (eventually_exists_tile near)).exists
  obtain ⟨E, cl, cover⟩ := tile.exists_cover L.bounded
  replace win := (tileOver_mono le_rfl sub).trans win
  refine (most T (-E) tile win).mono le_rfl fun v int h k mem => carry ⟨k, mem⟩ _
    ((oy _).left_mem_sections (sum_mem fun j _ => Submodule.smul_mem _ _ (hx j).1)) ((oy _).le_left (.sum fun j _ => (hx j).2.smul_int (int j)) (ny _))
    {a ∈ E | k.2.1 < A' k.1 (addr (-a))} (measurableSet_tileOver mZ tile.measurable)
    (mZ.prod (measurableSet_le measurable_const ((mA _).comp measurable_neg))) win (fun x wx ⟨zx, r⟩ => ?_) fun a ha pt hp => ?_
  · obtain ⟨a, ha, hx⟩ := cover Z x (subset_closure wx) zx
    obtain ⟨-, v, hv, eq⟩ := mem_smul_tileOver.1 hx
    rw [Set.mem_ofPred_eq, eq, ← neg_mul, neg_add', ← map_neg] at r
    exact ⟨a, Finset.mem_filter.2 ⟨ha, r.trans_lt (thick _ zx v (sub hv) _ _ (k.2.1.2.out.trans_le r))⟩, hx⟩
  rw [Finset.mem_filter] at ha
  rw [← (oy _).left_substitutionOp, ← (oy _).left_box, (oy _).off.left_apply]
  exact h ⟨⟨k, mem⟩, pt, hp⟩ (-a) (Finset.neg_mem_neg ha.1) (by simpa using cl a ha.1) ha.2

end SteinbergRankThree.Coordinates.Theta.Upper
