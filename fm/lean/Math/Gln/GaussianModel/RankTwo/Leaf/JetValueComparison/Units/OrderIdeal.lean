import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.RotationDensity

noncomputable section
namespace RankTwoForms.Leaf.JetValueComparison
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset MeasureTheory
open Angle (spot mesh)

variable {τ : Scale} {F : Lin} [Tensor F] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {T : Sys 𝓛} {δ w e m : ℝ} {d v : ℕ} {S : Set Site} {χ : Angle → ℝ}

theorem mean_swap {f : Angle → Angle → ℝ} (h : Continuous f.uncurry) : (mean fun θ => mean (f θ)) = mean fun s => mean (f · s) := by
  have e {f : Angle → Angle → ℝ} (h : Continuous f.uncurry) : (mean fun θ => mean (f θ)) = ∫ θ, ∫ s, f θ s := by
    simp only [fun θ => mean_eq (h.uncurry_left θ)]
    exact mean_eq (by simpa using continuous_parametric_integral_of_continuous (μ := volume) h isCompact_univ)
  rw [e h, e (f := fun s θ => f θ s) (h.comp continuous_swap), integral_integral_swap_of_hasCompactSupport h (.of_compactSpace _)]

theorem continuous_zeros (c : Continuous χ) (h : ∀ θ, χ θ ∈ Set.Icc (0 : ℝ) v) : Continuous fun θ => 𝒜.zeros v 0 (χ θ) := by
  refine (LipschitzOnWith.mk_one fun a p b q => ?_).continuousOn.comp_continuous c h
  wlog l : a ≤ b generalizing a b
  · simpa only [dist_comm] using this b q a p (le_of_not_ge l)
  rw [dist_eq_excess_add_excess, excess_of_ge₂ (𝒜.zeros_anti l), excess_eq_zero₂.2 (𝒜.zeros_anti l), 𝒜.rk_zeros p.1 p.2, 𝒜.rk_zeros q.1 q.2, Real.dist_eq]; grind

def Sys.ideal (T : Sys 𝓛) (d v : ℕ) (χ : Angle → ℝ) (θ : Angle) : F.Sub (Fin v) :=
  (range d).inf fun j => T.jet v (θ + spot d j) ⊔ 𝒜.zeros v 0 (χ (θ + spot d j))

theorem Sys.exists_ranks (T : Sys 𝓛) (p : 0 < w) {n : ℕ} (l : n * w ≤ v) : ∃ g : Angle → ℝ, Continuous g ∧ 0 ≤ g ∧ Bdd g ∧ mean g ≤ (n + 1) * T.size ∧
    ∀ θ, ∀ a ∈ Set.Icc 0 (n * w), exc ⊤ (T.jet v θ ⊔ 𝒜.zeros v 0 a) ≤ (a + w) * corank T.fn + g θ := by
  refine ⟨fun θ => ∑ k ∈ range (n + 1), |exc ⊤ (T.jet v θ ⊔ 𝒜.zeros v 0 (k * w)) - k * w * corank T.fn|, by fun_prop, fun _ => by dsimp; positivity, by fun_prop, ?_,
    fun θ a m => ?_⟩
  · refine (mean.map_sum ..).trans_le ((sum_le_card_nsmul _ _ T.size fun k m => ?_).trans (by simp))
    rw [mean_eq]; simpa [jetRank_up, corank] using 𝓛.jets_rank T.jets v (k * w) ⟨by positivity, by grw [mem_range_succ_iff.1 m, l]⟩
  have k : ⌈a / w⌉₊ * w ≤ a + w := by grw [Nat.ceil_lt_add_one (div_nonneg m.1 p.le)]; apply le_of_eq; field_simp
  refine (excess_mono₃ le_rfl (sup_le_sup_left (𝒜.zeros_anti ((div_le_iff₀ p).1 (Nat.le_ceil _))) _)).trans <| le_trans (sub_le_iff_le_add'.1 (le_abs_self _)) <|
    add_le_add (mul_le_mul_of_nonneg_right k T.isFn.corank_nonneg) ?_
  exact single_le_sum (f := fun k : ℕ => |exc ⊤ (T.jet v θ ⊔ 𝒜.zeros v 0 (k * w)) - k * w * corank T.fn|) (by simp)
    (mem_range_succ_iff.2 (Nat.ceil_le.2 ((div_le_iff₀ p).2 m.2)))

theorem Sys.excess_inf_jets (T : Sys 𝓛) {a : ℚ} (p : 0 ≤ a) (l : (a : ℝ) ≤ v) (θ) {I : Finset ℕ} (i : I ⊆ range d) :
    exc (I.inf fun j => T.jet v (θ + spot d j) ⊔ 𝒜.zeros v 0 a) ((I.inf fun j => T.jet v (θ + spot d j)) ⊔ 𝒜.zeros v 0 a) ≤
      ∑ j ∈ I, exc ⊤ (((T.part d).sup T).jet v (θ + spot d j) ⊔ 𝒜.zeros v 0 a) := by
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert k I lt ih =>
    rw [insert_subset_iff, mem_range] at i
    have e : (T.part d).jet v (θ + spot d k) ≤ I.inf fun j => T.jet v (θ + spot d j) := Finset.le_inf fun j m =>
      have ⟨_, m, e⟩ := exists_spot_add_spot_eq (lt j m) i.1; (Finset.inf_le m).trans (by simp [add_assoc, e])
    have x := IsIdeal.excess_inf_sup_zeros_le (Γ := I.inf fun j => T.jet v (θ + spot d j)) (inf_induction (fun _ _ => le_top) (fun _ h _ => h.inf) fun _ _ => T.isIdeal _ _)
      (T.isIdeal v (θ + spot d k)) p l
    have step {P Q J U : F.Sub (Fin v)} : exc ((J ⊔ U) ⊓ Q) (J ⊓ P ⊔ U) ≤ exc (P ⊓ (J ⊔ U)) (P ⊓ J ⊔ U) + exc Q (P ⊔ U) := by
      grw [inf_comm _ Q, inf_comm J, excess_triangle₄ _ ((P ⊔ U) ⊓ (J ⊔ U)), excess_inf_right_le, sup_comm P U, sup_inf_assoc_of_le _ le_sup_right, excess_sup_le₂ U,
        excess_eq_zero₂.2 le_sup_right, zero_add, add_comm]
    grw [inf_insert, inf_insert, step, x, ih i.2, sum_insert fun m => (lt k m).false, Sys.sup_jet]
    exact add_le_add (excess_mono₃ le_rfl (by gcongr)) le_rfl

theorem Label.mean_excess_ideal_le (h : Label S d δ T) (p : 0 < w) (b : ∀ θ, χ θ ∈ Set.Icc 0 (m - w)) (l : m ≤ v)
    (slow : ∀ θ, ∀ r, ‖r‖ ≤ 3 * mesh d → dist (χ (θ + r)) (χ θ) ≤ w / 2) (s) :
    (mean fun θ => exc (T.ideal d v (χ · + w) θ) (T.jet v (θ + s) ⊔ 𝒜.zeros v 0 (χ (θ + s)))) ≤ (4 * m + 6) * (d * (d * δ)) := by
  have q : 0 ≤ m := by linarith [(b 0).1, (b 0).2]
  let X : Sys 𝓛 := .all (around d s) fun j => T.rot (spot d j)
  let f (θ) := exc ⊤ (((T.part d).sup T).jet v θ ⊔ 𝒜.zeros v 0 m)
  have con : Continuous f := by fun_prop
  have h₁ := X.mean_excess_jet_le (T.rot s) q l (c := δ) (h.between.mono fun z h => h s)
  have h₂ := (abs_le.1 (((T.part d).sup T).abs_mean_le q l)).2
  have h₃ := ((T.part d).sup T).isFn.le_rank (c := 1 - 3 * (d * δ)) (h.ranks.mono fun z h => by simpa [exc, add_comm] using h.2.2)
  refine (mean.mono (g := fun θ => ∑ j ∈ range d, f (θ + spot d j) + exc (X.jet v θ) ((T.rot s).jet v θ ⊔ 𝒜.zeros v 0 m)) fun θ => ?_).trans ?_
  · obtain ⟨a, a₁, a₂⟩ := exists_rat_btwn (lt_add_of_pos_right (χ (θ + s)) (half_pos p))
    have am : (a : ℝ) ≤ m := by linarith [(b (θ + s)).2]
    have : T.ideal d v (χ · + w) θ ≤ (around d s).inf fun j => T.jet v (θ + spot d j) ⊔ 𝒜.zeros v 0 a := Finset.le_inf fun j k => by
      have := (abs_le.1 (slow (θ + spot d j) _ (mem_around.1 k).2)).2
      rw [add_add_sub_cancel] at this
      exact (Finset.inf_le (around_subset s k)).trans (by gcongr; linarith)
    refine (excess_triangle₄ _ (X.jet v θ ⊔ 𝒜.zeros v 0 a) _).trans (add_le_add ((excess_mono₃ this le_rfl).trans ?_) ((excess_sup_le₂ ..).trans ?_))
    · exact (T.excess_inf_jets (mod_cast (b _).1.trans a₁.le) (am.trans l) θ (around_subset s)).trans <|
        (sum_le_sum fun _ _ => excess_mono₃ le_rfl (sup_le_sup_left (𝒜.zeros_anti am) _)).trans <|
        sum_le_sum_of_subset_of_nonneg (around_subset s) fun _ _ _ => exc_nonneg ..
    · rw [excess_eq_zero₂.2 (le_sup_of_le_right (𝒜.zeros_anti a₁.le)), add_zero]
      exact excess_mono₃ le_rfl (sup_le_sup_left (𝒜.zeros_anti (a₁.le.trans am)) _)
  have e : mean f ≤ (3 * m + 2) * (d * δ) := by
    rw [Sys.sup_size, corank] at h₂
    linarith [h.size_eq, h.size_part, h.le_mul, mul_le_mul_of_nonneg_left h₃ q]
  have : d * δ ≤ d * (d * δ) := by gcongr; exact h.le_mul
  grw [Weight.map_add, mean_sum con, e, h₁]
  linarith [show X.size ≤ _ from h.sum_size (around_subset s), show (T.rot s).size = δ from h.size_eq, h.le_mul, h.error, mul_le_mul_of_nonneg_left (h.le_mul.trans this) q]

theorem Label.exists_typical (h : Label S d δ T) (p : 0 < w) (c : Continuous χ) (b : ∀ θ, χ θ ∈ Set.Icc 0 (m - w)) (l : m ≤ v)
    (slow : ∀ θ, ∀ r, ‖r‖ ≤ 3 * mesh d → dist (χ (θ + r)) (χ θ) ≤ w / 2) {g} (bg : Bdd g) (small : mean g + (4 * m + 6) * (d * (d * δ)) < e) :
    ∃ θ, g θ + (mean fun s => exc (T.ideal d v (χ · + w) θ) (T.jet v s ⊔ 𝒜.zeros v 0 (χ s))) < e := by
  have main (f : Angle → Angle → ℝ) (cf : Continuous f.uncurry) (k : ∀ s, (mean fun θ => f θ (θ + s)) ≤ (4 * m + 6) * (d * (d * δ))) :
      ∃ θ, g θ + mean (f θ) < e := by
    by_contra! n
    obtain ⟨C, b⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
    refine small.not_ge ((mean.const_le n (bg.add ⟨C, fun _ => mean.abs_le_const fun _ => b (_, _) trivial⟩)).trans ?_)
    rw [Weight.map_add, add_le_add_iff_left, funext fun θ => (mean_add (cf.uncurry_left θ) θ).symm,
      mean_swap (f := fun θ s => f θ (s + θ)) (cf.comp (continuous_fst.prodMk (continuous_snd.add continuous_fst)))]
    exact mean.le_const (fun s => by simpa only [add_comm s] using k s) ⟨C, fun _ => mean.abs_le_const fun _ => b (_, _) trivial⟩
  have c₁ := continuous_zeros (𝒜 := 𝒜) (v := v) c fun θ => ⟨(b θ).1, by linarith [(b θ).2]⟩
  have c₂ := continuous_zeros (𝒜 := 𝒜) (v := v) (c.add_const w) fun θ => ⟨add_nonneg (b θ).1 p.le, by linarith [(b θ).2]⟩
  have c₃ : Continuous (T.ideal d v (χ · + w)) := .finset_inf_apply fun _ _ => ((T.continuous v).sup c₂).comp (continuous_add_const _)
  exact main (fun θ s => exc (T.ideal d v (χ · + w) θ) (T.jet v s ⊔ 𝒜.zeros v 0 (χ s))) (continuous_excess₃ c₃.fst' ((T.continuous v).sup c₁).snd')
    (h.mean_excess_ideal_le p b l slow)

variable (𝓛) in
theorem exists_ideal (c : Continuous χ) (pos : ∀ θ, 0 ≤ χ θ) (p : 0 < w) : ∀ᶠ d in atTop, ∀ e > 0, ∀ᶠ δ in 𝓝 0, ∀ S (T : Sys 𝓛), Label S d δ T → ∀ᶠ v in atTop,
    ∃ Δ, IsIdeal 𝒜 Δ ∧ exc ⊤ Δ ≤ (∫ θ, χ θ) + 3 * w ∧ (mean fun θ => exc Δ (T.jet v θ ⊔ 𝒜.zeros v 0 (χ θ))) ≤ e := by
  obtain ⟨m, b⟩ := (isCompact_range c).bddAbove
  obtain ⟨n, l⟩ := exists_lt_nsmul p (m + w)
  replace b (θ) : χ θ ∈ Set.Icc 0 (n * w - w) := ⟨pos θ, by rw [nsmul_eq_mul] at l; linarith [b ⟨θ, rfl⟩]⟩
  filter_upwards [eventually_dist_add_le_of_norm_le_mesh c (half_pos p), eventually_gt_atTop 0] with d slow d₀ e q
  have small (e : ℝ) (q : 0 < e) : ∀ᶠ δ : ℝ in 𝓝 0, d * ((n + 1) * δ) + (4 * (n * w) + 6) * (d * (d * δ)) < e :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  have : ∀ᶠ δ : ℝ in 𝓝 0, d * (mean χ + 5 / 2 * w) * (δ + 1 / d) + w / 4 < mean χ + 3 * w :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp; field_simp; linarith)
  filter_upwards [small (min e (w / 4)) (by positivity), this] with δ small cost S T h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (n * w)] with v l
  obtain ⟨g, cg, g₀, bg, mg, rank⟩ := T.exists_ranks p l
  obtain ⟨θ, k⟩ := h.exists_typical p c b l slow (g := fun θ => ∑ j ∈ range d, g (θ + spot d j)) (by fun_prop) (by grw [mean_sum cg, mg, h.size_eq]; exact small)
  rw [lt_min_iff] at k
  refine ⟨T.ideal d v (χ · + w) θ, inf_induction (fun _ _ => le_top) (fun _ h _ => h.inf) fun j _ =>
    (T.isIdeal _ _).sup (isIdeal_zeros 𝒜 (by linarith [(b (θ + spot d j)).2])), ?_, k.1.le.trans' (le_add_of_nonneg_left (sum_nonneg fun _ _ => g₀ _))⟩
  have riemann := mul_mean_le_sum (η := w / 2) d₀ c.neg (fun θ r m => by simp; linarith [(abs_le.1 (slow θ r m)).1]) θ
  simp only [Pi.neg_def, Weight.map_neg, sum_neg_distrib] at riemann
  have s : ∑ j ∈ range d, (χ (θ + spot d j) + w + w) ≤ d * (mean χ + 5 / 2 * w) := by simp [sum_add_distrib]; linarith
  refine (excess_finsetInf_le_sum₅ ..).trans ((sum_le_sum fun j _ => rank _ _ ⟨add_nonneg (pos _) p.le, le_sub_iff_add_le.1 (b _).2⟩).trans ?_)
  rw [sum_add_distrib, ← sum_mul, ← mean_eq c]
  linarith [mul_le_mul s (sub_le_iff_le_add.1 (abs_le.1 h.corank_near).2) T.isFn.corank_nonneg ((sum_nonneg fun j _ => by linarith [pos (θ + spot d j)]).trans s),
    lt_of_add_lt_of_nonneg_left k.2 (mean.nonneg (fun _ => exc_nonneg ..) (Bdd.exc ..))]

end RankTwoForms.Leaf.JetValueComparison
