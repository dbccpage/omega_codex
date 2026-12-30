import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Lamination.SectionsFromScalars
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Lamination.PositiveTwists
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Lamination.NegativeTwists

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Function Finset SteinbergForms.Frame
open SteinbergRankThree (AdicField)

variable [SteinbergForms.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S : Variety K 𝔾 Lam.Point} {V E I : Type} [Fintype V]
  [DecidableEq V] {F : Twigs 𝔾 V E I} {T : V → Frame K 𝔾 Lam.Point} {κ η : ℝ} {t : Width}

theorem free_step (R : Minors.Roots K V) (l : κ < 1) (i) : (cox R).Free (within σ (F.tips i)).toSubmonoid (F.step T κ i) :=
  sum_induction _ _ (fun _ _ => .add) (.zero _) fun e m => free_single (e := F.tips i) ⟨e, m⟩ ((width_pos _).smul (sub_pos.2 l))

theorem exists_star (small : ∀ e, S.Small (F.cell e)) {a : Finset E} {o} (h : ∀ e ∈ a, F.src e = o ∧ (F.cell e).supp ⊆ S.nhd) :
    ∃ X : Star V S, X.In F.toForest ∧ X.root = o ∧ X.leaves = a.image F.tip ∧ X.slack = S.bound • ∑ e ∈ a, (F.cell e).peak ∧
      ∏ v ∈ X.leaves, (X.cell v).area = ∏ e ∈ a, (F.cell e).area := by
  have e := F.injective.extend_apply F.cell 0
  exact ⟨⟨o, a.image F.tip, extend F.tip F.cell 0, by simp only [mem_image]; rintro _ ⟨f, m, rfl⟩; exact e f ▸ (h f m).2⟩, ⟨small, by grind⟩, rfl, rfl, by simp [Star.slack, sum_image F.injective.injOn, e],
    by simp [prod_image F.injective.injOn, e]⟩

omit [DecidableEq V] in
theorem sum_peak_le [Fintype E] (f : F.Fits S.toFrames T η t) (p : 0 < η) (t₀ : t.Pos) {n : ℕ} (c : Fintype.card V ≤ n) :
    S.bound • ∑ e ∈ F.thin, (F.cell e).peak ≤ (S.bound * n * η) • t := by
  have := S.bound_pos; have := t₀.le
  grw [sum_le_card_nsmul _ _ (η • t) fun e m => by grw [(f.peak_le m).1, f.width_le], nsmul_le_nsmul_left (smul_nonneg p.le this) ((F.card_le _).trans c)]
  exact le_of_eq (by module)

omit [SteinbergForms.Datum] in
theorem eventually_mul_lt (c : ℝ) (p : 0 < κ) : ∀ᶠ η in 𝓝[>] 0, 0 < η ∧ c * η < κ :=
  eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)))

set_option maxHeartbeats 800000

variable (h : IsLam S)
include h

theorem IsLam.regular : S.Regular := fun n ε ε₀ => by
  obtain ⟨κ, k, κ₀, κ₁⟩ := ((h.eventually_cohLe (n + 1) ε₀).and (Ioo_mem_nhdsGT one_pos)).exists
  filter_upwards [k] with η k V E I _ _ _ _ F T t cV cI f
  classical
  wlog t₀ : t.Pos generalizing t with H
  · have e : IsEmpty V := ⟨fun v => t₀ fun j => ((T v).width_pos j).trans_le (f.width_le v j)⟩
    have := F.tip.isEmpty
    simpa [Twigs.unit, eq_empty_of_isEmpty] using H 1 { f with width_le := e.elim } fun _ => one_pos
  refine zero_add (ε * _) ▸ k (by omega) (by omega) (by simp; omega) f t₀ le_rfl (by simp) fun R g N _ dom good => ?_
  have G := h.good (R := R) (g := g) f.small
  obtain ⟨x, p, r⟩ := Cox.exists_regular (S := {N, mod S R g F.toForest}) (free_step (F := F) (T := T) R κ₁) (by simp) (by simp [*]) univ
  exact ⟨fun i _ => x i, fun i _ => ⟨(p i).1, good.cuts_empty _ x ▸ r N (by simp) ∅ (by simp) i (by simp) (by simp)⟩, (sum_eq_zero fun j m =>
    (multiCubeCohomologyDim_one (G.top.cube (p · |>.2) _) (G.bot.cube (p · |>.2) _) _).symm.trans ((r _ (by simp)).cubeCohomDim_eq_zero_of_lt_card G (p · |>.2) dom (by simpa using m))).trans_le bot_le⟩

theorem IsLam.positive : S.Positive := fun n ν ν₀ ε ε₀ => by
  have L : 0 ≤ 𝔾.loss ν := by unfold DimGroup.loss; positivity
  obtain ⟨ζ, ⟨ζ₀, ζ₁⟩, -, ζ₂⟩ := ((eventually_mul_lt (𝔾.loss ν) (half_pos ε₀)).and (eventually_mul_lt 1 (by positivity : (0 : ℝ) < (8 * ν : ℝ)⁻¹))).exists
  obtain ⟨κ, k, κ₀, κ₁⟩ := ((h.eventually_cohLe (n + 𝔾.gens ν + 2) (half_pos ε₀)).and (Ioo_mem_nhdsGT one_pos)).exists
  filter_upwards [k, eventually_mul_lt (S.bound * n) ζ₀] with η k ⟨η₀, thin⟩ V E I _ _ _ _ _ F T t o b δ cV f star all one b₁ ⟨δ₀, δ₁⟩ narrow thick ⟨lo, hi⟩
  classical
  have t₀ : t.Pos := fun j => ((T o).width_pos j).trans_le (f.width_le o j)
  choose a e using fun i => card_eq_one.1 (one i)
  have cI : Fintype.card I ≤ n := (Fintype.card_le_of_injective a fun i j q => F.disjoint.eq (by simp [e, q])).trans ((F.card_le univ).trans cV)
  have r₀ : 1 ≤ 𝔾.gens ν := Nat.one_le_pow _ _ (by simp)
  have U := F.unit_nonneg (T := T) t₀.le; have v₀ := 𝔾.vol_pos t₀
  have A₀ (e) := div_nonneg (F.cell e).area_nonneg v₀.le
  have A₁ : ∏ e ∈ F.thinᶜ, (F.cell e).area / 𝔾.vol t ≤ 1 := prod_le_one₀ (fun e _ => A₀ e) fun e _ => (div_le_one v₀).2 <| le_trans (by
    simpa [Frame.rk_space, unit_pos] using (S.exc_K ⟨f.mem _, (star e).2, (f.toWide.peak_le e).2⟩ S.nonempty.some).ge.trans (excess_le_rk₂ ..))
      (𝔾.vol_mono (width_pos _).le (f.width_le (F.tip e)))
  have A₂ := prod_nonneg fun e (_ : e ∈ F.thinᶜ) => A₀ e
  refine (k (c := 𝔾.loss ν * (δ + ζ) * ((∏ e ∈ F.thinᶜ, (F.cell e).area / 𝔾.vol t) * F.unit T t)) (by omega) (by omega) (by simp; omega) f t₀ (by positivity)
    (fun i => ⟨by split <;> simp <;> omega, .inr (one i)⟩) fun R g N unit dom good => ?_).mono (by
      linarith [mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (mul_nonneg L ζ₀.le) A₁).trans ζ₁.le) U])
  obtain ⟨X, x, root, leaves, slack, area⟩ := exists_star f.small (a := univ) fun e _ => star e
  replace all : X.all = univ := eq_univ_of_forall fun v => by simpa [Star.all, root, leaves, or_iff_not_imp_left] using all v
  have step : F.step T κ = fun i => Pi.single (F.tip (a i)) ((1 - κ) • F.width T i) := by ext1; simp [Twigs.step, Twigs.width, e]
  have pos (i) : (F.width T i).Pos := by simpa [Twigs.width, e] using width_pos _
  have less (i) := smul_le_of_le_one_left (pos i).le (sub_le_self 1 κ₀.le)
  have total : X.total (F.base T κ) + ∑ i, (1 - κ) • F.width T i = ∑ v, (T v).width := by
    simpa only [step, map_add, map_sum, X.total_single (all ▸ mem_univ _), X.total_apply (T · |>.width), all] using congrArg X.total (F.base_add T κ)
  have P (j) : X.slack j ≤ (ζ + δ) * t j := by
    rw [slack, ← sum_add_sum_compl F.thin, smul_add, add_mul]
    exact add_le_add ((sum_peak_le f η₀ t₀ cV j).trans (mul_le_mul_of_nonneg_right thin.le (t₀ j).le)) (thick j)
  have ν₁ : (ν : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one ν
  rw [mul_inv] at δ₁ ζ₂
  obtain ⟨y, r, l⟩ := x.positive h (by simp [leaves]) dom good (a := (F.tip <| a ·)) (by simp [all]) (fun i _ => free_single (e := F.tips i) ⟨a i, by simp [e]⟩)
    (fun i => (pos i).smul (sub_pos.2 κ₁)) t₀ b₁ ν₀ (δ := δ + ζ) (by positivity) (by linarith) le_rfl
    (fun i m => by grw [less, narrow i m]; exact smul_le_smul_of_nonneg_right (by linarith) t₀.le)
    (fun j => by simp only [two_nsmul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [P j, mul_pos (add_pos_of_pos_of_nonneg ζ₀ δ₀) (t₀ j)])
    (total.trans_le hi) (fun j => by
      have a := lo j; have s (s) := sum_le_sum (s := s) (fun i _ => less i) j
      simp only [← total, two_nsmul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_inv] at a ⊢
      linarith [P j, s univ, s bᶜ, mul_pos ζ₀ (t₀ j), mul_lt_mul_of_pos_right ζ₂ (t₀ j), mul_le_mul_of_nonneg_right δ₁ (t₀ j).le])
    (p := (Icc 1 (Fintype.card I)).map Nat.castEmbedding) (by simp)
  rw [sum_map] at l; rw [step]
  refine ⟨y, r, l.trans_eq (congrArg _ (congrArg _ ?_))⟩
  have card : Fintype.card V = Fintype.card E + 1 := by
    rw [← card_univ, ← all, Star.all, card_insert_of_notMem x.root_notMem, leaves, card_image_of_injective _ F.injective, card_univ]
  rw [Star.mass, area, Twigs.unit, mul_left_comm, prod_compl_mul_prod]
  simp only [all, unit, compl_univ, prod_empty, prod_mul_distrib, prod_div_distrib, prod_const, card_univ, card]; field_simp; ring

theorem IsLam.negative : S.Negative := fun n c far => by
  let D := 2 * 𝔾.m
  let L := ((2 * 𝔾.m + 1) * S.bound) ^ (D + n)
  have b₁ := S.one_le_bound
  have L₁ : 1 ≤ L := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by simp) b₁)
  replace far : 2 * (n * L + 2) ≤ c := by
    have : (n : ℝ) ≤ 2 ^ (D + n) := by exact_mod_cast (Nat.le_add_left ..).trans Nat.lt_two_pow_self.le
    have m : (0 : ℝ) ≤ 𝔾.m := by simp
    grw [← ge_iff_le.1 far, DimGroup.far, pow_add _ _ 2]
    refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (a := 2 * ((2 * 𝔾.m + 1) * S.bound)) (by positivity) (by nlinarith) _)
      (pow_le_pow_left₀ (a := 10) (by simp) (by nlinarith) 2) (by simp) (by positivity))
    rw [mul_pow 2]; change _ ≤ 2 ^ (D + n) * L * _; nlinarith [one_le_pow₀ (a := (2 : ℝ)) (n := D + n) one_le_two]
  have c₀ : 0 < c := lt_of_lt_of_le (by positivity) far
  refine ⟨(D + 1) * ((D + 3) * c) ^ D * (L ^ D) ^ n + 1, fun ε ε₀ => ?_⟩
  obtain ⟨e, e₀, small⟩ := exists_pos_mul_lt (half_pos ε₀) ((((2 * 𝔾.m + 3) * 2 ^ (2 * 𝔾.m + 1) + 3) ^ (D + n) : ℕ) * (L ^ D) ^ n)
  obtain ⟨θ, θ₀, base⟩ := h.negative_star c₀ e₀
  filter_upwards [base, eventually_gt_atTop 0] with m base m₀
  obtain ⟨κ, k, ⟨κ₀, κ₁⟩, -, κ₂⟩ := ((h.eventually_cohLe (n + m + 2) (lt_min (half_pos ε₀) one_pos)).and
    ((eventually_mul_lt 2 one_pos).and (eventually_mul_lt c one_pos))).exists
  filter_upwards [k, eventually_mul_lt (S.bound * (n + m : ℕ)) (lt_min (half_pos θ₀) one_pos)] with η k ⟨η₀, thin⟩ V E _ _ F T t o cV f top star fan j
  classical
  have t₀ : t.Pos := fun j => ((T o).width_pos j).trans_le (f.width_le o j)
  have t₁ := t₀.le; have U := F.unit_nonneg (T := T) t₁; have v₀ := 𝔾.vol_pos t₀
  choose a one _ width using fan
  refine Twigs.CohLe.of_forall fun ζ ζ₀ => (k (c := (if j < D then ε / 2 else (D + 1) * ((D + 3) * c) ^ D * (L ^ D) ^ n) * F.unit T t + ζ) (by omega) (by simp; omega)
    (by simp) f t₀ (by positivity) (by simp [one]) fun R g N unit dom good => ?_).mono (by
      rw [add_right_comm, ← add_mul]; gcongr ?_ * _ + _; split_ifs <;> linarith [min_le_left (ε / 2) 1, min_le_right (ε / 2) 1])
  obtain ⟨X, x, root, leaves, slack, area⟩ := exists_star f.small (a := F.thin) fun e m => ⟨star e m, f.supp m⟩
  have inj : Injective (F.tip <| a ·) := F.injective.comp fun i j q => F.disjoint.eq (by simp [one, q])
  have mem (i) : F.tip (a i) ∈ X.leaves := leaves ▸ mem_image_of_mem _ (F.subset i (by simp [one]))
  have few {s : Finset V} (o : ∀ i, F.tip (a i) ∉ s) : #s ≤ n := by
    have := card_le_card (show s ⊆ (univ.image (F.tip <| a ·))ᶜ from subset_compl_comm.1 (image_subset_iff.2 fun i _ => mem_compl.2 (o i)))
    rw [card_compl, card_image_of_injective _ inj, card_fin] at this; omega
  have step : F.step T κ = fun i => Pi.single (F.tip (a i)) (((1 - κ) * c / m) • t) := by ext1; simp [Twigs.step, one, width, smul_smul, mul_div_assoc]
  have P : X.slack ≤ (S.bound * (n + m : ℕ) * η) • t := slack ▸ sum_peak_le f η₀ t₀ cV
  rw [lt_min_iff] at thin
  have total {w : V → Width} (l : ∀ v, w v ≤ L • t) (k : ∀ v ∈ Set.range (F.tip <| a ·), w v ≤ (m : ℝ)⁻¹ • t) : X.total w + t ≤ (c / 2) • t := by
    grw [X.total_apply, ← sum_sdiff (s₁ := univ.image (F.tip <| a ·)) (s₂ := X.all) (image_subset_iff.2 fun i _ => mem_insert_of_mem (mem i)), sum_image inj.injOn,
      sum_le_card_nsmul _ _ _ fun v _ => l v, sum_le_card_nsmul _ _ _ fun i _ => k _ ⟨i, rfl⟩, card_fin,
      nsmul_le_nsmul_left (smul_nonneg (by positivity) t₁) (few (by simp)), ← far]
    exact le_of_eq (by match_scalars; field_simp; ring)
  have mass {w : V → Width} (p : 0 ≤ w) (l : ∀ v, w v ≤ L • t) : X.mass R w * 𝔾.vol t ≤ (L ^ D) ^ n * F.unit T t := by
    have : 0 ≤ (∏ v, (T v).unit) * ∏ e ∈ F.thin, (F.cell e).area := mul_nonneg (prod_nonneg fun _ _ => (unit_pos _).le) (prod_nonneg fun _ _ => Cell.area_nonneg _)
    rw [F.unit_eq t₀, ← leaves, ← card_erase_add_one (mem_compl.2 x.root_notMem), ← compl_insert]
    simp only [Star.mass, unit, area]
    grw [prod_le_prod₀ (s := X.allᶜ) (fun v _ => 𝔾.vol_nonneg (p v)) fun v _ => (𝔾.vol_mono (p v) (l v)).trans_eq (𝔾.vol_smul ..), prod_const, mul_pow (L ^ _),
      pow_le_pow_right₀ (one_le_pow₀ L₁) (few (s := X.allᶜ) (by simp [Star.all, mem]))]
    exact le_of_eq (by simp only [Star.all, D]; ring)
  have w₁ (v) : F.base T κ v ≤ (1 : ℝ) • t := by
    grw [one_smul, ← f.width_le v, Twigs.base]; split; exacts [le_rfl, smul_le_of_le_one_left (width_pos _).le (by linarith)]
  have w₂ (v) : F.base T κ v ≤ L • t := by grw [w₁, L₁]
  have w₃ : ∀ v ∈ Set.range (F.tip <| a ·), ∀ j, F.base T κ v j < ((m : ℝ)⁻¹ • t) j := Set.forall_mem_range.2 fun i j => by
    simpa [Twigs.base, F.colour_target_eq_some_iff.2 (one i ▸ mem_singleton_self _), width, div_eq_mul_inv, mul_assoc, mul_left_comm κ] using
      mul_lt_mul_of_pos_right κ₂ (t₀.smul (by positivity : (0 : ℝ) < (m : ℝ)⁻¹) j)
  have free := free_step (F := F) (T := T) (κ := κ) R (by linarith)
  suffices ∀ᶠ y in (cox R).regulars (F.step T κ) ∅, (∀ i c, IsScalar (Lam.rate⁻¹ • F.step T κ i) (y i c).1) →
      (cox R).coh (mod S R g F.toForest) 2 (F.step T κ) y (F.base T κ) j ≤
        .ofReal ((if j < D then ε / 2 else (D + 1) * ((D + 3) * c) ^ D * (L ^ D) ^ n) * F.unit T t + ζ) by
    obtain ⟨y, l, -, r⟩ := Cox.exists_of_eventually this free good (x := 0) nofun
    refine ⟨y, r, (sum_singleton ..).trans_le (l fun i c => ?_)⟩
    obtain ⟨⟨z, e⟩, d, -⟩ := r i c
    refine ⟨(y i c).2, smul_nonneg (inv_pos.2 Lam.rate_pos).le d.1, d.2, fun _ g g' u u' k => ?_⟩
    replace k (b : F.edges i) := k (F.tip b) (by
      simp [F.step_apply, F.colour_target_eq_some_iff.2 b.2, Lam.rate_pos.ne', show 1 - κ ≠ 0 by linarith, funext_iff, (width_pos _ _).ne'])
    simp only [e, comp_def, Embedding.coeFn_mk, k]
  split_ifs with lt
  · obtain ⟨ξ, ξ₀, tiny⟩ := exists_pos_mul_lt ζ₀ (((2 * 𝔾.m + 3) * 2 ^ (2 * 𝔾.m + 1) + 3) ^ (D + n) : ℕ)
    refine (h.negative_forest (v := F.step T κ) t₀ (ENNReal.ofReal_pos.2 (by positivity : 0 < e * ((L ^ D) ^ n * F.unit T t) + ξ)) (Set.range_subset_iff.2 mem)
      (fun i v o => step ▸ Pi.single_eq_of_ne (ne_of_mem_of_not_mem (mem i) o).symm _) (fun x all dom l narrow j lt => ?_) (D + n) x
      (fun e => ⟨by simpa [leaves] using fun _ m => (F.leaf m e).symm, root ▸ top e⟩) dom le_rfl (one_mul L).le w₁ w₃ (j := j) (by omega) ?_).mono
        fun y l o => (l o).trans ?_
    · rw [step]
      refine (base (c := (1 - κ) * c) x all dom (fun i => mem_insert_of_mem (mem i)) t₀ ⟨by nlinarith only [κ₁, c₀], by nlinarith only [κ₀, c₀]⟩
        ((total l narrow).trans (by gcongr; nlinarith only [κ₁, c₀])) (fun j => ?_) j lt).mono fun y b => by grw [b, mass (nonneg_of_dom dom) l, ← ξ₀, add_zero]
      have := P j
      simp only [two_nsmul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith only [this, mul_lt_mul_of_pos_right thin.1 (t₀ j)]
    · have := few (s := ({e | F.tip e ∉ X.leaves} : Finset E).image F.tip) (by simp [F.injective.eq_iff, mem])
      rw [card_image_of_injective _ F.injective] at this; omega
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [tiny, mul_le_mul_of_nonneg_right small.le U])
  have G := h.good (R := R) (g := g) f.small
  replace free (i) := (free i).mono (Q := (⊤ : Submonoid (cox R).R)) (by simp)
  have z := (Cox.free_sum free ∅ᶜ).nonneg
  have off (v) (o : v ∉ X.all) (i) : F.step T κ i v = 0 := step ▸ Pi.single_eq_of_ne (ne_of_mem_of_not_mem (mem_insert_of_mem (mem i)) o).symm _
  filter_upwards [G.total_le_of_grows (ρ := 2) (b := ∅) free (by simp) (by simp) one_le_two (x.grows h z (by simp +contextual [off])) dom] with y l _
  grw [(sum_singleton ..).ge.trans (l nofun {(j : ℤ)}), x.size_le h (G.add_mem dom (nsmul_nonneg z _)) (w := F.base T κ) (c := (D + 3) * c) (t := t)
    (by simp +contextual [off]), mass (nonneg_of_dom dom) w₂, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  · exact ENNReal.ofReal_le_ofReal (by simp only [D, prod_empty]; push_cast; linarith only [ζ₀])
  simp only [map_add, map_nsmul, map_sum, step, X.total_single (mem_insert_of_mem (mem _)), sum_const, compl_empty, card_fin]
  grw [add_right_comm, P, thin.2, one_smul, total w₂ fun v m j => (w₃ v m j).le, half_le_self c₀.le, sub_le_self 1 κ₀.le]
  exact le_of_eq (by simp only [D]; match_scalars; field_simp; ring)

end SteinbergForms.Scalar
