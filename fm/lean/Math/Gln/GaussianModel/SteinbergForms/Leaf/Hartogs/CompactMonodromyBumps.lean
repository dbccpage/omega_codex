import Gln.GaussianModel.SteinbergForms.Leaf.Weight.Approximation

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Finset Matrix
open scoped NNReal MatrixGroups Topology Pointwise
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {Y U : Set (Pt n)} {u w : Pt n → ℝ≥0} {q : ℚ}

theorem Vertical.of_local (h : ∀ Y, Affinoid Y → ∃ v, Vertical v ∧ Y.EqOn v w) : Vertical w := fun Y y =>
  let ⟨_, v, e⟩ := h Y y; let ⟨s, a, b, A, B, c, p, h⟩ := v Y y; ⟨s, a, b, A, B, c, p, fun z m => e m ▸ h z m⟩

theorem vertical_site (s) (q : ℚ) : Vertical fun z : Pt n => max (pw q) ‖z.site s‖₊ := by
  obtain ⟨k, l⟩ := exists_level (negPower_pos q)
  refine (Vertical.sup' univ_nonempty fun j _ => .of_leading (fun Y _ => .of_analytic (pow_mem (sub_mem
    ((analytic Y).prod_mem (t := univ) fun i _ => analytic_entry i j (s i * (ℓ : ℚ_[ℓ])⁻¹ ^ k)) (one_mem _)) (ℓ ^ k))) q).congr fun z _ => ?_
  rw [Finset.sup'_apply, sup'_eq_sup, Pi.nnnorm_def]; conv_rhs => rw [← sup_const (univ_nonempty (α := Fin n)) (pw q), ← sup_sup]
  exact sup_congr rfl fun j _ => by rw [Pi.sup_apply, ← Roots.nnnorm_up, ← Roots.max_level _ k l]; simp [Shtuka.site_apply]

theorem Bounded.site_small (h : Bounded Y) {r : ℝ≥0} (p : 0 < r) : ∀ᶠ s in 𝓝 0, ∀ z ∈ Y, ‖z.site s‖₊ < r := by
  obtain ⟨_, l, _, -, B⟩ := h
  obtain ⟨⟨C, q, l⟩, c, o, k⟩ := And.intro (Roots.exists_height_le Cl l) (Roots.exists_le_height Cl (r := r) p)
  filter_upwards [((continuous_nnnorm.tendsto 0).mul_const C).eventually_lt_const (u := c) (by simpa)] with s e z m
  exact (pi_nnnorm_lt_iff p).2 fun j => lt_of_not_ge fun a => e.not_ge ((k _ a).trans (Shtuka.height_site_le (fun i j => l _ ((z.norm_entry_le i j).trans (B z m).1)) ..))

theorem Bounded.site_large (h : Bounded Y) {r : ℝ≥0} (p : r < 1) : ∃ R, ∀ s, R < ‖s‖ → ∀ z ∈ Y, r < ‖z.site s‖₊ := by
  obtain ⟨_, l, c, o, B⟩ := h
  lift c to ℝ≥0 using o.le
  obtain ⟨⟨C, q, l⟩, d, -, k⟩ := And.intro (Roots.exists_height_le Cl l) (Roots.exists_height_le Cl (r := r) p)
  obtain ⟨D, -, H⟩ := Shtuka.exists_le_height_site Cl n q
  refine ⟨(D * d / c : ℝ≥0), fun s (e : _ < ‖s‖₊) z m => lt_of_not_ge fun a => e.not_ge ((le_div_iff₀ o).2 ?_)⟩
  exact (mul_le_mul_right (le_trans (a := c) (B z m).2 z.base.nnnorm_log_le) _).trans <|
    H z (fun i j => l _ ((z.norm_entry_le i j).trans (B z m).1)) s d fun j => k _ ((norm_le_pi_norm _ j).trans a)

theorem Bounded.compact_smul (h : Bounded Y) {C : Set SL(n, ℚ_[ℓ])} (k : IsCompact C) : Bounded (C • Y) := by
  obtain ⟨_, l, c, o, B⟩ := h
  obtain ⟨⟨D, -, l⟩, R, b⟩ := And.intro (Roots.exists_height_le Cl l) (k.bddAbove_image (f := fun γ => ‖fun i j => γ.1 i j‖₊) (by fun_prop))
  obtain ⟨r, p, H⟩ := Roots.exists_norm_le Cl (R * D)
  refine ⟨r, p, c, o, ?_⟩; rintro _ ⟨γ, x, z, m, rfl⟩
  simp only [pi_norm_le_iff_of_nonempty, Shtuka.base_sl_smul]
  exact ⟨fun i j => H _ ((Shtuka.height_site_le (fun i j => l _ ((z.norm_entry_le i j).trans (B z m).1)) ..).trans
    (mul_le_mul_left (pi_nnnorm_le_iff.1 (b ⟨γ, x, rfl⟩) i) _)), (B z m).2⟩

namespace Gap
def clamp (q : ℚ) (s : Fin n → ℚ_[ℓ]) (z : Pt n) : ℝ≥0 := min (pw (q / 2 : ℚ)) (max (pw (q + 1 : ℚ)) ‖z.site s‖₊)
theorem vertical_clamp (q) (s : Fin n → ℚ_[ℓ]) : Vertical (clamp q s) := (Vertical.pw _).inf (vertical_site s _)

def gap (q : ℚ) (z : Pt n) : ℝ≥0 := ⨅ s, max (clamp q s z / pw q) (pw q / clamp q s z)

omit [NeZero n] in
theorem clamp_pos (q s) (z : Pt n) : 0 < clamp q s z := by simp [clamp]
omit [NeZero n] in
theorem one_le_gap (q) (z : Pt n) : 1 ≤ gap q z := le_ciInf fun s => by simpa [one_le_div₀, clamp_pos] using le_total ..
omit [NeZero n] in
theorem gap_le (q s) (z : Pt n) : gap q z ≤ max (clamp q s z / pw q) (pw q / clamp q s z) := ciInf_le (OrderBot.bddBelow _) s
omit [NeZero n] in
theorem gap_smul (q) (γ : SL(n, ℚ_[ℓ])) (z : Pt n) : gap q (γ • z) = gap q z := by
  have (γ : SL(n, ℚ_[ℓ])) (z : Pt n) : gap q z ≤ gap q (γ • z) := le_ciInf fun s => by simpa only [clamp, Shtuka.sl_smul, Shtuka.site_smul] using gap_le q (s ᵥ* γ.1) z
  exact (this γ z).antisymm' (by simpa using this γ⁻¹ (γ • z))

theorem vertical_gap (p : 0 < q) : Vertical (gap (n := n) q) := .of_local fun Y y => by
  classical
  obtain ⟨R, L⟩ := y.1.site_large (r := pw (q / 2 : ℚ)) (by simpa)
  obtain ⟨δ, e, S⟩ := Metric.eventually_nhds_iff.1 (y.1.site_small (negPower_pos (q + 1 : ℚ)))
  obtain ⟨⟨t, -, f, C⟩, b, B⟩ := And.intro ((isCompact_closedBall (0 : Fin n → ℚ_[ℓ]) R).finite_cover_balls e) (NormedSpace.exists_lt_norm ℚ_[ℓ] (Fin n → ℚ_[ℓ]) R)
  obtain ⟨t, rfl⟩ := f.exists_finset_coe
  refine ⟨_, .inf' (insert_nonempty b t) fun s _ => ((vertical_clamp q s).div (.pw q)).sup ((Vertical.pw q).div (vertical_clamp q s)), fun z m => ?_⟩
  simp only [Finset.inf'_apply, Pi.sup_apply, Pi.div_apply]; refine le_antisymm (le_ciInf fun s => ?_) (le_inf' _ _ fun s _ => gap_le q s z)
  obtain ⟨a, m, e⟩ : ∃ a ∈ insert b t, clamp q a z = clamp q s z := by
    obtain l | l := lt_or_ge R ‖s‖; · exact ⟨b, by simp, by simp only [clamp, min_eq_left (le_sup_of_le_right (L _ B z m).le), min_eq_left (le_sup_of_le_right (L _ l z m).le)]⟩
    obtain ⟨a, x, d⟩ := Set.mem_iUnion₂.1 (C (mem_closedBall_zero_iff.2 l))
    use a, mem_insert_of_mem x; unfold clamp; refine congrArg (min _) (eq_of_forall_ge_iff fun c => ?_)
    have := @S (s - a) (by simpa [dist_eq_norm] using d) z m
    rw [map_sub] at this; simp only [max_le_iff]; exact and_congr_right fun l => (nn_le_iff (this.le.trans l)).symm
  exact inf'_le_of_le _ m (by rw [e])

omit [NeZero n] in
theorem exists_gap (z : Pt n) : ∃ j < n + 1, pw (-1) ≤ gap (2 * n + 4 + 2 * j) z := by
  by_contra! h
  choose s H using fun j : Fin (n + 1) => exists_lt_of_ciInf_lt (h j j.2)
  replace H (j : Fin (n + 1)) : pw (2 * n + 5 + 2 * j) < ‖z.site (s j)‖₊ ∧ ‖z.site (s j)‖₊ < pw (2 * n + 3 + 2 * j) := by
    obtain ⟨a, b⟩ := max_lt_iff.1 (H j)
    rw [div_lt_iff₀ (negPower_pos _), ← pw_add] at a; rw [div_lt_comm₀ (clamp_pos ..) (negPower_pos _), negPower_neg, div_inv_eq_mul, ← pw_add] at b
    simp only [clamp, min_lt_iff, max_lt_iff, lt_min_iff, lt_max_iff, powNeg_lt_powNeg_iff] at a b; push_cast at a b
    exact ⟨(b.2.resolve_left (lt_irrefl _)).trans_eq' (by ring_nf),
      (a.resolve_left (by linarith [n.cast_nonneg (α := ℝ), j.1.cast_nonneg (α := ℝ)])).2.trans_eq (by ring_nf)⟩
  obtain ⟨c, e, i, o⟩ := (Fintype.not_linearIndependent_iff (R := ℚ_[ℓ]) (v := s)).1 fun h => by simpa using h.fintype_card_le_finrank
  obtain ⟨j, M⟩ := Finite.exists_max fun j => toLex (‖c j‖, OrderDual.toDual j)
  simp only [Prod.Lex.toLex_le_toLex', OrderDual.toDual_le_toDual] at M
  have p := (norm_pos_iff.2 o).trans_le (M i).1
  refine (H j).1.not_ge ?_
  rw [← add_sum_erase _ _ (mem_univ j), add_eq_zero_iff_eq_neg, ← eq_inv_smul_iff₀ (norm_pos_iff.1 p), smul_neg, smul_sum] at e
  rw [e, map_neg, nnnorm_neg, map_sum]; refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun i m => pi_nnnorm_le_iff.2 fun k => ?_
  rw [smul_smul, map_smul, Pi.smul_apply]
  by_cases o : (c j)⁻¹ * c i = 0; · simp [o]
  have := n.cast_nonneg (α := ℝ); have := i.1.cast_nonneg (α := ℝ); have : (j : ℝ) ≤ n := mod_cast j.is_le
  grw [show ‖((c j)⁻¹ * c i) • z.site (s i) k‖₊ = ‖z.site (s i) k‖₊ ^ ‖(c j)⁻¹ * c i‖⁻¹ from NNReal.eq (Roots.norm_smul o _), nnnorm_le_pi_nnnorm (z.site (s i)), (H i).2,
    negPower_rpow, negPower_le_negPower]
  obtain e | l := (M i).1.eq_or_lt
  · have : (j + 1 : ℝ) ≤ i := mod_cast Fin.lt_def.1 (((M i).2 e).lt_of_ne' (ne_of_mem_erase m))
    simp [e, p.ne']; linarith
  have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one ((c j)⁻¹ * c i) (-1)).2 (by simpa [inv_mul_lt_one₀ p])
  rw [_root_.zpow_neg_one, le_inv_comm₀ (norm_pos_iff.2 o) ell_gt_zero] at this
  grw [← this, ← ell_prime.two_le]; push_cast; linarith
end Gap

structure IsBump (u : Pt n → ℝ≥0) : Prop where
  vertical : Vertical u
  one_le : 1 ≤ u
  inv (γ : SL(n, ℚ_[ℓ])) (z : Pt n) : u (γ • z) = u z
  part {Y : Set (Pt n)} : Bounded Y → ∃ v, Vertical v ∧ (∀ z, v z = 1 ∨ v z = u z) ∧ Bounded {z | 1 < v z} ∧ Y.EqOn v u

open Gap in
theorem Vertical.exists_bumps (h : Vertical u) (one : 1 ≤ u) (le : ∀ z, u z ≤ pw (-1)) (inv : ∀ (γ : SL(n, ℚ_[ℓ])) z, u (γ • z) = u z) (s : Steady U)
    (sub : ∀ z, 1 < u z → z ∈ U) : ∃ v : ℕ → Pt n → ℝ≥0, (∀ j, IsBump (v j) ∧ v j ≤ u) ∧ ∀ z, ∏ j ∈ range (n + 1), v j z = u z := by
  obtain ⟨q, Q⟩ := exists_eq' (a' := fun j : ℕ => (2 * n + 4 + 2 * j : ℚ))
  have p (j) : 0 < q j := Q ▸ by positivity
  let G (k) := ∏ j ∈ range k, gap (n := n) (q j)
  have g (k) : 1 ≤ G k := one_le_prod fun _ _ => one_le_gap _
  have V (k) : Vertical (u ⊓ G k) := h.inf (.prod fun j _ => vertical_gap (p j))
  have o (k z) : 1 ≤ (u ⊓ G k) z := le_inf (one z) (g k z)
  have O (k z) := one_pos.trans_le (o k z)
  have S (k z) : G (k + 1) z = G k z * gap (q k) z := by simp [G, prod_range_succ]
  refine ⟨fun j => (u ⊓ G (j + 1)) / (u ⊓ G j), fun j => ?_, fun z => ?_⟩; swap
  · obtain ⟨j, l, k⟩ := exists_gap z
    refine (prod_range_induction _ (fun k => (u ⊓ G k) z) (by simpa [G] using one z) _ fun k _ => (mul_div_cancel₀ _ (O k z).ne').symm).trans (min_eq_left ?_)
    subst Q; exact ((le z).trans k).trans (single_le_prod (f := fun j : ℕ => gap (n := n) (2 * n + 4 + 2 * j)) (fun _ _ => one_le_gap _) (mem_range.2 l) z)
  have a : 1 ≤ (u ⊓ G (j + 1)) / (u ⊓ G j) := fun z => (one_le_div₀ (O j z)).2 (min_le_min_left _ (S j z ▸ le_mul_of_one_le_right' (one_le_gap ..)))
  have b : (u ⊓ G (j + 1)) / (u ⊓ G j) ≤ u := fun z => (div_le_self zero_le (o j z)).trans inf_le_left
  have c : (u ⊓ G (j + 1)) / (u ⊓ G j) ≤ gap (q j) := fun z => (div_le_iff₀' (O j z)).2 <| by
    simp only [Pi.inf_apply, S, min_mul]; exact min_le_min_right _ (le_mul_of_one_le_right' (one_le_gap ..))
  have d := (V (j + 1)).div (V j)
  refine ⟨⟨d, a, by simp [G, gap_smul, inv], fun {Y} y => ?_⟩, b⟩
  beta_reduce; generalize (u ⊓ G (j + 1)) / (u ⊓ G j) = v at a b c d
  obtain ⟨t, T, o : t ≠ 0⟩ := ((eventually_all.2 fun i : Fin n => ((continuous_id.smul continuous_const).tendsto' (0 : ℚ_[ℓ]) 0 (zero_smul _ (Pi.single i 1))).eventually
    (y.site_small (negPower_pos (q j)))).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  let w := 1 ⊔ v ⊓ univ.inf' univ_nonempty fun i => (fun _ => pw (q j)) / clamp (q j) (t • Pi.single i 1)
  have k (s) (z : Pt n) : clamp (q j) s z ≤ pw (q j) ↔ ‖z.site s‖₊ ≤ pw (q j) := by simp [clamp, (half_lt_self (a := (q j : ℝ)) (mod_cast p j)).not_ge]
  have A {z} (h : ∀ i, ‖z.site (t • Pi.single i 1)‖₊ ≤ pw (q j)) : w z = v z := by
    refine (congrArg _ (min_eq_left ?_)).trans (max_eq_right (a z))
    rw [Finset.inf'_apply]; refine le_inf' _ _ fun i _ => (c z).trans ((gap_le _ (t • Pi.single i 1) _).trans (max_le ?_ le_rfl))
    exact div_le_div₀ zero_le ((k ..).2 (h i)) (clamp_pos ..) ((k ..).2 (h i))
  have B {z} (h : w z ≠ 1) (i) : ‖z.site (t • Pi.single i 1)‖₊ ≤ pw (q j) := (k ..).1 <| le_of_not_ge fun l => h <| max_eq_left <| inf_le_of_right_le <| by
    rw [Finset.inf'_apply]; exact inf'_le_of_le _ (mem_univ i) (div_le_one_of_le₀ l zero_le)
  obtain ⟨⟨C, -, H⟩, _, -, c, p, K⟩ := And.intro (Roots.exists_height_le Cl (r := pw (q j)) (powNeg_lt_one_iff.2 (mod_cast p j))) s.1
  obtain ⟨r, l, R⟩ := Roots.exists_norm_le Cl (C / ‖t‖₊)
  refine ⟨w, Vertical.one.sup (d.inf (.inf' _ fun _ _ => (Vertical.pw _).div (vertical_clamp _ _))), fun z => or_iff_not_imp_left.2 fun h => A (B h),
    ⟨r, l, c, p, fun z (m : 1 < w z) => ⟨?_, (K z (sub z ((A (B m.ne') ▸ m).trans_le (b z)))).2⟩⟩, fun z m => A fun i => (T i z m).le⟩
  simp only [pi_norm_le_iff_of_nonempty]; refine fun i j => R _ ((le_div_iff₀' (nnnorm_pos.2 o)).2 ?_)
  simpa [Shtuka.site_apply, Pi.single_apply, Roots.height_smul] using H _ (pi_nnnorm_le_iff.1 (B m.ne' i) j)

end SteinbergForms.Leaf
