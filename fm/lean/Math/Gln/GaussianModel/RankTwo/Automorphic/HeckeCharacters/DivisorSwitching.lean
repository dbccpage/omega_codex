import Gln.GaussianModel.RankTwo.Automorphic.HeckeCharacters.CongruentPairs
import Gln.GaussianModel.RankTwo.Automorphic.Twists.RieszMeans

noncomputable section
namespace Automorphic.Abelian
open NumberField Finset Filter Topology ComplexConjugate Classical
open FractionalIdeal (spanSingleton)
open Real (log exp)
open scoped nonZeroDivisors ContDiff
variable {F : Type} [Field F] [NumberField F] {𝔮 𝔞 𝔟 𝔨 : Ideal (𝓞 F)} {c : Place F → Circle} {z : Logs F} {x t Q L : ℝ}

variable (F) in
def cutoff : ContDiffBump (0 : Logs F) := ⟨1, 2, one_pos, one_lt_two⟩

def plateau (t : ℝ) : ℝ := bump ((t - 5 / 2) / 2)

def gap (z : Logs F) : ℝ := exp z.2 ^ 2 * ∏ v, (‖(z.1 v).exp - 1‖ ^ 2) ^ v.mult

def switched (r : ℝ) (z : Logs F) : ℂ := cutoff F z * plateau (r * gap z)

theorem plateau_support (h : plateau t ≠ 0) : t ∈ Set.Icc (1 / 2) 5 := by
  have := abs_lt.1 (not_le.1 (mt Twists.bump_eq_zero h)); constructor <;> linarith

theorem gap_eq {γ : F} (l : IsLog γ z) (a : 𝔞 ≠ ⊥) (e : spanSingleton (𝓞 F)⁰ (γ - 1) * 𝔞 = 𝔨) :
    gap ((0, log 𝔞.absNorm - x) + z) = (𝔨.absNorm / exp x) ^ 2 := by
  have := congr((FractionalIdeal.absNorm $e : ℝ))
  rw [map_mul, FractionalIdeal.absNorm_span_singleton, Rat.cast_mul, ← InfinitePlace.prod_eq_abs_norm] at this
  simp [FractionalIdeal.coeIdeal_absNorm, ← InfinitePlace.norm_embedding_eq] at this
  simp [gap, l.1, ← l.2, Real.exp_sub, Real.exp_log (norm_pos a), ← this, pow_right_comm _ 2, prod_pow]; ring

theorem sum_switch (k : 𝔨 ≠ ⊥) {Y Z : ℝ} (f : ℝ → ℂ) (h : ∀ n > 0, f n ≠ 0 → n ≤ Y ∧ 𝔨.absNorm / n ≤ Z) :
    ∑ 𝔮 ∈ ideals F Y with 𝔮 ∣ 𝔨, f 𝔮.absNorm = ∑ 𝔥 ∈ ideals F Z with 𝔥 ∣ 𝔨, f (𝔨.absNorm / 𝔥.absNorm) := by
  choose! d e using fun 𝔮 (h : 𝔮 ∣ 𝔨) => h
  have n {𝔮} (h : 𝔮 ∣ 𝔨) := mul_ne_zero_iff.1 ((e _ h).symm.trans_ne k)
  have div {𝔮} (h : 𝔮 ∣ 𝔨) : d 𝔮 ∣ 𝔨 := Dvd.intro_left _ (e _ h).symm
  have inv {𝔮} (h : 𝔮 ∣ 𝔨) : d (d 𝔮) = 𝔮 := mul_left_cancel₀ (n h).2 (by rw [← e _ (div h), mul_comm, ← e _ h])
  have norm {𝔮} (h : 𝔮 ∣ 𝔨) : (𝔨.absNorm / 𝔮.absNorm : ℝ) = (d 𝔮).absNorm := div_eq_of_eq_mul (norm_pos (n h).1).ne' (by
    rw [← Nat.cast_mul, ← map_mul, mul_comm, ← e _ h])
  refine sum_bij_ne_zero (fun 𝔮 _ _ => d 𝔮) ?_ ?_ ?_ ?_ <;> simp only [mem_filter, mem_ideals]
  · exact fun 𝔮 m z => ⟨⟨(n m.2).2, norm m.2 ▸ (h _ (norm_pos m.1.1) z).2⟩, div m.2⟩
  · exact fun _ a _ _ b _ e => by rw [← inv a.2, e, inv b.2]
  · intro 𝔥 m z; rw [norm m.2] at z
    exact ⟨d 𝔥, ⟨⟨(n m.2).2, (h _ (norm_pos (n m.2).2) z).1⟩, div m.2⟩, z, inv m.2⟩
  · exact fun _ m _ => by rw [norm (div m.2), inv m.2]

theorem Ratio.top (h : Ratio 𝔮 𝔞 𝔟 z) : Ratio ⊤ 𝔞 𝔟 z := h.imp fun _ => .imp_right (.imp_right (·.trans ((FractionalIdeal.coeIdeal_le_coeIdeal F).2 le_top)))

section
variable (q : 0 < Q) (p : 0 ≤ L) (le : ∀ z : Logs F, cutoff F z ≠ 0 → gap z ≤ L ^ 2)
include q p le

theorem switch_ratio (a : 𝔞 ≠ ⊥) (z : Logs F) :
    ∑ 𝔮 ∈ ideals F (3 * Q), plateau ((𝔮.absNorm / Q) ^ 2) * (if Ratio 𝔮 𝔞 𝔟 z then (cutoff F ((0, log 𝔞.absNorm - x) + z) : ℂ) else 0) =
      (if z = 0 then if 𝔞 = 𝔟 then ∑ 𝔮 ∈ ideals F (3 * Q), plateau ((𝔮.absNorm / Q) ^ 2) * (cutoff F (0, log 𝔞.absNorm - x) : ℂ) else 0 else 0) +
        ∑ 𝔥 ∈ ideals F (2 * L * (exp x / Q)), if Ratio 𝔥 𝔞 𝔟 z then switched ((exp x / Q / 𝔥.absNorm) ^ 2) ((0, log 𝔞.absNorm - x) + z) else 0 := by
  rw [← ite_and]; split_ifs with diag
  · obtain ⟨rfl, rfl⟩ := diag
    have r (𝔮) : Ratio 𝔮 𝔞 𝔞 0 := ⟨1, by simp [IsLog]⟩
    simp [r, switched, gap, InfinitePlace.mult_ne_zero, not_not.1 (mt (plateau_support (t := 0)) (by simp))]
  by_cases small : cutoff F ((0, log 𝔞.absNorm - x) + z) = 0; simp [switched, small]
  by_cases! r : ∀ 𝔮, ¬Ratio 𝔮 𝔞 𝔟 z; simp [r]
  obtain ⟨_, γ, l, e, sub⟩ := r
  obtain ⟨𝔨, k⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 (sub.trans FractionalIdeal.coeIdeal_le_one)
  have r (𝔮) : Ratio 𝔮 𝔞 𝔟 z ↔ 𝔮 ∣ 𝔨 := by
    rw [Ideal.dvd_iff_le, ← FractionalIdeal.coeIdeal_le_coeIdeal F, k]
    exact ⟨fun ⟨δ, m, _, h⟩ => RingHom.injective _ ((m.2 (Classical.arbitrary _)).trans (l.2 _).symm) ▸ h, fun h => ⟨γ, l, e, h⟩⟩
  have n : 𝔨 ≠ ⊥ := by
    rintro rfl
    obtain rfl : γ = 1 := by simpa [a, FractionalIdeal.spanSingleton_eq_zero_iff, sub_eq_zero] using k
    have := mem_ball_zero_iff.1 ((cutoff F).support_eq.le small)
    exact diag ⟨l.eq_zero (this.trans_le' (by simp [Prod.norm_def, l.1])), by simpa [FractionalIdeal.coeIdeal_inj] using e⟩
  replace le := le_of_sq_le_sq (gap_eq l a k.symm ▸ le _ small) p
  simp only [r, mul_ite, mul_zero, ← sum_filter, zero_add, switched, gap_eq l a k.symm]
  refine (sum_switch n (fun n => plateau ((n / Q) ^ 2) * _) fun n o h => ?_).trans (sum_congr rfl fun _ _ => by rw [mul_comm]; congr 3; field_simp)
  obtain ⟨u, v⟩ := plateau_support (Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul h))
  have := div_pos o q
  refine ⟨(div_le_iff₀ q).1 (by nlinarith), ?_⟩
  have : 1 / 2 ≤ n / Q := by nlinarith
  grw [← le]; field_simp at this ⊢; nlinarith [norm_pos ‹𝔨 ≠ ⊥›]

theorem switch (c : Place F → Circle) (x) : ∑ 𝔮 ∈ ideals F (3 * Q), plateau ((𝔮.absNorm / Q) ^ 2) * pairs c (cutoff F ·) x 𝔮 =
    ((∑ 𝔮 ∈ ideals F (3 * Q), plateau ((𝔮.absNorm / Q) ^ 2)) * ∑ 𝔞 ∈ ideals F (exp (x + 1)), bump (2 * (x - log 𝔞.absNorm)) ^ 2 : ℝ) +
      ∑ 𝔥 ∈ ideals F (2 * L * (exp x / Q)), pairs c (switched ((exp x / Q / 𝔥.absNorm) ^ 2)) x 𝔥 := by
  rw [mul_sum, Complex.ofReal_sum, sum_congr (s₁ := ideals F (exp (x + 1))) rfl fun 𝔞 m => (sum_ite_eq_of_mem _ 𝔞 (fun _ => _) m).symm, ← sum_product']
  simp only [pairs, mul_sum, sum_comm (t := _ ×ˢ _), ← sum_add_distrib]
  refine sum_congr rfl fun ⟨𝔞, 𝔟⟩ m => ?_
  obtain ⟨⟨a, -⟩, b, -⟩ := (mem_product.1 m).imp mem_ideals.1 mem_ideals.1
  have s (𝔮) (Φ : Logs F → ℂ) (h : ∀ z, cutoff F z = 0 → Φ z = 0) : Summable fun z => if Ratio 𝔮 𝔞 𝔟 z then Φ ((0, log 𝔞.absNorm - x) + z) else 0 :=
    summable_of_hasFiniteSupport (((related ⊤).finite (cutoff F).hasCompactSupport _ _).subset fun z n =>
      (ite_ne_right_iff.1 n).imp (fun r => (ratio_iff a b (GaussianFoundations.Statement.Hecke.coprime_top _)).1 r.top) fun n => subset_tsupport _ (mt (h _) n))
  have := (hasSum_sum fun 𝔮 _ => (s 𝔮 (cutoff F ·) (by simp)).hasSum.mul_left _).unique (((hasSum_ite_eq _ _).add
    (hasSum_sum fun 𝔥 _ => (s 𝔥 (switched _) (by simp +contextual [switched])).hasSum)).congr_fun (switch_ratio q p le a))
  simp only [entry, mul_left_comm (plateau _ : ℂ), ← mul_sum]
  rw [this, mul_add]; congr 1
  split_ifs with e; swap; simp
  subst e
  obtain l | l := le_total 1 |2 * (x - log 𝔞.absNorm)|
  · simp [weight, Twists.bump_eq_zero l, -Complex.natCast_log]
  rw [(cutoff F).one_of_mem_closedBall (by simp [cutoff, abs_sub_comm] at l ⊢; linarith), Complex.conj_mul', ← Complex.ofReal_pow, weight, norm_mul, Circle.norm_coe, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp [mul_comm]

end

variable (F) in
theorem exists_count {δ : ℝ} (p : 0 < δ) : ∃ c > 0, ∀ᶠ X : ℝ in atTop, ∀ Z ≥ 2 * X, ∀ g : ℝ → ℝ, (∀ n, 0 ≤ g n) → (∀ n, n / X ∈ Set.Icc 1 2 → δ ≤ g n) →
    c * X ≤ ∑ 𝔫 ∈ ideals F Z, g 𝔫.absNorm := by
  obtain ⟨c, pos, h⟩ : ∃ c > 0, Tendsto (fun X : ℝ => #(ideals F X) / X) atTop (𝓝 c) := ⟨_, dedekindZeta_residue_pos F,
    (Ideal.tendsto_norm_le_div_atTop₀ F).congr fun X => by
      rw [← Nat.card_eq_finsetCard]; congr 2
      exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ fun 𝔫 : Ideal (𝓞 F) => 𝔫.absNorm ≤ X).trans (.subtypeEquivRight (by simp [mem_ideals])))⟩
  refine ⟨c / 2 * δ, by positivity, ?_⟩
  filter_upwards [(((h.comp (tendsto_id.const_mul_atTop two_pos)).const_mul 2).sub h).eventually_const_le (u := c / 2) (by linarith), eventually_gt_atTop 0]
    with X k o Z l g n le
  grw [← sum_le_sum_of_subset_of_nonneg ((sdiff_subset (t := ideals F X)).trans (ideals_mono l)) fun _ _ _ => n _, ← card_nsmul_le_sum (ideals F (2 * X) \ ideals F X) (g ·.absNorm) δ fun 𝔫 m => le _ (by
    simp only [Finset.mem_sdiff, mem_ideals] at m; exact ⟨(one_le_div o).2 (by grind), (div_le_iff₀ o).2 m.1.2⟩), nsmul_eq_mul, cast_card_sdiff (ideals_mono (by linarith)), k]
  dsimp; field_simp; rfl

theorem bump_ge (h : |t| ≤ 3 / 4) : bump (3 / 4) ≤ bump t := expNegInvGlue.monotone (by nlinarith [abs_le.1 h])

theorem Cancels.switched_le (h : Cancels c) (p : 0 ≤ L) : ∃ (N : ℕ) (C : ℝ), ∀ H ≥ 1, ∀ x,
    ‖∑ 𝔥 ∈ ideals F (L * H), pairs c (switched ((H / 𝔥.absNorm) ^ 2)) x 𝔥‖ ≤ C * (H ^ N * exp (x / 2)) := by
  obtain ⟨A, C, h⟩ := h.pairs_le one_half_lt_one
  have k := (cutoff F).hasCompactSupport.comp_left Complex.ofReal_zero
  obtain ⟨N, D, e⟩ := exists_expansion (unitLogs F) k A
  obtain ⟨B, t⟩ := exists_test_mul (Φ := Complex.ofReal ∘ cutoff F) (w := (plateau ·)) (f := gap) (Complex.ofRealCLM.contDiff.comp (cutoff F).contDiff) k
    (Twists.bump_smooth.comp (f := fun t => (t - 5 / 2) / 2) (by fun_prop))
    (.intro isCompact_Icc fun _ => not_imp_comm.1 fun h => plateau_support (Complex.ofReal_ne_zero.1 h))
    (.mul (by fun_prop) (contDiff_prod fun v _ => (ContDiff.norm_sq ℝ (by fun_prop)).pow _)) N
  obtain ⟨E, _, few⟩ := card_ideals_le F
  refine ⟨2 * N + 2, E * L ^ 2 * |C * D * B|, fun H o x => (norm_sum_le_of_le (n := fun _ => |C * D * B| * (H ^ 2) ^ N * (exp (x / 2) * (L * H))) _ fun 𝔥 m => ?_).trans ?_⟩
  · obtain ⟨n, l⟩ := mem_ideals.1 m
    refine (h (e (Φ := switched _) (t (H ^ 2) (one_le_pow₀ o) ((H / 𝔥.absNorm) ^ 2) ?_)) x 𝔥 n).trans ?_
    · rw [abs_sq]; gcongr; exact div_le_self (by linarith) (Nat.one_le_cast.2 (Nat.cast_pos.1 (norm_pos n)))
    rw [Real.exp_add, one_mul, Real.exp_log (norm_pos n), ← mul_assoc C, ← mul_assoc _ B]; gcongr; exact le_abs_self _
  grw [sum_const, nsmul_eq_mul, few _ (by positivity)]; exact le_of_eq (by ring)

theorem absorb {S D A E b u v w y : ℝ} (o : 1 ≤ S) (l : b * exp (x - u) ≤ D) (h : S * D ≤ S * (A * exp (v + x - w)) + E * exp (x - y)) :
    b / exp u ≤ A * exp v / exp w + |E| / exp y := by
  grw [← l, (le_abs_self E).trans (le_mul_of_one_le_left (abs_nonneg E) o)] at h
  simp only [Real.exp_add, Real.exp_sub] at h
  exact le_of_mul_le_mul_right (a := S * exp x) (by linear_combination h) (by positivity)

theorem bump_pos : 0 < bump (3 / 4) := expNegInvGlue.pos_of_pos (by norm_num)

variable (F) in
theorem eventually_moduli : ∀ᶠ Q in atTop, 1 ≤ ∑ 𝔮 ∈ ideals F (3 * Q), plateau ((𝔮.absNorm / Q) ^ 2) := by
  obtain ⟨a, p, h⟩ := exists_count F bump_pos
  filter_upwards [h, (tendsto_id.const_mul_atTop p).eventually_ge_atTop 1, eventually_ge_atTop 0] with Q h l q
  exact l.trans (h (3 * Q) (by linarith) (fun n => plateau ((n / Q) ^ 2)) (fun _ => expNegInvGlue.nonneg _)
    fun n m => bump_ge (abs_le.2 (by constructor <;> nlinarith only [m.1, m.2])))

variable (F) in
theorem exists_diagonal : ∃ b > 0, ∀ᶠ x in atTop, b * exp (x - 3 / 8) ≤ ∑ 𝔞 ∈ ideals F (exp (x + 1)), bump (2 * (x - log 𝔞.absNorm)) ^ 2 := by
  obtain ⟨b, p, h⟩ := exists_count F (pow_pos bump_pos 2)
  refine ⟨b, p, ((tendsto_atTop_add_const_right _ (-(3 / 8)) tendsto_id).eventually (Real.tendsto_exp_atTop.eventually h)).mono fun x h => ?_⟩
  rw [id, ← sub_eq_add_neg] at h
  refine h _ (by rw [Real.exp_add, mul_comm]; gcongr; exacts [Real.exp_one_gt_two.le, by linarith]) (fun n => bump (2 * (x - log n)) ^ 2)
    (fun _ => sq_nonneg _) fun n m => pow_le_pow_left₀ bump_pos.le (bump_ge ?_) 2
  have := And.intro (Real.log_nonneg m.1) (Real.log_le_log (one_pos.trans_le m.1) m.2)
  rw [Real.log_div (by rintro rfl; norm_num at m) (Real.exp_ne_zero _), Real.log_exp] at this
  rw [abs_le]; constructor <;> linarith [Real.log_two_lt_d9]

theorem Cancels.moduli_le (h : Cancels c) (n : ℕ) : ∃ C v : ℝ, ∀ y, ∀ 𝔮 ∈ ideals F (3 * exp ((2 * n + 1) * y)),
    ‖pairs c (cutoff F ·) ((2 * n + 2) * y) 𝔮‖ ≤ C * exp (v + (2 * n + 2) * y - 1 / 4 * y) := by
  obtain ⟨σ, l, eq⟩ : ∃ σ > (1 / 2 : ℝ), σ * (2 * n + 1) = n + 3 / 4 := ⟨(n + 3 / 4) / (2 * n + 1), by field_simp; linarith, by field_simp⟩
  obtain ⟨A, C, near⟩ := h.pairs_le l
  have k : HasCompactSupport fun z => (cutoff F z : ℂ) := (cutoff F).hasCompactSupport.comp_left Complex.ofReal_zero
  obtain ⟨N, D, e⟩ := exists_expansion (unitLogs F) k A
  obtain ⟨B, t⟩ := exists_test (Φ := (cutoff F ·)) (Complex.ofRealCLM.contDiff.comp (cutoff F).contDiff) k N
  refine ⟨|C * (D * B)|, σ * log 3, fun y 𝔮 m => ?_⟩
  refine (near (Φ := fun z => (cutoff F z : ℂ)) (D := D * B) (e t) ((2 * n + 2) * y) 𝔮 (mem_ideals.1 m).1).trans ?_
  gcongr ?_ * exp ?_; exact le_abs_self _
  grw [Real.log_le_log (norm_pos (mem_ideals.1 m).1) (mem_ideals.1 m).2, Real.log_mul (by simp) (by positivity), Real.log_exp]; linear_combination y * eq

theorem not_cancels (c : Place F → Circle) : ¬Cancels c := fun h => by
  obtain ⟨L, p, le⟩ : ∃ L ≥ 0, ∀ z, cutoff F z ≠ 0 → gap z ≤ L ^ 2 := ((cutoff F).hasCompactSupport.isCompact.bddAbove_image (f := gap)
    (by unfold gap; fun_prop)).elim fun L h => ⟨√|L|, by positivity, fun z n => by simpa using (h ⟨z, subset_tsupport _ n, rfl⟩).trans (le_abs_self L)⟩
  obtain ⟨n, E, far⟩ := h.switched_le (L := 2 * L) (by positivity)
  obtain ⟨C, v, near⟩ := h.moduli_le n
  obtain ⟨b, pos, diagonal⟩ := exists_diagonal F
  have grow (r : ℝ) (p : 0 < r) : Tendsto (r * ·) atTop atTop := tendsto_id.const_mul_atTop p
  refine (div_pos pos (Real.exp_pos (3 / 8))).not_ge ((ge_of_tendsto (((Real.tendsto_exp_atTop.comp (grow (1 / 4) (by simp))).const_div_atTop (C * exp v)).add
    (Real.tendsto_exp_atTop.const_div_atTop |E|)) ?_).trans (add_zero 0).le)
  filter_upwards [(grow (2 * n + 1) (by positivity)).eventually (Real.tendsto_exp_atTop.eventually (eventually_moduli F)),
    (grow (2 * n + 2) (by positivity)).eventually diagonal, eventually_ge_atTop 0] with y moduli diagonal o
  have key := switch (Real.exp_pos ((2 * n + 1) * y)) p le c ((2 * n + 2) * y)
  rw [← Real.exp_sub, show (2 * n + 2) * y - (2 * n + 1) * y = y by ring, ← sub_eq_iff_eq_add] at key
  have := (Complex.re_le_norm _).trans (le_of_eq_of_le (congrArg _ key.symm) (norm_sub_le_of_le (norm_sum_le_of_le _ fun 𝔮 m =>
    norm_mul_le_of_le (Complex.norm_of_nonneg (r := plateau _) (expNegInvGlue.nonneg _)).le (near y 𝔮 m)) (far (exp y) (Real.one_le_exp o) _)))
  rw [Complex.ofReal_re, ← sum_mul, ← Real.exp_nat_mul, ← Real.exp_add, show n * y + (2 * n + 2) * y / 2 = (2 * n + 2) * y - y by ring] at this
  exact absorb moduli diagonal this

end Automorphic.Abelian
