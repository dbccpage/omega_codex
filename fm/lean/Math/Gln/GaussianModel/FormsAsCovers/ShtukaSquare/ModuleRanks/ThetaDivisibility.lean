import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.KleimanUpper

noncomputable section
namespace FormsAsCovers.Blur.Hodge
open Grand Chain 𝔸 MeasureTheory Set Filter Topology Real
variable {n : ℕ}

theorem eventually_act_le : ∀ᶠ g : GL (Fin n) 𝔸 in 𝓝 1, ∀ μ, Integrates μ → IsRational μ → ∀ R > 0, ∫ x, (g • widen R (bell n)) x ∂μ ≤ gaussianMass μ (2 ^ 1 * R) := by
  have l : ∀ᶠ g : GL (Fin n) 𝔸 in 𝓝 1, ∀ i j, (g.1 i j).2 ∈ 𝔸.multiples 1 := eventually_all.2 fun i => eventually_all.2 fun j =>
    ((isOpen_multiples one_ne_zero).preimage (continuous_snd.comp (Units.continuous_val.matrix_elem i j))).mem_nhds
      (mem_multiples_one.2 (by by_cases e : i = j <;> simp [e, Matrix.one_apply]))
  have b : ∀ᶠ g : GL (Fin n) 𝔸 in 𝓝 1, ‖realMap g.1‖ < 2 := by
    have : Continuous fun g : GL (Fin n) 𝔸 => realMap g.1 := continuous_clm_apply.2 fun u =>
      (PiLp.continuous_toLp ..).comp ((Units.continuous_val.matrix_map continuous_fst).matrix_mulVec continuous_const)
    refine (this.norm.tendsto 1).eventually_lt_const (lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_) one_lt_two)
    change ‖WithLp.toLp 2 ((Matrix.map (1 : Matrix (Fin n) (Fin n) 𝔸) fun x : 𝔸 => x.1).mulVec u.ofLp)‖ ≤ _
    rw [Matrix.map_one _ rfl rfl]; simp
  filter_upwards [l, b] with g l b μ i r R p
  have P : 0 < 2 ^ 1 * R := by positivity
  refine integral_mono (i _) (i _) ((mulEquiv g).surjective.forall.2 fun x => ?_)
  change (g • widen R (bell n)) (g.1.mulVec x) ≤ widen (2 ^ 1 * R) (bell n) (g.1.mulVec x)
  rw [Test.act_apply, inv_mulVec_mulVec, widen_apply p.ne', bell_apply]
  split_ifs with k
  swap; · exact (isTheta_bell.widen P).nonneg _
  have u : finite (g.1.mulVec x) ∈ lattice (Fin n) 1 := by rw [finite_mulVec, ← one_mul (1 : ℚ)]; exact mulVec_mem_lattice l k
  rw [widen_apply P.ne', bell_apply, ite_eq_left_of_eq_true _ _ (eq_true (by exact u)), neg_mul, neg_mul]; gcongr
  rw [real_vec, real_vec, real_mulVec]
  simp only [norm_smul, norm_inv, norm_of_nonneg p.le, norm_of_nonneg P.le]
  grw [(realMap g.1).le_opNorm, b]; exact le_of_eq (by field_simp)

theorem eventually_sum_act_le (a) : ∃ C, ∀ᶠ g : GL (Fin n) 𝔸 in 𝓝 1, ∀ c : Chain n, HasHeight a c → ∀ s : Finset ℕ,
    ∑ j ∈ s, ∫ x, (g • term n a j) x ∂whole c ≤ C * height a c := by
  set S := ∑' j : ℕ, ((2 ^ j : ℝ) ^ a)⁻¹
  obtain ⟨m, b⟩ : ∃ m : ℕ, ∀ᶠ g : GL (Fin n) 𝔸 in 𝓝 1, ∀ μ, Integrates μ → IsRational μ → ∀ R > 0, ∫ x, (g • widen R (bell n)) x ∂μ ≤ gaussianMass μ (2 ^ m * R) :=
    ⟨1, eventually_act_le⟩
  refine ⟨(2 ^ m) ^ (n + a) * (1 + S), b.mono fun g b c h s => ?_⟩
  have f := factor_pos (n := n) h.ne_zero
  let T (j : ℕ) := ((2 ^ j : ℝ) ^ (n + a))⁻¹ * gaussianMass (whole c) (2 ^ j)
  have k (j) : ∫ x, (g • term n a j) x ∂whole c ≤ factor n a * (2 ^ m) ^ (n + a) * (T (m + j) + ((2 ^ j : ℝ) ^ a)⁻¹ * T m) := by
    have i := h.integrates_whole.map_mulVec g⁻¹
    have b (R p) : gaussianMass ((whole c).map (g⁻¹.1.mulVec ·)) R ≤ gaussianMass (whole c) (2 ^ m * R) :=
      ((integral_map_mulVec g⁻¹ _).trans (by rw [inv_inv])).trans_le (b _ h.integrates_whole h.rational_whole R p)
    rw [← inv_inv g, ← integral_map_mulVec, integral_term i]
    grw [heat_inv_le_heat_one i (one_le_pow₀ one_le_two), b 1 one_pos, b (2 ^ j) (by positivity)]
    simp only [T, mul_one, pow_add, mul_pow]; exact le_of_eq (by field_simp)
  have u : ∑ j ∈ s, T (m + j) ≤ height a c / factor n a := by simpa [T] using h.sum_le (s.map (addLeftEmbedding m))
  have v : T m ≤ height a c / factor n a := by simpa [T] using h.sum_le {m}
  have w : ∑ j ∈ s, ((2 ^ j : ℝ) ^ a)⁻¹ ≤ S := (summable_dyadic h.ne_zero).sum_le_tsum s fun _ _ => by positivity
  have := height_nonneg a c
  grw [Finset.sum_le_sum fun j _ => k j, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, u, v, w]
  exact le_of_eq (by field_simp)

theorem eventually_height_le (a) : ∃ C ≥ 0, ∀ᶠ g : GL (Fin n) 𝔸 in 𝓝 1, absDet g = 1 → ∀ c : Chain n, HasHeight a c → height a (g⁻¹ • c) ≤ C * height a c := by
  obtain ⟨A, u⟩ := eventually_sum_act_le (n := n) a
  refine ⟨2 * |A|, by positivity, ?_⟩
  have dual : Continuous (dualGL (ι := Fin n)) := Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩
  filter_upwards [u, (dual.tendsto' 1 1 (by simp)).eventually u] with g u v e c h
  have b {μ} (m : μ ≤ whole c) (g : GL (Fin n) 𝔸) (j) := integral_mono_measure m (ae_of_all _ ((isTheta_term a j).act g).nonneg) (h.integrates_whole _)
  have k (j) : divisor (g⁻¹ • c) (term n a j) ≤ (∫ x, (g • term n a j) x ∂whole c) + absDet g * ∫ x, (dualGL g • term n a j) x ∂whole c := by
    rw [← divisor_act _ g, smul_inv_smul, divisor, h.integral_whole, Test.mirror_act, mirror_term]
    exact add_le_add (le_add_of_nonneg_right (integral_nonneg ((isTheta_term a j).act _).nonneg))
      ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left (b mirror_le_whole _ j) (absDet_pos g).le))
  have k (s : Finset ℕ) : ∑ j ∈ s, divisor (g⁻¹ • c) (term n a j) ≤ 2 * |A| * height a c := by
    have := height_nonneg a c
    grw [Finset.sum_le_sum fun j _ => k j, Finset.sum_add_distrib, ← Finset.mul_sum, e, u c h, v c h, ← le_abs_self A]; exact le_of_eq (by ring)
  exact (summable_of_sum_le (fun j => (isTheta_term a j).divisor_nonneg _) k).tsum_le_of_sum_le k

end FormsAsCovers.Blur.Hodge

namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur.True Equation Diagonal Image
open scoped ENNReal
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n}

theorem descend {R : Type} [Sections R] {Y : Geometry R} {x : R →ₒ S.R} (h : HasImage S.whole Y.toSpace x) {a b e T : ℝ} {u v : R} {s} (mu : u ∈ sec R a) (mv : v ∈ sec R b)
    (ms : s ∈ S.sec (e, a - b)) (pe : 0 ≤ e) (eq : x u * S.fst (S.Θ e) = x v * s) (pT : 0 < T - a) : Y.G (Y.im u (T - a)) (Y.im v (T - b)) = 0 := by
  refine ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm ?_ ENNReal.toReal_nonneg)).resolve_right (Y.ne_top (Y.im_le mu _))
  have lim : Tendsto (fun t : ℝ => Y.len (Y.Γ 1) * (T - a) ^ S.d * (1 - (1 - e * t⁻¹) ^ S.d)) atTop (𝓝 0) := by
    simpa using ((((tendsto_inv_atTop_zero.const_mul e).const_sub 1).pow S.d).const_sub 1).const_mul (Y.len (Y.Γ 1) * (T - a) ^ S.d)
  refine ge_of_tendsto lim ((eventually_gt_atTop e).mono fun t lt => ?_)
  have pt := pe.trans_lt lt; have pv := S.vol_pos; have pd := sub_pos.2 lt
  obtain ⟨c, pc, i⟩ := h.image pt
  obtain ⟨Φ, i⟩ := i {0, 1, T, a, b} {(0, 1)} (Set.toFinite _).countable (Set.countable_singleton _) (by simpa using S.one_mem)
  have both := i.snd (T := T) (ι := Bool) (b := fun l => cond l b a) (P := fun l => cond l v u) (by simp) (fun l : Bool => by cases l <;> simp) (Bool.forall_bool.2 ⟨mu, mv⟩) h rfl
  have one := i.snd (T := T) (b := fun _ : Unit => b) (P := fun _ => v) (.inr (.inr (.inl rfl))) (fun _ => .inr (.inr (.inr (.inr rfl)))) (fun _ => mv) h rfl
  have vol := h.len_Γ (T := 1) i rfl (by simp) (by simp)
  replace vol := (S.len_eq pt one_pos).symm.trans vol
  rw [iSup_const, iSup_const] at one
  simp only [iSup_bool_eq, cond_true, cond_false, QuaternionForms.Gauge.sup_left, sup_bot_eq, mul_add] at both
  rw [one, ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Y.ne_top (Y.im_le mv _)))] at both
  have sub : S.im (S.fst (S.Θ e)) (t - e, T - a) ≤ S.Γ (t, T - a) := by simpa using S.im_le (S.Θ_mem pe).1 (t - e, T - a)
  have sum := S.G.add_of_le sub bot_le
  have inj := S.G.map_eq (f := S.act (S.fst (S.Θ e))) (((S.Θ.val_isUnit e).map S.fst).smul_bijective.1) (S.Γ (t - e, T - a)) ⊥
  rw [Submodule.map_bot] at inj
  rw [show S.G (S.im _ _) ⊥ = _ from inj, S.len_eq pd pT, S.len_eq pt pT] at sum
  have le := (add_le_add (both.ge.trans ((S.G.anti_right (show (S.im (S.fst (S.Θ e)) (t - e, T - a)).map (S.act (x u)) ≤ _ by
    rw [← S.im_mul, eq, S.im_mul]; exact Submodule.map_mono (by simpa using S.im_le ms (t - e, T - a)))).trans (S.G.map_le ..))) le_rfl).trans
      (by simpa only [Prod.mk_sub_mk, sub_zero] using sum.le)
  have := Y.len_nonneg (Y.Γ 1)
  rw [← ENNReal.ofReal_toReal (Y.ne_top (Y.im_le mu _)), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at le
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity), mul_one] at vol
  have pow : t ^ S.d * (1 - e * t⁻¹) ^ S.d = (t - e) ^ S.d := by rw [← mul_pow]; congr 1; field_simp
  rw [mul_pow, mul_pow, ← pow] at le
  exact le_of_mul_le_mul_left (by linear_combination Y.len (Y.Γ 1) * le + (Y.G (Y.im u (T - a)) (Y.im v (T - b))).toReal * vol) (mul_pos pv (pow_pos pt S.d))

theorem eventually_divides {a : Size n} {𝓖 : Setting L n} {K : Type} [OpField K] [Variety.Consts K S.F] {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {X : AddChar V S.F₁} {γ : ℕ → V}
    {𝔾 : Subgroup (Label n)} (M : IsTrue a 𝓖 X γ 𝔾) (h : Skoda.Facts S 𝓖 K) : ∃ A : ℕ, ∀ᶠ g in 𝓝 1, g ∈ 𝔾 → ∃ φ : ℕ → V, (∀ i, (φ i).1 = g.1 • (γ i).1) ∧
      ∀ t > 0, ∃ s ∈ S.sec (A * t, A * t - t), S.snd (S.Θ (A * t)) * S.fst (S.Θ (A * t)) = S.snd (power X φ t) * s := by
  obtain ⟨w, pw, near⟩ := Hodge.eventually_height_le (n := n) a.exp
  obtain ⟨c, -, size⟩ := a.exists_le
  obtain ⟨C, large⟩ := exists_nat_ge (c * w)
  refine ⟨3 + 6 * C, ((continuous_subtype_val.tendsto (1 : Label n)).eventually near).mono fun g near m => ?_⟩
  obtain ⟨φ, φ', eq, o⟩ := M.exists_translate h (one_mem 𝔾) m
  obtain rfl : φ = γ := funext fun i => Subtype.ext ((eq i).1.trans (one_smul ..))
  refine ⟨φ', fun i => (eq i).2, fun t p => ?_⟩
  have := M.exists_divides h C.cast_nonneg (fun t p => (o t p).1) p fun P => by
    have k := isChainAt h P S.y (by simp); have k' := isChainAt h P S.x (by simp)
    filter_upwards [(o (2 * t) (by positivity)).2 k k', M.ae_generic h (by simp) k'] with x o gen
    refine ⟨_, ?_, o⟩
    have := a.nonneg (chain h P S.y (by simp) x); have := a.nonneg (chain h P S.x (by simp) x)
    grw [size g gen pw (near g.2.2 _ (gen.hasHeight a.ne_zero)), large, heights, OneMemClass.coe_one, inv_one, one_smul]
    gcongr; nlinarith [C.cast_nonneg (α := ℝ)]
  push_cast
  refine ⟨_, by convert S.mul_mem (S.Θ_mem p.le).1 this using 2; simp [neg_add_eq_sub], ?_⟩
  rw [Equation.mono, ← M.theta]; simp only [← mul_assoc]
  rw [mul_assoc (S.snd _) (S.fst (S.Θ t)), ← map_mul S.fst, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, map_one, mul_one, ← map_mul S.snd,
    ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, map_one, one_mul]
  exact (Apart.of_fixed fun g => by rw [← map_smul, S.Θ_scalar]).commute

end FormsAsCovers.Blur.ModuleRanks
