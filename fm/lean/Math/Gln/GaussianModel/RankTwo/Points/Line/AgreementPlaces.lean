import Gln.GaussianModel.RankTwo.Points.Line.Defs
import Gln.GaussianModel.RankTwo.Planes.Directions
import Gln.GaussianModel.RankTwo.Planes.Matrices.AbsoluteValues
import Gln.GaussianModel.RankTwo.Planes.Matrices.SiegelLemma

noncomputable section
namespace RankTwoForms.Points.Line
open GaussianFoundations Maass Lattices Planes Filter Topology Real Finset NumberField IsDedekindDomain Module Logs
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Motives.Fields (layer layer_mono exists_mem_layer)
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {K : Type} [Field K] [NumberField K] (e : K →+* Qbar) {U : L.Div} {z z' : Qbar} {ζ : ℕ}

theorem tendsto_log : Tendsto (fun ζ : ℕ => log ζ) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem eventually_le_log (C : ℝ) {γ : ℝ} (g : 0 < γ) : ∀ᶠ ζ : ℕ in atTop, C ≤ γ * log ζ := (tendsto_log.const_mul_atTop g).eventually_ge_atTop C

theorem exists_field (z z' : Qbar) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (e : K →+* Qbar) (a a' : K), e a = z ∧ e a' = z' := by
  obtain ⟨m, h⟩ := exists_mem_layer z
  obtain ⟨n, k⟩ := exists_mem_layer z'
  exact ⟨layer (max m n), _, inferInstance, algebraMap _ _, ⟨z, layer_mono le_sup_left h⟩, ⟨z', layer_mono le_sup_right k⟩, rfl, rfl⟩

theorem divisor_sup (D E) : (W.wide e).divisor (D ⊔ E) = (W.wide e).divisor D ⊔ (W.wide e).divisor E := by
  rw [← neg_neg (D ⊔ E), neg_sup, map_neg, Wide.divisor_inf]; simp [neg_inf]

theorem divisor_eq (D) : (W.wide e).divisor D = D none • (W.wide e).div none + ∑ 𝔭 ∈ D.some.support, D (some 𝔭) • (W.wide e).div (some 𝔭) :=
  Finsupp.linearCombination_option ..

theorem meet_eq (a : K) : meet W (e a) ζ = (W.wide e).divisor (-logs (ζ - a) ⊔ 0) := by
  simp [meet, divisor_sup, ← W.size_eq]

theorem finrank_mul_degree_size {y : K} (n : y ≠ 0) : finrank ℚ K * ddeg (W.size (e y)) = ∑ σ : K →+* ℂ, (log (house y) - log ‖σ y‖) := by
  have h := FinitePlace.prod_eq_inv_abs_norm n
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm] at h
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding] at h
  have a : ∑ 𝔭 ∈ (logs y).some.support, logs y (some 𝔭) = -log |(Algebra.norm ℚ y : ℝ)| := by
    rw [← finsum_eq_sum_of_support_subset _ (by simp)]
    exact (log_finprod fun 𝔭 => abs_pos (some 𝔭) n).symm.trans ((congrArg log h).trans (by simp))
  have b : |(Algebra.norm ℚ y : ℝ)| = ∏ σ : K →+* ℂ, ‖σ y‖ := by
    rw [← norm_prod, Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (· y) (· y) fun _ => rfl, ← Algebra.norm_eq_prod_embeddings]; simp
  rw [b, log_prod (by simp [n])] at a
  have : (finrank ℚ K : ℝ) ≠ 0 := mod_cast finrank_pos.ne'
  simp only [W.size_eq, divisor_eq, map_add, map_sum, map_smul, Wide.divisorDegree_div, W.unit_wide, smul_eq_mul, ← sum_mul, a]
  simp [Spot.abs, Embeddings.card]; field_simp; ring

theorem eventually_conj (a : K) : ∀ᶠ ζ : ℕ in atTop, (ζ - a : K) ≠ 0 ∧ 0 ≤ logs (ζ - a : K) none ∧ |log (house (ζ - a : K)) - log ζ| ≤ log 2 ∧
    ∀ σ : K →+* ℂ, |log ‖σ (ζ - a)‖ - log ζ| ≤ log 2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * house a + 2)] with ζ l
  have := house_nonneg a
  have c (σ : K →+* ℂ) : |‖σ (ζ - a)‖ - ζ| ≤ ζ / 2 := by
    have := abs_norm_sub_norm_le (ζ - σ a) ζ
    simp at this ⊢; linarith [norm_embedding_le_house a σ]
  have k {x : ℝ} (h : |x - ζ| ≤ ζ / 2) : |log x - log ζ| ≤ log 2 := by
    rw [abs_le] at h
    rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add, ← log_mul, ← log_mul] <;> try linarith
    constructor <;> apply log_le_log <;> linarith
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have lo : ζ / 2 ≤ house (ζ - a : K) := by linarith [abs_le.1 (c σ), norm_embedding_le_house (ζ - a : K) σ]
  have hi : house (ζ - a : K) ≤ ζ + ζ / 2 := (canonicalEmbedding.norm_le_iff ..).2 fun σ => by linarith [abs_le.1 (c σ)]
  refine ⟨fun e => ?_, log_nonneg (one_le_pow₀ (by linarith)), k (abs_le.2 ⟨by linarith, by linarith⟩), fun σ => k (c σ)⟩
  simp [e, house] at lo; linarith

theorem logs_sub_le {x y : K} (𝔭) (n : x - y ≠ 0) : logs (x - y) (some 𝔭) ≤ max (logs x (some 𝔭)) (logs y (some 𝔭)) :=
  le_max_iff.2 <| (le_max_iff.1 (abs_sub_le_of_le (𝔭 := 𝔭) (α := x) (α' := y) le_sup_left le_sup_right)).imp
    (log_le_log (abs_pos (some 𝔭) n)) (log_le_log (abs_pos (some 𝔭) n))

theorem logs_nat (n : ℕ) (𝔭) : logs (n : K) (some 𝔭) ≤ 0 := by simpa using logs_le (isIntegral_natCast (B := K) n) (some 𝔭)

theorem smul_infty (t : ℝ) : t • W.infty = (W.wide e).divisor (.single none (finrank ℚ K * t)) := by
  simp [W.infty_eq e, smul_smul, mul_comm, -Finsupp.single_mul]

theorem exists_poles (z : Qbar) : ∃ (d : ℕ) (C : ℝ), d ≠ 0 ∧ ∀ᶠ ζ : ℕ in atTop,
    W.size d + (W.size (ζ - z) ⊔ 0) ≤ (log ζ + C) • W.infty ∧ (log ζ - log 2) • W.infty ≤ W.size (ζ - z) ⊔ 0 := by
  obtain ⟨K, _, _, e, a, -, rfl, -⟩ := exists_field z z
  obtain ⟨d, n, h⟩ := Siegel.exists_denom (logs a)
  refine ⟨d, log (house (d : K)) + log 2, n, ?_⟩
  filter_upwards [eventually_conj a] with ζ ⟨o, p, k, _⟩
  rw [← map_natCast e, ← map_natCast e, ← map_sub, W.size_eq, W.size_eq, smul_infty W e, smul_infty W e, ← map_zero (W.wide e).divisor, ← divisor_sup, ← map_add]
  have ⟨k, k'⟩ := abs_le.1 k
  have r : (0 : ℝ) ≤ finrank ℚ K := by positivity
  constructor <;> apply Wide.divisor_mono <;> rintro (_ | 𝔭) <;> simp [-logs_apply, -Finsupp.single_mul, p]
  · simp [Spot.abs]; nlinarith
  · have := (log_le_iff_le_exp (abs_pos _ (Nat.cast_ne_zero.2 n))).2 (h 𝔭)
    have := logs_sub_le 𝔭 o
    have := logs_nat ζ 𝔭
    have := logs_nat d 𝔭
    simp only [logs_apply] at *; grind
  · simp [Spot.abs]; nlinarith

theorem meet_nonneg : 0 ≤ meet W z ζ := le_sup_right

theorem abs_degree_meet_sub_log_le (z) : ∃ C, ∀ᶠ ζ in atTop, |ddeg (meet W z ζ) - log ζ| ≤ C := by
  obtain ⟨d, C, -, h⟩ := exists_poles W z
  obtain ⟨K, _, _, e, a, -, rfl, -⟩ := exists_field z z
  refine ⟨|C| + 3 * log 2, ?_⟩
  filter_upwards [eventually_conj a, h] with ζ ⟨o, _, k, l⟩ ⟨hi, lo⟩
  have r : (0 : ℝ) < finrank ℚ K := mod_cast finrank_pos
  have s : |finrank ℚ K * ddeg (W.size (e (ζ - a)))| ≤ finrank ℚ K * (2 * log 2) := by
    grw [finrank_mul_degree_size W e o, abs_sum_le_sum_abs, sum_le_card_nsmul _ _ (2 * log 2) fun σ _ => by have := l σ; grind]
    simp [Embeddings.card]
  rw [abs_mul, abs_of_pos r, mul_le_mul_iff_right₀ r, map_sub, map_natCast] at s
  have hi := divisor_degree_mono hi
  have lo := divisor_degree_mono lo
  have := congrArg ddeg (posPart_sub_negPart (W.size (ζ - e a)))
  simp only [map_add, map_sub, map_smul, W.degree_size_nat, W.degree_infty, smul_eq_mul, posPart_def, negPart_def] at hi lo this
  rw [meet]; grind

theorem modulus_meet (z) : ∀ᶠ ζ in atTop, Modulus W (meet W z ζ) := by
  obtain ⟨C, h⟩ := abs_degree_meet_sub_log_le W z
  obtain ⟨K, _, _, e, a, -, rfl, -⟩ := exists_field z z
  filter_upwards [eventually_conj a, h, tendsto_log.eventually_gt_atTop C] with ζ ⟨_, p, _⟩ h l
  have o : 0 < ddeg (meet W (e a) ζ) := by grind
  rw [meet_eq, divisor_eq, show (-logs (ζ - a) ⊔ 0) none = 0 by simpa using p, zero_smul, zero_add] at o ⊢
  refine modulus_ideals e (by simp) (pos_of_mul_pos_left ?_ (W.wide e).unit_pos.le)
  simpa only [map_sum, map_smul, Wide.divisorDegree_div, sum_mul, smul_eq_mul] using o

def part (z : Qbar) (U : L.Div) (ζ : ℕ) : L.Div := (meet W z ζ - U) ⊔ 0

theorem part_nonneg : 0 ≤ part W z U ζ := le_sup_right

theorem part_le (p : 0 ≤ U) : part W z U ζ ≤ meet W z ζ := sup_le (sub_le_self _ p) le_sup_right

theorem le_divisorDegree_part : ddeg (meet W z ζ) - ddeg U ≤ ddeg (part W z U ζ) := map_sub ddeg (meet W z ζ) U ▸ divisor_degree_mono le_sup_left

theorem tendsto_part (z) (p : 0 ≤ U) : Tendsto (fun ζ => ddeg (part W z U ζ) / log ζ) atTop (𝓝 1) := by
  obtain ⟨C, h⟩ := abs_degree_meet_sub_log_le W z
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ (tendsto_log.const_div_atTop (C + ddeg U)))
  filter_upwards [h, tendsto_log.eventually_gt_atTop 0] with ζ h l
  rw [div_sub_one l.ne', norm_div, norm_of_nonneg l.le, norm_eq_abs]; gcongr
  have := divisor_degree_mono (part_le W (z := z) (ζ := ζ) p)
  have := le_divisorDegree_part W (z := z) (ζ := ζ) (U := U)
  have := divisor_degree_nonneg p
  grind

theorem tendsto_divisorDegree_part (z) (U : L.Div) : Tendsto (fun ζ => ddeg (part W z U ζ)) atTop atTop := by
  obtain ⟨C, h⟩ := abs_degree_meet_sub_log_le W z
  refine tendsto_atTop_mono' _ (h.mono fun ζ h => ?_) (tendsto_log.atTop_add (tendsto_const_nhds (x := -(C + ddeg U))))
  have := le_divisorDegree_part W (z := z) (ζ := ζ) (U := U)
  grind

@[simp] theorem part_zero : part W z 0 ζ = meet W z ζ := by simp [part, meet_nonneg]

theorem modulus_part (z) (p : 0 ≤ U) : ∀ᶠ ζ in atTop, Modulus W (part W z U ζ) := by
  filter_upwards [modulus_meet W z, (tendsto_divisorDegree_part W z U).eventually_gt_atTop 0] with ζ m o using m.of_le ⟨le_sup_right, o⟩ (part_le W p)

theorem part_inf (n : z ≠ z') : ∀ᶠ U in atTop, ∀ᶠ ζ in atTop, part W z U ζ ⊓ part W z' U ζ = 0 := by
  obtain ⟨K, _, _, e, a, b, rfl, rfl⟩ := exists_field z z'
  filter_upwards [eventually_ge_atTop ((W.wide e).divisor (-logs (b - a) ⊔ 0))] with U u
  filter_upwards [eventually_conj a] with ζ ⟨_, p, _⟩
  have : meet W (e a) ζ ⊓ meet W (e b) ζ ≤ U := by
    rw [meet_eq, meet_eq, ← Wide.divisor_inf]
    refine (Wide.divisor_mono _ ?_).trans u
    rintro (_ | 𝔭) <;> simp only [Finsupp.inf_apply, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply]
    · grind
    have := logs_sub_le (x := ζ - a) (y := ζ - b) 𝔭 (by grind)
    rw [sub_sub_sub_cancel_left] at this; grind
  ext x
  have h : min ((meet W (e a) ζ).1 x) ((meet W (e b) ζ).1 x) ≤ U.1 x := this x
  change min (max ((meet W (e a) ζ).1 x - U.1 x) 0) (max ((meet W (e b) ζ).1 x - U.1 x) 0) = 0
  grind

theorem pairwise_part {α : Type} {S : Finset α} {c : α → Qbar} (i : Set.InjOn c S) :
    ∀ᶠ U in atTop, ∀ᶠ ζ in atTop, (S : Set α).Pairwise fun j k => part W (c j) U ζ ⊓ part W (c k) U ζ = 0 := by
  simp only [Set.Pairwise, mem_coe, eventually_all_finset, eventually_imp_distrib_left]
  exact fun j m k m' n => part_inf W (i.ne m m' n)

theorem congruent_part (z) {s w : Leg} {h : ℝ} (l : (w : ℝ) ≤ s) (k : 0 ≤ h) (B) :
    ∀ᶠ U in atTop, ∀ᶠ ζ : ℕ in atTop, Congruent W ((h * w) • part W z U ζ) h ⟨B, s, w, z⟩ ⟨B, s, w, ζ⟩ := by
  obtain ⟨K, _, _, e, a, -, rfl, -⟩ := exists_field z z
  filter_upwards [eventually_ge_atTop ((W.wide e).divisor (-logs (⌊(s : ℝ) / w⌋₊.factorial : K) ⊔ 0))] with U u
  filter_upwards [eventually_conj a] with ζ ⟨o, p, _⟩
  set D := ((-logs (ζ - a) ⊔ 0) - (-logs (⌊(s : ℝ) / w⌋₊.factorial : K) ⊔ 0)) ⊔ 0
  have d (v) : D v = max (max (-logs (ζ - a) v) 0 - max (-logs (⌊(s : ℝ) / w⌋₊.factorial : K) v) 0) 0 := rfl
  have le : part W (e a) U ζ ≤ (W.wide e).divisor D := by rw [divisor_sup, map_sub, ← meet_eq, map_zero, part]; gcongr
  rw [← map_natCast e]
  refine (Exact.of_close e D.some.support (D <| some ·) l k fun 𝔭 m => ⟨le_max_right .., fun k _ => by simpa using abs_choose_int (𝔭 := 𝔭) ζ k, ?_⟩).congruent.symm.of_le ?_
  · rw [← exp_log (abs_pos _ o), ← exp_log (abs_pos (some 𝔭) (Nat.cast_ne_zero.2 ⌊(s : ℝ) / w⌋₊.factorial_ne_zero)), ← exp_add, exp_le_exp]
    simp only [Finsupp.mem_support_iff, Finsupp.some_apply, d, logs_apply] at m ⊢; grind
  · refine (smul_le_smul_of_nonneg_left le (by positivity)).trans_eq ?_
    simp [divisor_eq, show D none = 0 by grind, smul_sum, smul_smul]

end RankTwoForms.Points.Line
