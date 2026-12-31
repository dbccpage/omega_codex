import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.PieceSelection.SubtorusInvariants
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.PieceSelection.RandomChainsSample
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit
open GaussianFoundations Finset Matrix Filter Topology
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] [Complete K] {ι : Type} [Fintype ι] {τ : Bool → ℍ}

section
variable {ν α : Type} [Fintype ν] [Fintype α] {V : α → Sheaf.Twist τ ν} (C : Sheaf.Chain K V) {Z : Cls ν} {t : ℝ}

theorem gainAtMeanSlope_smul (i) (p : 0 ≤ t) : gainAtMeanSlope C i (t • Z) = t * gainAtMeanSlope C i Z := by rw [gainAtMeanSlope, Cls.deg_smul, Sheaf.gain_smul p, gainAtMeanSlope]

theorem gainAtMeanSlope_le (i) (z : Z.Nonneg) (h : Sheaf.spread V (C.bot i) (C.top i) Z ≠ ⊤) (p : 0 < t) :
    gainAtMeanSlope C i Z ≤ t * C.size i + (Sheaf.spread V (C.bot i) (C.top i) Z).toReal / t := by
  obtain r | r := (zero_le_size C i).eq_or_lt
  · refine Sheaf.gain_le (C.algebraic _) (bot_le_top C i) fun S s => ?_
    obtain rfl : C.bot i = S := eq_of_le_of_rk_le s.2.1 ((rk_mono s.2.2).trans (sub_eq_zero.1 r.symm).le)
    simp [← r, Sheaf.Chain.bot, Cls.deg]; positivity
  have e : (Sheaf.cls V (C.top i) - Sheaf.cls V (C.bot i)).deg Z = (C.slope i).deg Z * C.size i := by
    rw [← size_smul_slope, mul_comm]; exact (Sheaf.against Z).map_smul _ _
  have := (ENNReal.ofReal_le_iff_le_toReal h).1 <|
    Sheaf.gain_sq_le (A := C.bot i) (B := C.top i) (C.algebraic _) (C.algebraic _) (bot_le_top C i) z ((C.slope i).deg Z)
  rw [e, ← Sheaf.Chain.size, sub_self, max_self, sub_zero, ← gainAtMeanSlope] at this
  grw [← this]
  field_simp
  nlinarith [sq_nonneg (t * C.size i - gainAtMeanSlope C i Z), sq_nonneg (t * C.size i), sq_nonneg (gainAtMeanSlope C i Z)]

variable [Nonempty α]

theorem sum_gainAtMeanSlope_le (h : C.Tempered) (z : Z.Nonneg) (p : 0 < t) : (∑ i, gainAtMeanSlope C i Z) / Fintype.card α ≤ t + C.σ₀ Z ^ 2 / t := by
  have k := ENNReal.sum_ne_top.1 (h Z z)
  grw [sum_le_sum fun i m => gainAtMeanSlope_le C i z (k i m) p]
  rw [sum_add_distrib, ← mul_sum, sum_sizes, ← sum_div, ← ENNReal.toReal_sum k, Sheaf.Chain.σ₀, Real.sq_sqrt (by positivity), Sheaf.Chain.spread]
  exact le_of_eq (by field_simp)

theorem isSymm_pull {R : Type} [CommRing R] {ι : Type} {M : Matrix ν ν R} (h : M.IsSymm) (A : Matrix ν ι R) : (Aᵀ * M * A).IsSymm := by
  simp [Matrix.IsSymm, h.eq, Matrix.mul_assoc]

def chainOf (C : (Sheaf.chains K V).Chain) : Sheaf.Chain K V := C.1

variable (E : Ensemble (Sheaf.chains K V) ι)

@[reducible] def sample : Sample ι where
  Ω := E.law.Ω
  w o := E.law.w o / Fintype.card α
  N o := numbers (chainOf (E.law.val o).1) (E.law.val o).2
  nonneg o := div_nonneg (E.law.nonneg o) (Nat.cast_nonneg _)
  total := by simpa using E.law.total
  symm _ a f := isSymm_pull ((V a).2 f) _

theorem pullCls_rescale (A : Matrix ν ι ℝ) (M) : pullCls A M = (E.d : ℝ) ^ 2 • pullCls ((E.d : ℝ)⁻¹ • A) M := by
  have := E.pos
  funext f
  simp only [pullCls_apply, Pi.smul_apply, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  exact (one_smul ℝ _).symm.trans (congrArg (· • _) (by field_simp))

theorem sample_means {φ : Cls ι → ℝ} (ψ : Matrix ν ι ℝ → Cls ν → ℝ) {c : ℝ} (h : ∀ R M, φ ((E.d : ℝ) ^ 2 • pullCls R M) = c * ψ R M) :
    (sample E).before φ = c * E.mean (fun _ R => (Sheaf.chains K V).M.mean (ψ R)) ∧
      (sample E).after φ = c * E.mean fun C R => ((Sheaf.chains K V).g C).mean (ψ R) := by
  replace h (A M) := (congrArg φ (pullCls_rescale E A M)).trans (h _ M)
  simp only [Sample.before_apply, Sample.after_apply, Numbers.before, Numbers.after, Ensemble.mean, Law.mean, mul_sum]
  have a' (w x : ℝ) : w / Fintype.card α * (c * x) = c * (w * ((Fintype.card α : ℝ)⁻¹ * x)) := by ring
  have b' (w r x : ℝ) : w / Fintype.card α * (r * (c * x)) = c * (w * (r / Fintype.card α * x)) := by ring
  refine ⟨sum_congr rfl fun o _ => sum_congr rfl fun a _ => ?_, sum_congr rfl fun o _ => sum_congr rfl fun i _ => ?_⟩
  · have := (congrArg φ (numbers_M (chainOf (E.law.val o).1) (E.law.val o).2 a)).trans (h _ _)
    exact (congrArg _ this).trans (a' _ _)
  · exact (congrArg _ (congrArg _ (h _ _))).trans (b' _ _ _)

omit [Nonempty α] in
theorem entry_rescale (R : Matrix ν ι ℝ) (M f) (s : ι → ℤ) : entry ((t • pullCls R M) f) s s = t * M.deg (.line f (R *ᵥ fun j => s j)) := by
  rw [entry_self, ← Cls.push_line, ← deg_pullCls]; exact (Sheaf.against _).map_smul _ _

omit [Nonempty α] in
theorem length_rescale (A : Matrix ν ι ℤ) (s : ι → ℤ) :
    ((t • A.map (↑)) *ᵥ fun j => (s j : ℝ)) ⬝ᵥ ((t • A.map (↑)) *ᵥ fun j => (s j : ℝ)) = t ^ 2 * (A *ᵥ s ⬝ᵥ A *ᵥ s : ℤ) := by
  rw [smul_mulVec, ← cast_mulVec, smul_dotProduct, dotProduct_smul]; simp [dotProduct, sq, mul_assoc]

theorem sample_e_le (f) (s : ι → ℤ) (p : 0 < t) : (sample E).sum (fun o i => ((sample E).N o).e i f s) / E.d ^ 2 ≤
    t + (E.mean (fun C R => (Sheaf.chains K V).σ₀ C (.line f (R *ᵥ fun j => s j)) ^ 2) / t +
      8 * E.mean fun _ R => (R *ᵥ fun j => s j) ⬝ᵥ (R *ᵥ fun j => s j)) := by
  nth_rw 1 [← one_mul t, ← E.law.total]
  rw [Sample.sum, Ensemble.mean, Ensemble.mean, Law.mean, Law.mean, sum_div, sum_div, sum_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun o _ => ?_
  dsimp +instances only
  have w := E.law.nonneg o
  generalize E.law.val o = x
  have := sum_gainAtMeanSlope_le (chainOf x.1) x.1.2 (Cls.nonneg_line f (((E.d : ℝ)⁻¹ • x.2.map (↑)) *ᵥ fun j => (s j : ℝ))) p
  conv_lhs at this => rw [smul_mulVec, Cls.line_smul, ← cast_mulVec]; simp only [gainAtMeanSlope_smul _ _ (sq_nonneg _), ← mul_sum]
  rw [length_rescale, sum_add_distrib, ← mul_sum, sum_sizes]
  have k : (Fintype.card α : ℝ)⁻¹ * Fintype.card α = 1 := by simp
  change _ ≤ t + (Sheaf.chains K V).σ₀ x.1 _ ^ 2 / t at this
  linear_combination E.law.w o * this + 8 * E.law.w o * (x.2 *ᵥ s ⬝ᵥ x.2 *ᵥ s : ℤ) / E.d ^ 2 * k

theorem inv_le_length {s : ι → ℤ} (z : s ≠ 0) : ((E.d : ℝ) ^ 2)⁻¹ ≤ E.mean fun _ R => (R *ᵥ fun j => s j) ⬝ᵥ (R *ᵥ fun j => s j) := by
  rw [← one_mul (_⁻¹), ← E.law.total, sum_mul]
  refine sum_le_sum fun o _ => mul_le_mul_of_nonneg_left ?_ (E.law.nonneg o)
  dsimp only
  rw [length_rescale, inv_pow]
  refine le_mul_of_one_le_right (by positivity) (Int.cast_one_le_of_pos (lt_of_le_of_ne' (sum_nonneg fun _ _ => mul_self_nonneg _) fun h => ?_))
  exact z (E.injective o ((dotProduct_self_eq_zero.1 h).trans (mulVec_zero _).symm))

end

theorem fades [Nonempty ι] {ν α : ℕ → Type} [∀ n, Fintype (ν n)] [∀ n, Fintype (α n)] [∀ n, Nonempty (α n)] {V : ∀ n, α n → Sheaf.Twist τ (ν n)}
    {E : ∀ n, Ensemble (Sheaf.chains K (V n)) ι} {β : ℝ} (F : Forget E β) : EnsembleLimitConditions (fun n => sample (E n)) (fun n => (E n).d ^ 2) β := by
  have d (n) : (0 : ℝ) < (E n).d ^ 2 := by have := (E n).pos; positivity
  refine ⟨d, ?_, fun f s => tendsto_order.2 ⟨fun a h => .of_forall fun n => h.trans_le ?_, fun ε p => ?_⟩, fun f s ε p => ?_, fun f f' s t => ?_⟩
  · have := squeeze_zero (fun n => (inv_pos.2 (d n)).le) (fun n => inv_le_length (E n) one_ne_zero) (F.length 1)
    exact (tendsto_nhdsWithin_iff.2 ⟨this, .of_forall fun n => inv_pos.2 (d n)⟩).inv_tendsto_nhdsGT_zero.congr fun _ => inv_inv _
  · exact div_nonneg (sum_nonneg fun o _ => mul_nonneg (Sample.nonneg _ o) (sum_nonneg fun _ _ => Numbers.e_nonneg _ _ _ _)) (d n).le
  · have := ((F.σ₀ f s).div_const (ε / 2)).add ((F.length s).const_mul 8)
    filter_upwards [this.eventually_lt_const (u := ε / 2) (by simpa)] with n h
    exact (sample_e_le (E n) f s (half_pos p)).trans_lt (by linarith)
  · obtain ⟨A, a⟩ := F.tail f s
    obtain ⟨B, b⟩ := F.moment f s
    filter_upwards [eventually_gt_atTop 0, ((tendsto_pow_atTop two_ne_zero).const_div_atTop (A + B)).eventually_lt_const (half_pos p)] with L l small
    filter_upwards [a L l _ (half_pos p)] with n a
    have d := d n
    have u := (sample_means (E n) (φ := overshoot f s (L * (E n).d ^ 2)) (c := ((E n).d ^ 2) ^ 2)
      (fun R M => max (|M.deg (.line f (R *ᵥ fun j => s j))| - L) 0 ^ 2) fun R M => by
        rw [overshoot, entry_rescale, abs_mul, abs_of_pos d, ← mul_pow, mul_max_of_nonneg _ _ d.le, mul_zero, mul_sub, mul_comm L]).2
    have v := (sample_means (E n) (φ := fun g => entry (g f) s s ^ 4 / (L * (E n).d ^ 2) ^ 2) (c := ((E n).d ^ 2) ^ 2 / L ^ 2)
      (fun R M => M.deg (.line f (R *ᵥ fun j => s j)) ^ 4) fun R M => by rw [entry_rescale]; field_simp).1
    have le (x y : ℝ) (p : 0 < y) : max (|x| - y) 0 ^ 2 ≤ x ^ 4 / y ^ 2 := by
      rw [show x ^ 4 / y ^ 2 = (x ^ 2 / y) ^ 2 by ring]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le ((le_div_iff₀ p).2 (by nlinarith [sq_abs x, sq_nonneg (|x| - y), abs_nonneg x])) (by positivity)) 2
    have w := ((sample (E n)).before_mono (φ := overshoot f s (L * (E n).d ^ 2)) fun g _ => le _ _ (mul_pos l d)).trans_eq v
    grw [u, w, a, b n]
    linear_combination ((E n).d ^ 2 : ℝ) ^ 2 * small.le
  · have := F.form (.line f fun j => s j) (.line f' fun j => t j) (Cls.nonneg_line _ _).isSymm (Cls.nonneg_line _ _).isSymm
    simp only [Cls.push_line] at this
    unfold Raises
    convert this using 2 with n
    · obtain ⟨u, v⟩ := sample_means (E n) (φ := fun g => entry (g f) s s * entry (g f') t t) (c := ((E n).d ^ 2) ^ 2)
        (fun R M => M.deg (.line f (R *ᵥ fun j => s j)) * M.deg (.line f' (R *ᵥ fun j => t j))) fun R M => by rw [entry_rescale, entry_rescale]; ring
      rw [u, v, ← mul_sub, mul_div_cancel_left₀ _ (pow_pos (d n) 2).ne']
      exact (sum_sub_distrib _ _).symm.trans (sum_congr rfl fun _ _ => (mul_sub _ _ _).symm)
    · have e : ((s ⬝ᵥ t : ℤ) : ℝ) = (fun j => (s j : ℝ)) ⬝ᵥ fun j => t j := by simp [dotProduct]
      rw [e]
      cases f <;> cases f' <;> simp [Cls.line, vecMulVec_mul_vecMulVec, sq]
