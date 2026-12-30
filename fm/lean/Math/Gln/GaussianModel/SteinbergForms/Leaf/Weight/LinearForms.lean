import Gln.GaussianModel.SteinbergForms.Leaf.Weight.VerticalDivisors
import Gln.GaussianModel.SteinbergForms.Leaf.Contact

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Roots (log unity fn)
open Filter Finset Matrix
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {Y U : Set (Pt n)} {z : Pt n}

namespace Roots
variable {y : Roots ℂ_[ℓ]} {f g : Curve}
theorem blur_le_one (y : Roots ℂ_[ℓ]) : y.blur ≤ 1 := by obtain rfl | h := eq_or_ne y 0; exacts [by simp [blur], (blur_lt_one h).le]
theorem le_blur (y : Roots ℂ_[ℓ]) : pw 1 ≤ y.blur := by simp [blur]
theorem sharp_sub_le {B} (h : y.leg (f - g) ≤ B) (k : y.blur * y.leg f ≤ B) : ‖y.sharp f - y.sharp g‖₊ ≤ B := by
  rw [Valuation.map_sub_swap] at h
  have := (y.sharp_add f (g - f)).trans ((mul_max ..).trans_le (max_le k (mul_le_of_le_one_of_le y.blur_le_one h)))
  rw [← nnnorm_neg]; convert nn_add_le this ((nnnorm_sharp _).trans_le h) using 2; rw [add_sub_cancel]; ring
end Roots

namespace Shtuka
variable (z)
@[simp] theorem kernel_sl_smul (γ : SL(n, ℚ_[ℓ])) : (γ • z).kernel = z.kernel := congrArg Classical.epsilon (by ext; simp)
@[simp] theorem side_sl_smul (γ : SL(n, ℚ_[ℓ])) (k) : (γ • z).side k = z.side k := by simp [side]
@[simp] theorem vector_sl_smul (γ : SL(n, ℚ_[ℓ])) (k) : (γ • z).vector k = z.vector k := by simp [vector]
@[simp] theorem form_sl_smul (γ : SL(n, ℚ_[ℓ])) (k a) : (γ • z).form k a = z.form k a := by simp [form]
theorem blur_side (k) : (z.side k).blur ≤ z.base.blur := by rw [side]; split <;> simp [Roots.blur]

def column (k : Fin 2) (i : Fin n) : Fin n → Curve := if k = 0 then z.mat i else (z.mat.adjugate · i)
def factor (k : Fin 2) (i : Fin n) : ℝ≥0 := univ.sup fun j => (z.side k).leg (z.column k i j)

variable {z} (o : log z.base ≠ 0)
include o
theorem isDual_kernel : z.IsDual z.kernel := Classical.epsilon_spec (exists_isDual o)
theorem side_ne (k) : z.side k ≠ 0 := by rw [side]; split; exacts [Roots.unity_ne, Roots.ne_of_log o]
theorem leg_vector_le (k j) : (z.side k).leg (z.vector k j) ≤ 1 := by
  rw [side, vector]; split
  exacts [by rw [Roots.leg_teich, ← nnnorm_untilt, Function.surjInv_eq untilt_surjective, nnnorm_toC]; exact z.nnnorm_period_le j, (isDual_kernel o).le j]
theorem wall_eq (k l) : z.wall k l = ‖z.form k (algebraMap ℚ_[ℓ] _ ∘ l)‖₊ := by
  rw [wall, form, Roots.nnnorm_sharp, side, vector]; split
  · rw [first, ← nnnorm_toC]; simp [Roots.leg_unity_eq, dotProduct, Function.surjInv_eq, Algebra.smul_def]
  · simp [(isDual_kernel o).second, dotProduct, Algebra.smul_def]
theorem wall_sl_smul (γ : SL(n, ℚ_[ℓ])) (k l) : (γ • z).wall k l = z.wall k l := by simp [wall, second_sl_smul o]

theorem cross (k) : ∃ j, (z.side k).leg (z.vector k j) = 1 ∧ ∀ i a, (z.side k).leg (z.vector k j * a ⬝ᵥ z.column k i - a ⬝ᵥ z.vector k * z.column k i j) = 0 := by
  simp only [side, vector, column]; split
  · obtain ⟨-, ⟨j, e⟩, α, h⟩ := z.period_spec
    simp only [Shtuka.log] at h; simp only [Roots.leg_unity_eq]
    exact ⟨j, by simp [Function.surjInv_eq, e, dotProduct, mat, h, sum_mul, mul_assoc, mul_comm (toC (α _))]⟩
  · have d := isDual_kernel o
    exact d.unit.imp fun j e => ⟨e, fun i a => by simpa using leg_cross o d.kills (leg_mat_adjugate · i) (Pi.single j 1) a⟩

theorem leg_column (k i a) : (z.side k).leg (a ⬝ᵥ z.column k i) = ‖z.form k a‖₊ * z.factor k i := by
  obtain ⟨j, e, h⟩ := cross o k
  have f (a) : (z.side k).leg (a ⬝ᵥ z.column k i) = (z.side k).leg (a ⬝ᵥ z.vector k) * (z.side k).leg (z.column k i j) := by
    simpa [e] using (z.side k).leg.map_add_supp (a ⬝ᵥ z.vector k * z.column k i j) (h i a)
  rw [f, form, Roots.nnnorm_sharp]; congr 1
  exact (le_sup_of_le (mem_univ j) le_rfl).antisymm <| Finset.sup_le fun l _ => by
    simpa using (f (Pi.single l 1)).trans_le (mul_le_of_le_one_left' (by simpa using leg_vector_le o k l))

theorem exists_ratio {k i} (p : z.factor k i ≠ 0) : ∃ d, ‖d‖₊ = (z.factor k i)⁻¹ ∧
    ∀ a, ‖z.form k a - d * (z.side k).sharp (a ⬝ᵥ z.column k i)‖₊ ≤ z.base.blur * ‖z.form k a‖₊ := by
  obtain ⟨j, e, h⟩ := cross o k
  have f : (z.side k).leg (z.column k i j) = z.factor k i := by simpa [form, e] using leg_column o k i (Pi.single j 1)
  have q : (z.side k).sharp (z.column k i j) ≠ 0 := by rwa [← nnnorm_ne_zero_iff, Roots.nnnorm_sharp, f]
  refine ⟨(z.side k).sharp (z.vector k j) / (z.side k).sharp (z.column k i j), by simp [e, f], fun a => ?_⟩
  have A := (z.side k).sharp_mul (z.vector k j) (a ⬝ᵥ z.column k i)
  have B := (z.side k).sharp_mul (a ⬝ᵥ z.vector k) (z.column k i j)
  have C := Roots.sharp_sub_le ((h i a).trans_le zero_le) le_rfl
  rw [map_mul, e, one_mul, leg_column o] at A C; rw [map_mul, f, ← Roots.nnnorm_sharp, ← form] at B
  grw [← z.blur_side k, div_mul_eq_mul_div, sub_div' q, nnnorm_div, Roots.nnnorm_sharp, f, div_le_iff₀ (pos_iff_ne_zero.2 p), mul_assoc]
  convert nn_sub_le (nn_sub_le A B) C using 2; ring
end Shtuka

namespace Bounded
variable (h : Bounded Y)
include h
theorem log_ne (m : z ∈ Y) : log z.base ≠ 0 := let ⟨_, _, _, p, k⟩ := h; norm_pos_iff.1 (p.trans_le (k z m).2)

theorem le_factor (k) : ∃ c > 0, ∀ z ∈ Y, ∃ i, c ≤ z.factor k i := by
  by_contra! H
  obtain ⟨δ, -, q, T⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  choose z m H using fun s => H _ (q s)
  have N (i j) : Null (.of atTop) fun s => ((z s).side k).leg ((z s).column k i j) :=
    Null.mono (T.mono_left (Ultrafilter.of_le _)) fun s => le_trans (le_sup_of_le (mem_univ j) le_rfl) (H s i).le
  generalize Ultrafilter.of (atTop : Filter ℕ) = 𝒰 at N
  obtain ⟨r, l, c, p, B⟩ := h
  obtain ⟨C, q, l⟩ := Roots.exists_height_le Cl l
  have b (s i j) := l _ (((z s).norm_entry_le i j).trans (B _ (m s)).1)
  have o : ¬Null 𝒰 fun s => ‖log (z s).base‖₊ := not_null.2 ⟨⟨c, p.le⟩, p, .of_forall fun s => (B _ (m s)).2⟩
  simp only [Shtuka.side, Shtuka.column] at N; split_ifs at N
  · obtain ⟨D, -, d⟩ := Shtuka.nnnorm_log_base_le Cl n q
    simp only [Shtuka.mat_apply, Roots.leg_unity, null_iff] at N
    refine o ((Null.const_mul (null_iff.2 fun ε e => ?_) D).mono fun s => d _ (b s))
    simp only [pi_nnnorm_lt_iff e, eventually_all]; exact (N · · ε e)
  have t : Tame 𝒰 fun s => (z s).base := ⟨⟨_, fun s => Shtuka.height_base_le (b s)⟩, fun h => o (Null.mono h fun _ => Roots.nnnorm_log_le _)⟩
  let h (i) : Shtuka.Both n := (Pi.single i 1, 0)
  have R (z : Pt n) (i) : z.row (h i) = z.entry i := by ext1; simp [h, Shtuka.row_apply, Shtuka.site_apply, Pi.single_apply]
  have E (z : Pt n) : z.mix h = z := Shtuka.ext (funext (R z))
  obtain ⟨d, p, T⟩ := not_null.1 (t.not_null_leg_tee o)
  choose v V using fun j i => t.exists_smul (x := fun s => (z s).swap h i (0, Pi.single j 1)) ⟨_, fun s => Shtuka.height_base_le fun _ => Shtuka.height_row_le (b s) _⟩ <|
    Null.cancel (((N i j).mul (t.leg_bdd (Tame.const (𝒰 := 𝒰) Roots.unity_ne).1)).mono fun s => by
      rw [← map_pow, ← map_mul, Shtuka.fn_swap, E]; simp [vecMul, dotProduct, Shtuka.row_apply, Pi.single_apply, apply_ite fn, Roots.fn_unity, mul_comm])
      (not_null.2 ⟨_, pow_pos p _, T.mono fun s T => pow_le_pow_left' T (n - 1)⟩)
  have S (k i) : (fun s => ((z s).translate (of v)).entry k i - (Shtuka.torsion Cl 1).entry k i) ∈ small 𝒰 Cl := by
    have N (j) := Null.mul (V j i) ⟨C, .of_forall (b · k j)⟩
    simp only [Roots.height, ← Valuation.map_mul] at N
    refine Null.cancel ((Null.sum (t := univ) N).mono fun s => (Valuation.map_mul ..).ge.trans ((congrArg _ ?_).trans (Valuation.map_neg ..)).le) t.2
    have e : fn ((z s).swap h i (h k)) = (1 : Matrix (Fin n) (Fin n) ℚ_[ℓ]) k i • fn (z s).base := mul_left_cancel₀ (pow_ne_zero (n - 1) elementT_ne_zero) <| by
      rw [Shtuka.fn_swap, E, R]; refine (congrFun₂ (z s).mat.mul_adjugate k i).trans ?_; simp [one_apply, Shtuka.det_eq]
    have := (z s).swap_eq_sum h i (h k)
    simp only [e, R, mul_comm (fn ((z s).entry _ _))] at this
    simp [Shtuka.entry_translate, Shtuka.torsion, sub_mul, mul_sub, ← this, mul_sum, Roots.fn_unity, mul_comm elementT]
  obtain ⟨D, P, d⟩ := Shtuka.height_base_sub_le Cl n (C := max (‖fun i j => v j i‖₊ * C) (unity : Roots Cl).height) (lt_max_of_lt_right Roots.height_unity_pos)
  have M : (fun s => (of v).det • (z s).base - unity) ∈ small 𝒰 ℂ_[ℓ] := null_iff.2 fun ε e => by
    filter_upwards [eventually_all.2 fun k => eventually_all.2 fun i => null_iff.1 (S k i) _ (div_pos (half_pos e) P)] with s k
    refine lt_of_le_of_lt ?_ (half_lt_self e)
    simpa [Shtuka.base_translate, mul_div_cancel₀ _ P.ne'] using d ((z s).translate (of v)) (Shtuka.torsion Cl 1)
      (fun i j => le_sup_of_le_left <| (Shtuka.height_site_le (z := (z s).transpose) (fun _ _ => b ..) ..).trans (mul_le_mul_left (nnnorm_le_pi_nnnorm (fun i j => v j i) j) _))
      (fun i j => by by_cases e : i = j <;> simp [Shtuka.torsion, e]) _ fun i j => (k i j).le
  have : (of v).det ≠ 0 := fun e => (Tame.const (𝒰 := 𝒰) Roots.unity_ne).2 (by simpa [e, Pi.neg_def] using neg_mem M)
  exact o (Null.mono (Submodule.smul_mem _ (of v).det⁻¹ M) fun s => le_trans (by simp [this]) (Roots.nnnorm_log_le _))

theorem family_base : Family (analytic Y) Y (·.base) := Shtuka.family_base (z := id) h.family_entry

theorem approx_column (k i a) {ε : ℝ≥0} (e : 0 < ε) : ∃ g, Analytic Y g ∧ ∀ z ∈ Y,
    ‖(z.side k).sharp (a ⬝ᵥ z.column k i) - toC (g z)‖₊ ≤ z.base.blur * max ε ((z.side k).leg (a ⬝ᵥ z.column k i)) := by
  obtain ⟨F, c, p, l⟩ : Family (analytic Y) Y (·.side k) ∧ ∃ c > 0, ∀ z ∈ Y, c ≤ ‖z.side k‖ := by
    simp only [Shtuka.side]; split; · exact ⟨.const _, _, norm_pos_iff.2 Roots.unity_ne, fun _ _ => le_rfl⟩
    have ⟨_, _, c, p, k⟩ := h
    exact ⟨h.family_base, (Roots.exists_le_norm ℂ_[ℓ] (C := ⟨c, p.le⟩) p).imp fun _ l => ⟨l.1, fun z m => l.2 _ ((k z m).2.trans z.base.nnnorm_log_le)⟩⟩
  let M : Matrix (Fin n) (Fin n) (families (analytic Y) Y) := of fun i j => ⟨_, Algebra.subset_adjoin ⟨_, h.family_entry i j, rfl⟩⟩
  have m (j) : (·.column k i j) ∈ families (analytic Y) Y := by
    simp only [Shtuka.column]; split; · simpa [M, Shtuka.mat] using (M i j).2
    convert (M.adjugate j i).2 with z
    have := congrFun₂ (((Pi.evalRingHom _ z).comp (families (analytic Y) Y).val.toRingHom).map_adjugate M) j i
    exact (this.trans (congrArg (adjugate · j i) (Matrix.ext fun _ _ => Roots.fn_up _))).symm
  obtain ⟨g, G, d, ⟨s, D⟩, j, H⟩ := F.approx p l (f := fun z => a ⬝ᵥ z.column k i)
    (by convert sum_mem (t := univ) fun j _ => Subalgebra.smul_mem _ (m j) (a j); simp [dotProduct]) e
  refine ⟨g * d⁻¹, (analytic Y).mul_mem G ⟨s, D.inv (c := ⟨c, p.le⟩ ^ j) (pow_pos p j) fun z m => (pow_le_pow_left₀ p.le (l z m) j).trans (H z m).1.ge⟩, fun z m => ?_⟩
  grw [← z.blur_side k, ← (H z m).2, ← nnnorm_neg, neg_sub, div_eq_mul_inv]; rfl

theorem blur_le : ∃ q < 1, ∀ z ∈ Y, z.base.blur ≤ q := by
  obtain ⟨r, l, k⟩ := h.family_base.1
  obtain ⟨C, -, l⟩ := Roots.exists_height_le ℂ_[ℓ] l
  obtain ⟨c, b⟩ := NormedField.exists_lt_nnnorm ℚ_[ℓ] (C / (unity : Roots ℂ_[ℓ]).height)
  have o := smul_ne_zero (nnnorm_pos.1 b.pos) (Roots.unity_ne (K := ℂ_[ℓ]))
  rw [div_lt_iff₀ Roots.height_unity_pos, ← Roots.height_smul] at b
  exact ⟨_, Roots.blur_lt_one o, fun z m => negPower_anti (min_le_min_left _ ((Roots.size_le_size o (Roots.ne_of_log (h.log_ne m))).2
    (Roots.height_le_iff.1 ((l _ (k z m)).trans b.le))))⟩

theorem leading_column (k i a) : Leading Y fun z => (z.side k).sharp (a ⬝ᵥ z.column k i) :=
  h.blur_le.imp fun _ l => ⟨l.1, fun _ e => (h.approx_column k i a e).imp fun _ h => ⟨h.1, fun z m => by grw [h.2 z m, l.2 z m, Roots.nnnorm_sharp]⟩⟩

theorem gens_factor (k i) : Gens (Leading Y) Y (·.factor k i) :=
  (Gens.finsetSup (s := univ) fun j _ => .single (h.leading_column k i (Pi.single j 1))).congr fun _ _ => by simp [Shtuka.factor]

theorem leading_ratio {k i} (l : Above Y (·.factor k i)) (a) {b} (p : Above Y (‖·.form k b‖₊)) : Leading Y fun z => z.form k a / z.form k b := by
  obtain ⟨q, o, B⟩ := h.blur_le
  choose! d e D using fun z (m : z ∈ Y) => z.exists_ratio (h.log_ne m) (l.pos m).ne'
  have N (z) (m : z ∈ Y) : d z ≠ 0 := by rw [← nnnorm_pos, e z m]; exact inv_pos.2 (l.pos m)
  have L (a) : Leading Y fun z => z.form k a / d z := (h.leading_column k i a).near o fun z m => by
    grw [div_sub' (N z m), nnnorm_div, nnnorm_div, D z m, B z m, mul_div_assoc]
  exact ((L a).div (L b) ((p.mul l).mono fun z m => by simp [e z m])).congr fun z m => div_div_div_cancel_right₀ (N z m) ..
end Bounded

theorem vertical_factor (k) (i : Fin n) (q : ℚ) : Vertical fun z : Pt n => max (pw q) (z.factor k i) :=
  .of_gens fun _ y => ⟨(Gens.pw q).sup (y.1.gens_factor k i), _, negPower_pos q, by simp⟩

theorem vertical_form (k) (a : Fin n → Curve) (q : ℚ) : Vertical fun z : Pt n => max (pw q) ‖z.form k a‖₊ := vertical_iff.2 fun Y y => by
  have g := Gens.finsetSup (s := univ) fun i _ => y.1.gens_factor k i
  have b : Above Y fun z => univ.sup (z.factor k) := (y.1.le_factor k).imp fun c h => ⟨h.1, fun z m => let ⟨i, l⟩ := h.2 z m; le_sup_of_le (mem_univ i) l⟩
  refine ⟨_, _, ((Gens.pw q).mul g).sup (Gens.finsetSup (s := univ) fun i _ => .single (y.1.leading_column k i a)), g,
    ((Above.const (negPower_pos q)).mul b).mono fun _ _ => le_sup_left, b, fun z m => ?_⟩
  simp [Shtuka.leg_column (y.1.log_ne m), ← NNReal.mul_finset_sup, ← max_mul, (b.pos m).ne']

theorem vertical_wall (k) (l : Fin n → ℚ_[ℓ]) (q : ℚ) : Vertical fun z : Pt n => max (pw q) (z.wall k l) :=
  (vertical_form k _ q).congr fun _ o => by rw [Shtuka.wall_eq o]

theorem Affinoid.patch_factor (h : Affinoid Y) (k) : ∀ᶠ U in patches Y, ∃ i, Above U (·.factor k i) := by
  obtain ⟨c, p, l⟩ := h.1.le_factor k
  obtain ⟨j, e⟩ := exists_nat_negPower_le p
  choose t a b using fun i => (Vertical.pw j).special (vertical_factor k i (j + 1)) Y h
  refine (eventually_patches (s := univ.sigma t) (V := (·.2)) (fun z m => ?_) fun i m => ?_).mono fun U ⟨_, i, m, s⟩ => ⟨i.1, pw j, negPower_pos _, fun z y => ?_⟩
  · obtain ⟨i, l⟩ := l z m
    obtain ⟨V, x, y⟩ := a i ⟨m, le_sup_of_le_right (by simpa using e.trans l)⟩
    exact ⟨⟨i, V⟩, by simpa, y⟩
  · exact (b _ _ (mem_sigma.1 m).2).imp_right fun h _ m => (h m).1
  · simpa [zero_lt_one.not_ge] using ((b _ _ (mem_sigma.1 m).2).2 (s y)).2

theorem Affinoid.leading_ratio (h : Affinoid Y) {k} (a) {b} (p : Above Y (‖·.form k b‖₊)) : ∀ᶠ U in patches Y, Leading U fun z => z.form k a / z.form k b := by
  filter_upwards [h.patch, h.patch_factor k] with U ⟨u, l⟩ ⟨i, f⟩ using u.1.leading_ratio f a (p.subset l)

theorem Roots.near_tilt (x : Roots ℂ_[ℓ]) (k : ℕ) :
    ‖untilt (Curve.tilt x - 1) - (x ((ℓ : ℚ_[ℓ])⁻¹ ^ k) - 1) ^ ℓ ^ k‖₊ ≤ pw 2⁻¹ * max (pw 2⁻¹ ^ ℓ ^ k) ‖x‖₊ := by
  have e := Tilted.seq_sub k (a := Curve.tilt x) (b := 1) (by simp) (by simp)
  rw [untilt_apply, ← Tilted.seq_pow_self _ k, ← Curve.nnnorm_tilt_sub, ← Tilted.nnnorm_seq _ k, ← (pow_left_mono _).map_max]
  change ‖x _ - 1 - _‖₊ ≤ _ at e
  generalize x _ - 1 = a, Tilted.seq _ k = b at *
  have B : ‖b‖₊ ≤ max (pw 2⁻¹) ‖b‖₊ := le_sup_right
  replace e : ‖a - b‖₊ ≤ pw 2⁻¹ * max (pw 2⁻¹) ‖b‖₊ := by grw [e, ← le_max_left, ← pw_add]; norm_num
  have A := (nn_le_iff (e.trans (mul_le_of_le_one_left' (by simp)))).2 B
  generalize max (pw 2⁻¹) ‖b‖₊ = M at *
  induction ℓ ^ k with
  | zero => simp
  | succ j i =>
    rw [show b ^ (j + 1) - a ^ (j + 1) = (b ^ j - a ^ j) * b - (a - b) * a ^ j by ring]
    refine nn_sub_le ?_ ?_ <;> rw [nnnorm_mul]
    exacts [by grw [i, B, mul_assoc, pow_succ], by grw [e, nnnorm_pow, A, mul_assoc, pow_succ']]

theorem Roots.max_level (x : Roots ℂ_[ℓ]) (k : ℕ) {c} (l : pw 2⁻¹ ^ ℓ ^ k ≤ c) : max c ‖(x ((ℓ : ℚ_[ℓ])⁻¹ ^ k) - 1) ^ ℓ ^ k‖₊ = max c ‖x‖₊ := by
  rw [max_eq_of_near (q := pw 2⁻¹) (a := untilt (Curve.tilt x - 1)) (by simp) (by grw [x.near_tilt, l]; simp)]; simp

theorem exists_level {c : ℝ≥0} (p : 0 < c) : ∃ k : ℕ, pw 2⁻¹ ^ ℓ ^ k ≤ c := (NNReal.exists_pow_lt_of_lt_one p (b := pw 2⁻¹) (by simp)).imp fun _ h =>
  (pow_le_pow_of_le_one zero_le (by simp) (Nat.lt_pow_self ell_prime.one_lt).le).trans h.le

theorem Bounded.leading_tilt (h : Bounded Y) (y) : Leading Y fun z => untilt (Curve.tilt (z.base - y) - 1) := ⟨pw 2⁻¹, by simp, fun ε e => by
  obtain ⟨k, l⟩ := exists_level e
  obtain ⟨g, a, b⟩ := (pow_mem (sub_mem ((Curve.family_iff.1 (h.family_base.add (.const (-y)))).2 ((ℓ : ℚ_[ℓ])⁻¹ ^ k)) (one_mem _)) (ℓ ^ k)).2 _ (mul_pos (negPower_pos 2⁻¹) e)
  simp only [← sub_eq_add_neg] at b
  exact ⟨g, a, fun z m => by
    simpa using nn_sub_le (((z.base - y).near_tilt k).trans (mul_le_mul_right (max_le_max_right _ l) _)) ((b ⟨z, m⟩).trans (mul_le_mul_right le_sup_left _))⟩⟩

theorem vertical_dist (y) (q : ℚ) : Vertical fun z : Pt n => max (pw q) ‖z.base - y‖₊ := by simpa using Vertical.of_leading (n := n) (fun _ h => h.1.leading_tilt y) q

end SteinbergForms.Leaf
