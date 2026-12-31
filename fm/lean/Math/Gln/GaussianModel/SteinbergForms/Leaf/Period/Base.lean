import Gln.GaussianModel.SteinbergForms.Leaf.Defs
import Gln.GaussianModel.SteinbergForms.Leaf.FarguesFontaineCurve

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Roots (log unity fn)
open Matrix Finset
open scoped MatrixGroups NNReal

section
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (v : Valuation R ℝ≥0)
theorem val_sign (σ : ℤˣ) (a : R) : v (σ • a) = v a := by obtain rfl | rfl := Int.units_eq_one_or σ <;> simp

theorem val_det_le {M : Matrix ι ι R} {C : ι → ℝ≥0} (h : ∀ i j, v (M i j) ≤ C i) : v M.det ≤ ∏ i, C i := by
  rw [← det_transpose, det_apply]; refine v.map_sum_le fun σ _ => ?_
  rw [val_sign, map_prod]; exact prod_le_prod fun i _ => h ..

theorem val_det_sub_le {M N : Matrix ι ι R} {C d : ℝ≥0} (h : ∀ i j, v (M i j) ≤ C) (k : ∀ i j, v (N i j) ≤ C) (l : ∀ i j, v (M i j - N i j) ≤ d * C) :
    v (M.det - N.det) ≤ d * C ^ Fintype.card ι := by
  rw [det_apply, det_apply, ← sum_sub_distrib]; refine v.map_sum_le fun σ _ => ?_
  rw [← smul_sub, val_sign, ← card_univ]
  induction (univ : Finset ι) using Finset.cons_induction with
  | empty => simp
  | cons i s _ r =>
    rw [prod_cons, prod_cons, card_cons, show ∀ a b c d : R, a * b - c * d = a * (b - d) + (a - c) * d by intros; ring]
    refine v.map_add_le ?_ ?_ <;> rw [map_mul]
    · grw [h, r]; apply le_of_eq; ring
    · grw [l, map_prod, prod_le_pow_card s _ C fun _ _ => k ..]; apply le_of_eq; ring

theorem pow_dvd_mul_det {M : Matrix ι ι R} {t a : R} {c : ι → R} {k} (h : ∀ i j, t ∣ a * M i j - c i * M k j) :
    t ^ (Fintype.card ι - 1) ∣ a ^ (Fintype.card ι - 1) * M.det := by
  choose N e using h
  have p (a : R) : a ^ (Fintype.card ι - 1) = ∏ i, if i = k then 1 else a := by simp [prod_ite, filter_ne']
  refine ⟨det (of fun i j => if i = k then M k j else N i j), ?_⟩
  rw [p, p, ← det_mul_column, ← det_mul_column]
  refine det_eq_of_forall_row_eq_smul_add_const (fun i => if i = k then 0 else c i) k (by simp) fun i j => ?_
  by_cases h : i = k <;> simp [h, ← e]
end

variable [SteinbergRankThree.Datum] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {n k : ℕ} {S : Type} {f g : Curve} {ρ : ℝ}

def elementT : Curve := fn (unity : Roots ℂ_[ℓ])
theorem Roots.fn_unity : fn (unity : Roots K) = elementT := by rw [← Roots.fn_up, Roots.up_unity, elementT]
@[simp] theorem Roots.fn_eq_zero {x : Roots K} : fn x = 0 ↔ x = 0 := map_eq_zero_iff _ Roots.fn_injective
@[simp] theorem elementT_ne_zero : elementT ≠ 0 := fun h => by have := Roots.size_unity (K := ℂ_[ℓ]); rw [Roots.fn_eq_zero.1 h] at this; simp [Roots.size] at this
@[simp] theorem theta_tElement_eq_zero : elementT.theta = 0 := by simp [elementT]

def graded (k : ℕ) : Submodule ℚ_[ℓ] Curve := LinearMap.eqLocus Curve.frob.toLinearMap (LinearMap.mulLeft _ (ℓ ^ k))
theorem mem_graded : f ∈ graded k ↔ f.frob = ℓ ^ k * f := .rfl
theorem fn_mem_graded (x : Roots K) : fn x ∈ graded 1 := by simp [mem_graded]

theorem graded_of_mul {r} (h : elementT ^ r * f ∈ graded (r + k)) : f ∈ graded k := by
  have : (ℓ : Curve) ≠ 0 := by rw [← map_natCast (algebraMap ℚ_[ℓ] Curve), map_ne_zero]; exact NeZero.ne _
  rw [mem_graded, map_mul, map_pow, elementT, Roots.frob_fn, ← elementT] at h
  exact mem_graded.2 (mul_left_cancel₀ (pow_ne_zero r (mul_ne_zero this elementT_ne_zero)) (h.trans (by ring)))

theorem tElement_dvd_of_theta_eq_zero (h : f ∈ graded k) (o : f.theta = 0) : elementT ∣ f :=
  Roots.fn_dvd (Roots.fn_eq_zero.not.1 elementT_ne_zero) h (by simpa [Roots.leg_unity_eq])

theorem tElement_pow_dvd_of_dvd_mul {r} (h : f ∈ graded (r + k)) (o : g.theta ≠ 0) (d : elementT ^ r ∣ g * f) : elementT ^ r ∣ f := by
  induction r generalizing f with
  | zero => simp
  | succ r i =>
    obtain ⟨f, rfl⟩ := tElement_dvd_of_theta_eq_zero h (by simpa [o] using map_dvd Curve.theta d)
    rw [pow_succ'] at d ⊢; rw [mul_left_comm] at d; rw [mul_dvd_mul_iff_left elementT_ne_zero] at d ⊢
    exact i (graded_of_mul (r := 1) (by rwa [pow_one, ← add_assoc, add_comm 1])) d

namespace Roots
variable {x y : Roots K}
def height (x : Roots K) : ℝ≥0 := gauss 1 (fn x)
@[simp] theorem height_up : (up x).height = x.height := by simp [height]
@[simp] theorem height_eq_zero : x.height = 0 ↔ x = 0 := by rw [height, gauss_eq_zero one_pos, fn_eq_zero]
@[simp] theorem height_zero : (0 : Roots K).height = 0 := by simp
theorem height_le_iff : x.height ≤ y.height ↔ ‖x‖ ≤ ‖y‖ := gauss_fn_le_iff one_pos
theorem gauss_smul (p : 0 < ρ) (c : ℚ_[ℓ]) (f : Curve) : gauss ρ (c • f) = ‖c‖₊ ^ ρ * gauss ρ f := by rw [Algebra.smul_def, map_mul, gauss_algebraMap p]
theorem height_smul (c : ℚ_[ℓ]) : (c • x).height = ‖c‖₊ * x.height := by simp [height, gauss_smul]
theorem height_add_le {C} (a : x.height ≤ C) (b : y.height ≤ C) : (x + y).height ≤ C := by rw [height, map_add]; exact Valuation.map_add_le _ a b
theorem height_sub_le {C} (a : x.height ≤ C) (b : y.height ≤ C) : (x - y).height ≤ C := by rw [height, map_sub]; exact Valuation.map_sub_le _ a b
theorem height_sum_le {ι C} {s : Finset ι} {x : ι → Roots K} (a : ∀ i ∈ s, (x i).height ≤ C) : (∑ i ∈ s, x i).height ≤ C := by
  rw [height, map_sum]; exact Valuation.map_sum_le _ a
theorem unity_ne : (unity : Roots K) ≠ 0 := by rw [Ne, ← fn_eq_zero, fn_unity]; exact elementT_ne_zero
theorem height_unity_pos : 0 < (unity : Roots K).height := pos_iff_ne_zero.2 (height_eq_zero.not.2 unity_ne)
theorem nnnorm_log_le (x : Roots K) : ‖log x‖₊ ≤ x.height := by simpa [leg_unity, height] using leg_le_gauss (fn x) unity_ne

variable (K) in
theorem exists_height_le {r : ℝ} (h : r < 1) : ∃ C > 0, ∀ x : Roots K, ‖x‖ ≤ r → x.height ≤ C := by
  obtain ⟨k, l⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (unity_ne (K := K))) h
  refine ⟨(unity : Roots K).height / ‖(ℓ : ℚ_[ℓ]) ^ k‖₊, div_pos height_unity_pos (nnnorm_pos.2 (NeZero.ne _)), fun x b => ?_⟩
  rw [le_div_iff₀' (nnnorm_pos.2 (NeZero.ne _)), ← height_smul, height_le_iff, Roots.norm_smul (NeZero.ne _)]
  refine le_trans ?_ ((pow_le_pow_left₀ (norm_nonneg _) b k).trans l.le)
  rw [← Real.rpow_natCast _ k]
  exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) x.norm_lt_one.le (by simp) (by simp; exact_mod_cast (Nat.lt_pow_self (Fact.out : (ℓ).Prime).one_lt).le)

variable (K) in
theorem exists_norm_le (C : ℝ≥0) : ∃ r < 1, ∀ x : Roots K, x.height ≤ C → ‖x‖ ≤ r := by
  obtain ⟨c, h⟩ := NormedField.exists_lt_nnnorm ℚ_[ℓ] (C / (unity : Roots K).height)
  rw [div_lt_iff₀ height_unity_pos, ← height_smul] at h
  exact ⟨_, norm_lt_one _, fun x l => height_le_iff.1 (l.trans h.le)⟩

variable (K) in
theorem exists_le_height {r : ℝ} (h : 0 < r) : ∃ c > 0, ∀ x : Roots K, r ≤ ‖x‖ → c ≤ x.height := by
  obtain ⟨k, l⟩ := exists_pow_lt_of_lt_one h (unity : Roots K).norm_lt_one
  refine ⟨((ℓ : ℚ_[ℓ]) ^ k • unity : Roots K).height, by rw [height_smul]; exact mul_pos (nnnorm_pos.2 (NeZero.ne _)) height_unity_pos, fun x b => ?_⟩
  grw [height_le_iff, Roots.norm_smul (NeZero.ne _), ← b, ← l, ← Real.rpow_natCast _ k]
  exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (norm_lt_one _).le (by simp) (by simp; exact_mod_cast (Nat.lt_pow_self (Fact.out : (ℓ).Prime).one_lt).le)

variable (K) in
theorem exists_le_norm {C : ℝ≥0} (p : 0 < C) : ∃ r > 0, ∀ x : Roots K, C ≤ x.height → r ≤ ‖x‖ := by
  obtain ⟨c, q, h⟩ := NormedField.exists_nnnorm_lt ℚ_[ℓ] (div_pos p (height_unity_pos (K := K)))
  rw [lt_div_iff₀ height_unity_pos, ← height_smul] at h
  exact ⟨_, norm_pos_iff.2 (smul_ne_zero (nnnorm_pos.1 q) unity_ne), fun x l => height_le_iff.1 (h.le.trans l)⟩
end Roots

namespace Shtuka
variable (z : Shtuka K n) (a b : Matrix (Fin n) (Fin n) ℚ_[ℓ])

def mat : Matrix (Fin n) (Fin n) Curve := .of fun i j => fn (z.entry i j)
theorem mat_apply (i j) : z.mat i j = fn (z.entry i j) := rfl
theorem mat_smul : (a • z).mat = (algebraMap _ Curve).mapMatrix a * z.mat := by
  ext; simp [mat, mul_apply, entry_smul, site_apply, Algebra.smul_def]
theorem mat_translate : (z.translate b).mat = z.mat * (algebraMap _ Curve).mapMatrix b := by
  ext; simp [mat, mul_apply, entry_translate, Algebra.smul_def, mul_comm]
theorem frob_mat : Curve.frob.toRingHom.mapMatrix z.mat = (ℓ : Curve) • z.mat := by ext; exact Roots.frob_fn _

variable [NeZero n]

theorem exists_base : ∃ y : Roots ℂ_[ℓ], z.mat.det = elementT ^ (n - 1) * fn y := by
  have m : z.mat.det ∈ graded (n - 1 + 1) := (Curve.frob.toRingHom.map_det _).trans (by rw [frob_mat]; simp [Nat.sub_add_cancel NeZero.one_le])
  obtain ⟨a, c, k, o, h⟩ : ∃ (a : Curve) (c : Fin n → Curve) (k : Fin n), a.theta ≠ 0 ∧ ∀ i j, elementT ∣ a * z.mat i j - c i * z.mat k j := by
    by_cases! h : ∀ i j, log (z.entry i j) = 0
    · exact ⟨1, 0, 0, by simp, fun i j => by simpa [mat] using tElement_dvd_of_theta_eq_zero (fn_mem_graded (z.entry i j)) (by simp [h])⟩
    obtain ⟨k, l, h⟩ := h
    exact ⟨z.mat k l, (z.mat · l), k, by simpa [mat], fun i j => tElement_dvd_of_theta_eq_zero (k := 2) (by simp [mem_graded, mat]; ring)
      (by simpa [mat, sub_eq_zero, mul_comm] using congrArg toC (z.minor i k j l))⟩
  obtain ⟨f, e⟩ := tElement_pow_dvd_of_dvd_mul m (g := a ^ (n - 1)) (by simp [o]) (by simpa using pow_dvd_mul_det h)
  obtain ⟨y, rfl⟩ := Roots.exists_fn (f := f) (by rw [e] at m; simpa [mem_graded] using graded_of_mul m)
  exact ⟨y, e⟩

def base : Roots ℂ_[ℓ] := z.exists_base.choose
theorem det_mat : z.mat.det = fn (unity : Roots ℂ_[ℓ]) ^ (n - 1) * fn z.base := z.exists_base.choose_spec
theorem det_eq : z.mat.det = elementT ^ (n - 1) * fn z.base := z.det_mat
attribute [irreducible] base
theorem base_eq {z : Shtuka K n} {y} (h : z.mat.det = elementT ^ (n - 1) * fn y) : z.base = y :=
  Roots.fn_injective (mul_left_cancel₀ (pow_ne_zero _ elementT_ne_zero) (z.det_eq.symm.trans h))
theorem base_smul : (a • z).base = a.det • z.base := base_eq <| by
  rw [mat_smul, det_mul, ← RingHom.map_det, det_eq, map_smul, Algebra.smul_def, mul_left_comm]
@[simp] theorem base_transpose : z.transpose.base = z.base := base_eq ((det_transpose z.mat).trans z.det_eq)
theorem base_translate : (z.translate b).base = b.det • z.base := by simp [translate, base_smul]
omit [NeZero n] in @[simp] theorem mat_up : z.up.mat = z.mat := by simp [mat]
@[simp] theorem base_up : z.up.base = z.base := base_eq (by rw [mat_up, det_eq])
@[simp] theorem base_torsion : (torsion K b).base = b.det • unity := base_eq <| by
  rw [show (torsion K b).mat = elementT • (algebraMap _ Curve).mapMatrix b by ext; simp [mat, torsion, Roots.fn_unity, Algebra.smul_def, mul_comm],
    det_smul, ← RingHom.map_det, map_smul, Algebra.smul_def, Roots.fn_unity, Fintype.card_fin, ← pow_sub_one_mul (NeZero.ne n)]; ring
omit [NeZero n] in
theorem mat_diag (k : Fin n) (y : Roots K) : (diag k y).mat = diagonal fun i => if i = k then fn y else elementT := by
  ext i j; simp only [mat, diag, diagonal, of_apply]; split_ifs <;> simp [Roots.fn_unity]
@[simp] theorem base_diag (k : Fin n) (y : Roots K) : (diag k y).base = Roots.up y := base_eq <| by
  simp [mat_diag, prod_ite, filter_ne', filter_eq', mul_comm]

theorem family_base {A : Subalgebra K (S → K)} {Y} {z : S → Shtuka K n} (h : ∀ i j, Family A Y fun s => Roots.up ((z s).entry i j)) :
    Family A Y fun s => (z s).base := by
  let M : Matrix (Fin n) (Fin n) (families A Y) := of fun i j => ⟨_, Algebra.subset_adjoin ⟨_, h i j, rfl⟩⟩
  refine .of_mul M.det.2 (k := n - 1) fun s _ => (((Pi.evalRingHom _ s).comp (families A Y).val.toRingHom).map_det M).trans ?_
  rw [← det_mat]; exact congrArg det (Matrix.ext fun _ _ => Roots.fn_up _)

variable (K n) in
theorem height_base_sub_le {C : ℝ≥0} (p : 0 < C) : ∃ D > 0, ∀ z z' : Shtuka K n, (∀ i j, (z.entry i j).height ≤ C) → (∀ i j, (z'.entry i j).height ≤ C) →
    ∀ d, (∀ i j, (z.entry i j - z'.entry i j).height ≤ d) → (z.base - z'.base).height ≤ D * d := by
  have q : 0 < gauss 1 elementT := Roots.height_unity_pos
  refine ⟨C ^ n / C / gauss 1 elementT ^ (n - 1), by positivity, fun z z' h k d l => ?_⟩
  have := val_det_sub_le (gauss 1) (M := z.mat) (N := z'.mat) (d := d / C) h k fun i j => by simpa [p.ne', Roots.height, mat] using l i j
  rw [det_eq, det_eq, ← mul_sub, ← map_sub, map_mul, map_pow, ← le_div_iff₀' (by positivity), Fintype.card_fin] at this
  exact this.trans_eq (by ring)

variable (K n) in
theorem norm_base_sub_le {r : ℝ} (h : r < 1) : ∃ c > (0 : ℝ), ∀ z z' : Shtuka K n, ‖z.entry‖ ≤ r → ‖z'.entry‖ ≤ r →
    ‖z.base - z'.base‖ ≤ ‖z.entry - z'.entry‖ ^ c := by
  obtain ⟨C, p, l⟩ := Roots.exists_height_le K h
  obtain ⟨D, q, H⟩ := height_base_sub_le K n p
  obtain ⟨c, b⟩ := NormedField.exists_lt_nnnorm ℚ_[ℓ] D
  have o := nnnorm_pos.1 (q.trans b)
  have e (x : Fin n → Fin n → Roots K) (i j) : ‖x i j‖ ≤ ‖x‖ := (norm_le_pi_norm _ j).trans (norm_le_pi_norm x i)
  refine ⟨‖c‖⁻¹, by positivity, fun z z' u v => ?_⟩
  obtain ⟨⟨i, j⟩, m⟩ := Finite.exists_max fun p : Fin n × Fin n => (z.entry p.1 p.2 - z'.entry p.1 p.2).height
  grw [← e _ i j, ← Roots.norm_up ((z.entry - z'.entry) i j), ← Roots.norm_smul o, ← Roots.height_le_iff, Roots.height_smul, Roots.height_up, ← b]
  exact H z z' (fun i j => l _ ((e ..).trans u)) (fun i j => l _ ((e ..).trans v)) _ fun i j => m (i, j)

variable (K n) in
theorem nnnorm_log_base_le {C : ℝ≥0} (p : 0 < C) : ∃ D > 0, ∀ z : Shtuka K n, (∀ i j, (z.entry i j).height ≤ C) → ‖log z.base‖₊ ≤ D * ‖z.log‖₊ := by
  obtain ⟨D, q, H⟩ := height_base_sub_le K n p
  refine ⟨D, q, fun z h => ?_⟩
  choose b e using fun i j => Roots.exists_leg_eq Roots.unity_ne (Roots.up (z.entry i j))
  replace e (i j) : (z.entry i j - (torsion K (of b)).entry i j).height = ‖z.log i j‖₊ := by
    simpa [Roots.leg_unity, Roots.height, Roots.fn_unity, torsion, Shtuka.log] using (e i j).symm
  simpa using (Roots.nnnorm_log_le _).trans <| H z (torsion K (of b)) h
    (fun i j => by simpa using Roots.height_sub_le (h i j) ((e i j).trans_le ((Roots.nnnorm_log_le _).trans (h i j))))
    _ fun i j => (e i j).trans_le ((nnnorm_le_pi_nnnorm _ j).trans (nnnorm_le_pi_nnnorm z.log i))

omit [NeZero n] in
theorem norm_entry_le (i j) : ‖z.entry i j‖ ≤ ‖z.entry‖ := (norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)

variable (K n) in
theorem norm_log_base_le {r : ℝ} (h : r < 1) : ∃ C, ∀ z : Shtuka K n, ‖z.entry‖ ≤ r → ‖log z.base‖ ≤ C * ‖z.log‖ := by
  obtain ⟨C, p, l⟩ := Roots.exists_height_le K h
  obtain ⟨D, -, H⟩ := nnnorm_log_base_le K n p
  exact ⟨D, fun z b => H z fun i j => l _ ((z.norm_entry_le i j).trans b)⟩

theorem height_base_le {z : Shtuka K n} {C : Fin n → ℝ≥0} (h : ∀ i j, (z.entry i j).height ≤ C i) : z.base.height ≤ (∏ i, C i) / gauss 1 elementT ^ (n - 1) := by
  rw [le_div_iff₀' (pow_pos (a := gauss 1 elementT) Roots.height_unity_pos _)]; simpa [det_eq, Roots.height, elementT] using val_det_le (gauss 1) (M := z.mat) h

variable (K n) in
theorem exists_le_height_site {C : ℝ≥0} (p : 0 < C) : ∃ D > 0, ∀ z : Shtuka K n, (∀ i j, (z.entry i j).height ≤ C) →
    ∀ s d, (∀ j, (z.site s j).height ≤ d) → ‖s‖₊ * z.base.height ≤ D * d := by
  have q : 0 < gauss 1 elementT := Roots.height_unity_pos
  refine ⟨C ^ (n - 1) / gauss 1 elementT ^ (n - 1), by positivity, fun z h s d l => ?_⟩
  obtain ⟨k, -, e⟩ := exists_mem_eq_sup univ univ_nonempty (‖s ·‖₊)
  have := height_base_le (z := updateRow (1 : Matrix (Fin n) (Fin n) ℚ_[ℓ]) k s • z) (C := fun i => if i = k then d else C) fun i j => by
    split_ifs with e; exacts [by simpa [entry_smul, e] using l j, by simpa [entry_smul, e, site_apply, one_apply] using h i j]
  rw [base_smul, Roots.height_smul, ← cramer_transpose_apply] at this
  simp [prod_ite, filter_ne', filter_eq'] at this
  rw [Pi.nnnorm_def, e]; exact this.trans_eq (by ring)

variable (K n) in
theorem exists_le_site {r c : ℝ} (l : r < 1) (p : 0 < c) : ∃ ε > 0, ∀ z : Shtuka K n, ‖z.entry‖ ≤ r → c ≤ ‖z.base‖ →
    ∀ s, 1 ≤ ‖s‖ → ε ≤ ‖z.site s‖ := by
  obtain ⟨C, q, l⟩ := Roots.exists_height_le K l
  obtain ⟨D, q, H⟩ := exists_le_height_site K n q
  obtain ⟨b, p, B⟩ := Roots.exists_le_height ℂ_[ℓ] p
  obtain ⟨ε, e, E⟩ := Roots.exists_le_norm K (div_pos p q)
  refine ⟨ε, e, fun z u v s (o : 1 ≤ ‖s‖₊) => ?_⟩
  obtain ⟨j, m⟩ := Finite.exists_max fun j => (z.site s j).height
  refine (E _ ?_).trans (norm_le_pi_norm (z.site s) j)
  grw [div_le_iff₀' q, ← H z (fun i j => l _ ((z.norm_entry_le i j).trans u)) s _ m, ← o, B _ v, one_mul]

end Shtuka
end SteinbergForms.Leaf
