import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.IncidenceFunctions
import Gln.GaussianModel.SteinbergForms.FilledFibre.BumpFunctions.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Basic

noncomputable section

namespace SteinbergForms.Cover.Points

open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf Filter Topology
open Leaf.Roots (log unity fn)
open Filling.Divisor (std)
open scoped NNReal MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} {J : Finset ℕ} {j K : ℕ} {y : Roots ℂ_[ℓ]} {z : Pt n} {t : ℝ}

theorem exists_entry_le (a : Matrix (Fin n) (Fin n) ℚ_[ℓ]) {r : ℝ} (h : r < 1) : ∃ R < 1, ∀ z : Pt n, ‖z.entry‖ ≤ r → ‖(a • z).entry‖ ≤ R := by
  obtain ⟨c, _, b⟩ := exists_leg_le one_pos 1 h
  obtain ⟨d, e⟩ := NormedField.exists_lt_norm ℚ_[ℓ] ‖fun i k => a i k * c‖
  refine ⟨_, (d • unity : Roots ℂ_[ℓ]).norm_lt_one, fun z l => ?_⟩
  simp only [pi_norm_le_iff_of_nonneg (norm_nonneg _), Shtuka.entry_smul, Shtuka.site_apply]
  refine fun i j => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ => ?_
  rw [← Roots.norm_up, map_smul]
  refine (smul_mono (b _ unity (by simp) ((Roots.norm_up _).trans_le (((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ k)).trans l))).1 _).trans ?_
  rw [smul_smul, smul_le_smul Roots.unity_ne]
  exact ((norm_le_pi_norm _ k).trans (norm_le_pi_norm (fun i k => a i k * c) i)).trans e.le

def step (j : ℕ) [NeZero n] (i : Fin n) : ℚ_[ℓ] := if i = 0 then (ℓ : ℚ_[ℓ])⁻¹ ^ j else 1

def edge (j : ℕ) (y : Roots ℂ_[ℓ]) : ℝ≥0 := max ‖(unity : Roots ℂ_[ℓ])‖₊ ‖(ℓ : ℚ_[ℓ])⁻¹ ^ j • y‖₊

def HasKind (j : ℕ) (y : Roots ℂ_[ℓ]) : Prop := log y ≠ 0 ∧ |Real.logb ℓ y.size - j| ≤ 2 / 3

theorem HasKind.size (h : HasKind j y) : y.size ∈ Set.Ioc ((ℓ : ℝ) ^ j / ℓ) (ℓ ^ j * ℓ) := by
  have p := Roots.size_pos (Roots.ne_of_log h.1)
  rw [Set.mem_Ioc, ← Real.rpow_natCast, ← Real.rpow_sub_one (by simp), ← Real.rpow_add_one (by simp), ← Real.lt_logb_iff_rpow_lt ell_gt p, ← Real.logb_le_iff_le_rpow ell_gt p]
  constructor <;> linarith [abs_le.1 h.2]

theorem HasKind.blur (h : HasKind j y) : y.blur < pw (ℓ : ℝ)⁻¹ :=
  powNeg_lt_powNeg_iff.2 (lt_min ell_inv_lt (lt_of_le_of_lt (by grw [← one_le_pow₀ ell_gt.le, one_div]) h.size.1))

def radius : ℝ := ‖(ℓ : ℚ_[ℓ])⁻¹ • (unity : Roots ℂ_[ℓ])‖ ^ (4 : ℝ)⁻¹

theorem radius_lt : radius < 1 := Real.rpow_lt_one (norm_nonneg _) (Roots.norm_lt_one _) (by simp)

theorem exists_circle (j y) : ∃ c : Cl, ∀ x : Roots Cl, (‖x‖₊ ^ 2 ≤ edge j y → ‖c * (x 1 - 1) ^ 2‖₊ < 1) ∧ (‖c * (x 1 - 1) ^ 2‖₊ ≤ 1 → ‖x‖₊ ^ 4 ≤ edge j y) := by
  have a : pw 1 ^ 2 ≤ edge j y := le_max_of_le_left <| by
    rw [Roots.nnnorm_eq Roots.unity_ne, negPower_pow, negPower_le_negPower, div_le_iff₀ (sub_pos.2 ell_gt)]; simp; linarith [show (2 : ℝ) ≤ ℓ from mod_cast ell_prime.two_le]
  obtain ⟨v, e⟩ := exists_pw_eq ((pow_pos (negPower_pos 1) 2).trans_le a)
  have : 0 < v := powNeg_lt_one_iff.1 (e.trans_lt (max_lt (Roots.norm_lt_one _) (Roots.norm_lt_one _)))
  obtain ⟨q, lo, hi⟩ := exists_rat_btwn (half_lt_self this)
  refine ⟨(scalar q)⁻¹, fun x => ?_⟩
  have m : max ‖x 1 - 1‖₊ (pw 1) = max ‖x‖₊ (pw 1) := NNReal.eq (by simpa [negPower_one] using x.max_norm)
  replace m := congr($m ^ 2)
  simp only [(pow_left_mono (M := ℝ≥0) 2).map_max] at m
  replace hi := powNeg_lt_powNeg_iff.2 hi
  rw [nnnorm_mul, nnnorm_inv, nnnorm_scalar, nnnorm_pow, inv_mul_lt_one₀ (negPower_pos _), inv_mul_le_one₀ (negPower_pos _)]
  refine ⟨fun h => by order, fun h => ?_⟩
  grw [pow_mul _ 2 2, show ‖x‖₊ ^ 2 ≤ pw q by order, ← e, negPower_pow, negPower_le_negPower]; push_cast; linarith

variable [NeZero n]

def Placed (J : Finset ℕ) (z : Pt n) : Prop := ∀ j ∈ J, z ∈ Shtuka.tube Cl n j ∧ ∀ i l, ‖step j i • z.entry i l‖₊ ^ 2 ≤ edge j z.base

theorem entry_le_radius (h : HasKind j y) (l : ∀ i l, ‖step j i • z.entry i l‖₊ ^ 4 ≤ edge j y) : ‖z.entry‖ ≤ radius := by
  simp only [pi_norm_le_iff_of_nonempty]
  refine fun i k => (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (norm_nonneg _) four_pos).2 (le_trans ?_ ((NNReal.coe_le_coe.2 (l i k)).trans ?_))
  · have : 1 ≤ ‖step j i‖ := by unfold step; split <;> simp [one_le_pow₀ ell_gt.le]
    push_cast
    grw [Real.rpow_ofNat, Roots.norm_smul (norm_pos_iff.1 (one_pos.trans_le this)), ← Real.self_le_rpow_of_le_one (norm_nonneg _) (Roots.norm_lt_one _).le (inv_le_one_of_one_le₀ this)]
  rw [edge, NNReal.coe_max]
  exact max_le (norm_anti (by simp) (by simp [Roots.size_smul, ell_inv_lt.le]))
    (norm_anti (by simp) (by simp [Roots.size_smul]; grw [← h.size.1]; simp [div_eq_mul_inv]))

variable (n J K) in
def poles : Filling.Divisor n := std n ![K * ∑ j ∈ J, (ℓ : ℝ) ^ j, K * J.card]

theorem abs_coord (k i) : (Filling.Wall.coord k i).abs z = coords z k i := (coords_wall ..).symm

theorem bound_smul (D : Filling.Divisor n) (k : ℕ) : ((k : ℝ) • D).bound (k * t) z = D.bound t z ^ k := by
  rw [Filling.Divisor.bound, map_smul, smul_eq_mul, ← mul_sub, mul_comm, Real.rpow_mul_natCast (by simp)]; rfl

theorem bound_poles (p : ∀ k, 0 < coords z k 0) : (poles n J K).bound t z = (pw t / (∏ j ∈ J, coords z 0 0 ^ ℓ ^ j * coords z 1 0) ^ K : ℝ≥0) := by
  choose v e using fun k => exists_pw_eq (p k)
  have E (v) : (pw v : ℝ) = (ℓ : ℝ) ^ (-v) := by simp [pw, Real.rpow_neg, Real.inv_rpow]
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const]
  simp only [Filling.Divisor.bound, poles, Filling.Divisor.std_apply, Filling.Wall.ord, map_sum, Finsupp.linearCombination_single, abs_coord, ← e, negPower_pow,
    div_eq_mul_inv, ← negPower_neg, ← pw_add, E, Real.logb_rpow ell_gt_zero ell_gt.ne']
  congr 1; simp; ring

theorem incidence_le_one (o : log z.base ≠ 0) (j) : ‖z.incidence j‖₊ ≤ 1 := (incidence_iff o j (Roots.blur_le_one _)).2 <|
  IsUltrametricDist.nnnorm_sum_le_of_forall_le fun i _ => by simpa using mul_le_one' (pow_le_one' (z.nnnorm_period_le i) _) ((Shtuka.isDual_kernel o).le i)

theorem exists_piece (o : log y ≠ 0) (s : SL(n, ℚ_[ℓ])) : ∃ Y : Set (Pt n), Affinoid Y ∧ (∀ z ∈ Y, ‖z.base‖ = ‖y‖) ∧
    ∃ ρ > 0, ∀ z : Pt n, dist z.base y < ρ → ‖z.base‖ = ‖y‖ ∧ (‖(s⁻¹ • z).entry‖ ≤ radius → z ∈ Y) := by
  obtain ⟨ε, p, e⟩ := Metric.eventually_nhds_iff.1 (eventually_leg one_pos 1 (nnnorm_pos.2 o))
  obtain ⟨q, -, l⟩ := exists_negPower_between (lt_min (Real.toNNReal_pos.2 p) (nnnorm_pos.2 (Roots.ne_of_log o)))
  rw [lt_min_iff] at l
  obtain ⟨R, R1, r⟩ := exists_entry_le s.1 radius_lt
  obtain ⟨Y, a, b, c⟩ := exists_over (Y := {z : Pt n | ‖z.base - y‖₊ ≤ pw q ∧ ‖(s⁻¹ • z).entry‖ ≤ radius}) ⟨R, R1, _, norm_pos_iff.2 o, fun z m =>
    ⟨smul_inv_smul s z ▸ r _ m.2, (norm_eq_of_lt (by
      simpa using NNReal.coe_lt_coe.2 ((Roots.leg_unity _).ge.trans_lt (e ((dist_zero_right _).trans_lt (Real.lt_toNNReal_iff_coe_lt.1 (m.1.trans_lt l.1))) unity (by simp))))).ge⟩⟩
    fun _ => And.left
  exact ⟨Y, a, fun z m => norm_eq_of_lt ((c z m).trans_lt l.2), pw q, negPower_pos q, fun z d =>
    have d := dist_eq_norm z.base y ▸ d; ⟨norm_eq_of_lt (d.trans l.2), fun h => b ⟨d.le, h⟩⟩⟩

theorem edge_congr {x : Roots ℂ_[ℓ]} (h : ‖x‖ = ‖y‖) (j) : edge j x = edge j y := congrArg (max _) (NNReal.eq ((smul_mono h.le _).antisymm (smul_mono h.ge _)))

theorem analytic_smul (Y) (a : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (i l c) : (fun z : Pt n => (a • z).entry i l c) ∈ analytic Y := by
  simpa [Shtuka.entry_smul, Shtuka.site_apply, Finset.prod_fn] using (analytic Y).prod_mem (t := .univ) fun k _ => analytic_entry k l (a i k * c)

theorem mem_tube_iff : z ∈ Shtuka.tube Cl n j ↔ HasKind j z.base ∧ pw (ℓ : ℝ)⁻¹ ≤ ‖z.incidence j‖₊ := by
  simp [Shtuka.tube, HasKind, and_assoc, ← NNReal.coe_le_coe, pw]

theorem site_pow_le {N} (o : N ≠ 0) (v) : ‖z.site v‖ ^ N ≤ max ‖(unity : Roots ℂ_[ℓ])‖ ‖(ℓ : ℚ_[ℓ])⁻¹ ^ j • z.base‖ ↔ ∀ l, ‖z.site v l‖₊ ^ N ≤ edge j z.base := by
  refine (NNReal.coe_le_coe (r₁ := ‖z.site v‖₊ ^ N) (r₂ := edge j z.base)).trans ?_
  simp [Pi.nnnorm_def, Finset.apply_sup_eq_sup_comp_of_linearOrder _ (pow_left_mono (M := ℝ≥0) N) (zero_pow o)]

omit [NeZero n] in
@[simp] theorem site_single (i c l) : z.site (Pi.single i c) l = c • z.entry i l := by simp [Shtuka.site_apply, Pi.single_apply]

theorem exists_bump (big : (10 * n) ^ 6 ≤ ℓ) (ne : J.Nonempty) {y : Roots Cl} (kind : ∀ j ∈ J, HasKind j (Roots.up y)) (s : SL(n, ℚ_[ℓ])) (K0 : K ≠ 0)
    {ξ : Pt n → Cl} (ξa : ∀ Y, Analytic Y ξ) (ξ1 : ∀ z, ‖ξ z‖₊ ≤ 1) {δ : ℝ} (δ0 : 0 < δ) : ∃ k : ℕ, 0 < k ∧ ∃ f : (Fin 2 → Fin n) → Pt n → Cl,
    (∀ p, Filling.IsBump (⊥ : Subgroup (Unit × _)) y ((k : ℝ) • poles n J K) (k * (K / ℓ)) ∅ (f p) ∧
      (∀ z ∈ (f p).support, ‖z.base‖ = ‖Roots.up y‖ ∧ log z.base ≠ 0 ∧ ‖(s⁻¹ • z).entry‖ ≤ radius) ∧
      ∀ z, ∀ t ≤ (K / ℓ : ℝ), (Placed J (s⁻¹ • z) → ‖ξ z‖₊ ≤ pw t) → ‖f p z‖ ≤ (poles n J K).bound t z ^ k) ∧
    ∃ ρ > 0, ∀ z t, dist z.base (Roots.up y) < ρ → Placed J (s⁻¹ • z) → 2⁻¹ ≤ ∏ k, coords z k 0 → pw t ≤ (∏ j ∈ J, ‖z.incidence j‖₊) ^ K * ‖ξ z‖₊ →
      ∃ p, (poles n J K).bound (t + δ) z ^ k ≤ ‖f p z‖ := by
  obtain ⟨j₀, m₀⟩ := ne
  obtain ⟨Y, aff, nm, ρ, ρ0, mem⟩ := exists_piece (kind _ m₀).1 s
  obtain ⟨η, η0, ch⟩ := exists_charts aff.bounded
  have ev {t : ℝ} (p : 0 < t) := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (powNeg_lt_one_iff.2 p)).eventually_lt_const (u := η * 2⁻¹) (by positivity)
  obtain ⟨k, k0, k₁, k₂⟩ := ((eventually_gt_atTop 0).and ((ev δ0).and (ev (t := K) (by positivity)))).exists
  have E : ‖scalar K ^ k‖₊ = pw K ^ k := by simp
  have E0 := E ▸ pow_pos (negPower_pos K) k
  obtain ⟨v, F, cover, ch⟩ := ch _ E0
  choose c circle using fun j => exists_circle j (Roots.up y)
  let u (i : J × Fin n × Fin n) (z : Pt n) := c i.1 * ((step i.1 i.2.1 • (s⁻¹ • z).entry i.2.1 i.2.2) 1 - 1) ^ 2
  let Φ (p) := ((∏ j ∈ J, F p j) ^ K * ξ) ^ k * v p
  let S (p) := {z ∈ {z ∈ Y | ‖scalar K ^ k‖₊ ≤ ‖v p z‖₊} | ∀ i, ‖u i z‖₊ ≤ 1}
  let ι (p j z) := ‖F p j z‖₊ * (coords z 0 0 ^ ℓ ^ j * coords z 1 0)
  have rad {z} (h : ∀ i, ‖u i z‖₊ ≤ 1) : ‖(s⁻¹ • z).entry‖ ≤ radius := entry_le_radius (kind _ m₀) fun i l => (circle ..).2 (h (⟨_, m₀⟩, i, l))
  have C {p z} (m : z ∈ S p) := (ch p).2.2 z m.1.1 m.1.2
  have kz {z} (m : z ∈ Y) {j} (i : j ∈ J) : HasKind j z.base := ⟨aff.bounded.log_ne m, by rw [Roots.size, nm z m]; exact (kind j i).2⟩
  have val {p z} (m : z ∈ S p) : ∃ B > 0, ‖Φ p z‖ = (((∏ j ∈ J, ι p j z) ^ K * ‖ξ z‖₊) ^ k * ‖v p z‖₊ / B : ℝ≥0) ∧ ∀ t, (poles n J K).bound t z ^ k = (pw t ^ k / B : ℝ≥0) := by
    have P (k) := E0.trans_le ((C m).2.1 k)
    have : 0 < ∏ j ∈ J, coords z 0 0 ^ ℓ ^ j * coords z 1 0 := Finset.prod_pos fun _ _ => mul_pos (pow_pos (P 0) _) (P 1)
    refine ⟨_, pow_pos (pow_pos this K) k, congrArg NNReal.toReal (a₁ := ‖Φ p z‖₊) ?_, fun t => by rw [bound_poles P, ← NNReal.coe_pow, div_pow]⟩
    rw [Finset.prod_mul_distrib, eq_div_iff (by positivity)]; simp [Φ]; ring
  have cases {p z} (m : z ∈ S p) : Placed J (s⁻¹ • z) ∨ ∃ j ∈ J, ι p j z ≤ pw (ℓ : ℝ)⁻¹ := or_iff_not_imp_right.2 fun h j i => by
    have T := (Shtuka.sl_smul_mem_tube s⁻¹ j).2 (mem_tube_iff.2 ⟨kz m.1.1 i, le_of_not_ge fun l => h ⟨j, i, ((C m).2.2 j _ (kz m.1.1 i).blur.le).2 l⟩⟩)
    exact ⟨T, fun a => by simpa only [site_single] using (site_pow_le two_ne_zero _).1 (Shtuka.mem_lattice big T ((site_pow_le four_ne_zero (Pi.single a (step j a))).2 fun l => by
      rw [site_single, base_sl_smul, edge_congr (nm z m.1.1)]; exact (circle ..).2 (m.2 (⟨j, i⟩, a, l))))⟩
  have inside {z : Pt n} (e : ‖z.base‖ = ‖Roots.up y‖) (h : Placed J (s⁻¹ • z)) (i) : ‖u i z‖₊ < 1 := (circle ..).1 (by simpa [edge_congr e] using (h _ i.1.2).2 _ _)
  have upper {p z t} (m : z ∈ S p) (l : t ≤ (K / ℓ : ℝ)) (h : Placed J (s⁻¹ • z) → ‖ξ z‖₊ ≤ pw t ∨ ‖v p z‖₊ ≤ pw K ^ k) : ‖Φ p z‖ ≤ (poles n J K).bound t z ^ k := by
    obtain ⟨B, _, a, b⟩ := val m
    have one (j) : ι p j z ≤ 1 := ((C m).2.2 j 1 (Roots.blur_le_one _)).2 (incidence_le_one (aff.bounded.log_ne m.1.1) j)
    rw [a, b, NNReal.coe_le_coe]; gcongr ?_ / _
    obtain P | ⟨j, i, e⟩ := cases m
    · grw [Finset.prod_le_one fun j _ => one j, one_pow, one_mul]
      obtain h | h := h P
      exacts [by grw [h, (C m).1, mul_one], by grw [ξ1, h, one_pow, one_mul, l, div_le_self K.cast_nonneg ell_gt.le]]
    grw [Finset.prod_le_prod_of_subset_of_le_one (Finset.singleton_subset_iff.2 i) fun j _ _ => one j, Finset.prod_singleton, e, ξ1, (C m).1, mul_one, mul_one,
      negPower_pow _ K, inv_mul_eq_div, l]
  have B0 (D : Filling.Divisor n) (t z) : 0 ≤ D.bound t z := Real.rpow_nonneg (by simp) _
  have up (p z t) (l : t ≤ (K / ℓ : ℝ)) (h : Placed J (s⁻¹ • z) → ‖ξ z‖₊ ≤ pw t) : ‖(S p).indicator (Φ p) z‖ ≤ (poles n J K).bound t z ^ k := by
    rw [norm_indicator_eq_indicator_norm]; exact Set.indicator_apply_le' (upper · l (.inl ∘ h)) fun _ => pow_nonneg (B0 ..) _
  refine ⟨k, k0, fun p => (S p).indicator (Φ p), fun p => ?_, ρ, ρ0, fun z t d P co l => ?_⟩
  · have sub : ((S p).indicator (Φ p)).support ⊆ S p := Set.support_indicator_subset
    obtain ⟨st, an⟩ := exists_cut (u := u) (F := Φ p) (B := ((k : ℝ) • poles n J K).bound (k * (K / ℓ))) (U := {z | dist z.base (Roots.up y) < ρ}) aff (nnnorm_pos.1 E0)
      (fun i Y => (analytic Y).smul_mem (pow_mem (sub_mem (analytic_smul Y s⁻¹.1 _ _ _) (one_mem _)) 2) (c i.1)) (ch p).1
      ((analytic _).mul_mem (pow_mem (mul_mem (pow_mem (prod_mem fun j _ => (ch p).2.1 j) _) (ξa _)) _) ((ch p).1.imp fun _ h => h.subset (Set.sep_subset ..)))
      (B0 _ _) (fun z m h => (mem z m).2 (rad h)) fun z m h => bound_smul (poles n J K) k ▸
        upper m le_rfl fun P => .inr (E ▸ h.resolve_right fun ⟨i, l⟩ => l.not_gt (inside (nm z m.1.1) P i))
    refine ⟨⟨st, aff.bounded.subset fun z m => (sub m).1.1, fun l i => ⟨_, E0, fun z m => ?_⟩,
      fun z => by simpa only [← bound_smul, mul_zero] using up p z 0 (by positivity) (by simp [ξ1]), ⟨_, Metric.ball_mem_nhds _ ρ0, an⟩, by simp⟩,
      fun z m => ⟨nm z (sub m).1.1, aff.bounded.log_ne (sub m).1.1, rad (sub m).2⟩, up p⟩
    rw [poles, Filling.Divisor.std_apply] at i
    obtain ⟨k, -, i⟩ := Finsupp.mem_support_finsetSum _ (Finsupp.support_smul i)
    rw [((Finsupp.mem_support_single ..).1 i).1, abs_coord]; exact (C (sub m)).2.1 k
  have U (i) := (inside (mem z d).1 P i).le
  obtain ⟨p, w⟩ := cover z ((mem z d).2 (rad U))
  replace w := (le_max_iff.1 ((mul_le_mul_right co η).trans w)).resolve_left (E ▸ k₂.not_ge)
  have m : z ∈ S p := ⟨⟨(mem z d).2 (rad U), E ▸ k₂.le.trans w⟩, U⟩
  obtain ⟨B, _, a, b⟩ := val m
  refine ⟨p, ?_⟩
  beta_reduce
  grw [Set.indicator_of_mem m, a, b, NNReal.coe_le_coe, pw_add, mul_pow, l, k₁, w]
  gcongr with j i
  exact (le_max_iff.1 (((C m).2.2 j _ (le_max_left ..)).1 (le_max_right ..))).resolve_left
    ((kz m.1.1 i).blur.trans_le (by simpa using (mem_tube_iff.1 (P j i).1).2)).not_ge

end SteinbergForms.Cover.Points
