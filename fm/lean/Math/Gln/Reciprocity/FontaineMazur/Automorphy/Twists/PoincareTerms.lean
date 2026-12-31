import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.DegreeGap

noncomputable section

open NumberField Matrix MeasureTheory Filter Topology Real
open UnitaryLift (GG OddUnitaryBorelRadical UQ mG uG uX mat whittakerArgument rationalPointsToAdelic₂)
open UnitaryWhittaker (ht)
open UnitaryWhittaker.AdelicUnitaryHeight (one_le_ht)
open LocalHarmonicAnalysis.FlathNumberField (LogIdeleNorm φK)
open AutomorphicRepresentationsGL (dK)
open FontaineMazurTheory.Automorphy.Geometry
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Twists

variable {E : Type} [Field E] [NumberField E] {M r p q q₁ A : ℕ} {W : G E r → ℂ}

variable (E M r) in
def shift (q : ℕ) : G E r := outerPart M (scale E r q)

theorem scale_val (hq : q ≠ 0) : (scale E r q).val = (q : Adele E) • 1 := by
  rw [scale, dif_neg hq]
  refine Matrix.ext fun i j => ?_
  change φK E (diagonal (fun _ => (q : E)) i j) = _
  by_cases h : i = j <;> simp [h]

theorem scale_comm (q : ℕ) (y : G E r) : Commute (scale E r q) y := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [scale]
  · exact Units.ext (by simp [scale_val hq])

theorem shift_comm (q : ℕ) (y : G E r) : Commute (shift E M r q) y :=
  ext_parts M (by simp only [shift, map_mul, inner_outer, one_mul, mul_one])
    (by simpa only [shift, map_mul, outer_outer] using congrArg (outerPart M) (scale_comm q y).eq)

theorem shift_val (hq : q ≠ 0) : (shift E M r q).val = (outerOne E M * q + (1 - outerOne E M)) • 1 := by
  rw [shift, outerPart, part_val, scale_val hq, smul_smul, add_smul]

theorem isIntegral_shift (hq : q ≠ 0) : IsIntegral (shift E M r q).val := fun v i j => by
  rw [shift_val hq]
  by_cases h : i = j <;> by_cases k : Divides v M <;> simp [h, k, -Valued.toNormedField.norm_le_one_iff, norm_nat_le]

variable (E) in
theorem exists_step (hp : p.Prime) (hM : ¬p ∣ M) : ∃ ℓ ≥ log p, ∀ r c : ℕ, degree (shift E M r (p ^ c)) = r * (c * ℓ) ∧
    ∀ μ h, SlopesLE μ h → SlopesLE (μ - c * ℓ) ((shift E M r (p ^ c))⁻¹ * h) := by
  obtain ⟨z, hz⟩ := isUnits_det_units (shift E M 1 p)
  rw [shift_val hp.ne_zero, det_smul, det_one, mul_one, Fintype.card_fin, pow_one] at hz
  have eq (r c) : shift E M r (p ^ c) = GeneralLinearGroup.scalar (Fin r) (z ^ c) := by
    refine Units.ext ((shift_val (pow_ne_zero c hp.ne_zero)).trans ((smul_one_eq_diagonal _).trans
      (congrArg diagonal (funext fun _ => ?_))))
    change _ = z.val ^ c
    exact adele_ext' (by simp [hz]) fun v => by by_cases h : Divides v M <;> simp [hz, h]
  have pow (c : ℕ) : LogIdeleNorm (z.val ^ c) = c * LogIdeleNorm z.val := by
    induction c with
    | zero => simpa using logIdelicNorm_rat (K := E) one_ne_zero
    | succ c ih => rw [pow_succ, logIdeleNorm_mul₃ (z.isUnit.pow c) z.isUnit, ih]; push_cast; ring
  refine ⟨-LogIdeleNorm z.val, ?_, fun r c => ⟨?_, fun μ h le => ?_⟩⟩
  · have ne : (p : E)⁻¹ ≠ 0 := by simpa using hp.ne_zero
    have at_inv (v) : at_ v (φK E (p : E)⁻¹) = (p : v.adicCompletion E)⁻¹ := by
      rw [← RingHom.comp_apply, map_inv₀, map_natCast]
    have h := logIdelicNorm_le (N := 1) (c := (p : ℝ)⁻¹) (z.isUnit.mul (ne.isUnit.map (φK E))) one_ne_zero (fun v => ?_) ?_
    · rw [logIdeleNorm_mul₃ z.isUnit (ne.isUnit.map _), logIdelicNorm_rat ne, Nat.cast_one, one_mul, log_inv] at h
      nlinarith [one_le_fieldDegree (K := E), log_natCast_nonneg p]
    · rw [one_smul, map_mul, at_inv, norm_mul, norm_inv]
      refine mul_inv_le_one_of_le₀ (le_of_eq ?_) (norm_nonneg _)
      by_cases k : Divides v M
      · obtain ⟨a, b, e⟩ := (hp.coprime_iff_not_dvd.2 hM).cast (R := 𝓞 E)
        rw [norm_natCast_eq_one fun l => v.isPrime.one_notMem
          (e ▸ add_mem (Ideal.mul_mem_left _ a l) (Ideal.mul_mem_left _ b k))]
        simp [hz, k]
      · simp [hz, k]
    · simp [hz, Prod.norm_def, pi_norm_le_iff_of_nonneg, φK]
  · rw [eq, degree_eq_neg_logIdeleNorm_det, show (GeneralLinearGroup.scalar (Fin r) (z ^ c)).val = diagonal fun _ => z.val ^ c from rfl,
      det_diagonal, Finset.prod_const, ← pow_mul, pow]
    simp; ring
  · rw [← mul_inv_cancel_left (shift E M r (p ^ c)) h] at le
    generalize (shift E M r (p ^ c))⁻¹ * h = y at le ⊢
    rwa [eq, slopesLE_scalar_mul, Units.val_pow_eq_pow_val, pow, ← sub_neg_eq_add, ← mul_neg] at le

theorem outerDegree_eq (y : G E r) : outerDegree M y = degree (outerPart M y) := by
  have h := exp_neg_degree (outerPart M y)
  simp only [outerPart_det_fst, Prod.fst_one, Prod.snd_one, Pi.one_apply, norm_one, one_pow, Finset.prod_const_one, one_mul] at h
  rw [← neg_neg (degree _), ← log_exp (-degree _), h,
    log_finprod fun v => norm_pos_iff.2 ((isUnits_det_units _).map _).ne_zero, ← finsum_neg_distrib]
  refine finsum_congr fun v => ?_
  rw [outerPart_det]; split_ifs <;> simp

theorem degree_outerPart_unitriangular_mul {ν : G E r} (h : SymplecticTransfer.UniT ν) (y : G E r) : degree (outerPart M (ν * y)) = degree (outerPart M y) := by
  rw [map_mul, degree_mul, degree_eq_zero_of_unitriangular (ν := outerPart M ν) (unitriangular_part _ h), zero_add]

def OnCells (M : ℕ) (W : G E r → ℂ) : Prop := ∀ y, W y ≠ 0 → ∃ ν, SymplecticTransfer.UniT ν ∧ IsIntegral (outerPart M (ν * y)).val

theorem OnCells.degree_nonneg (h : OnCells M W) {y} (ne : W y ≠ 0) : 0 ≤ degree (outerPart M y) := by
  obtain ⟨ν, hν, int⟩ := h y ne
  rw [← degree_outerPart_unitriangular_mul hν, ← outer_outer, ← outerDegree_eq]
  refine finsum_nonneg fun v => ?_
  split_ifs
  exacts [le_rfl, neg_nonneg.2 (log_nonpos (norm_nonneg _) (norm_det_le_one (int v)))]

variable [IsCMField E] {b 𝒲 : UnitaryLift.AdelicOddUnitary E r → ℂ} {g k l : UnitaryLift.AdelicOddUnitary E r}

structure Decays (M A : ℕ) (b : UnitaryLift.AdelicOddUnitary E r → ℂ) : Prop where
  continuous : Continuous b
  inner : ∀ g, b (innerU M g) = b g
  whittaker : ∀ u ∈ OddUnitaryBorelRadical r (Adele E), ∀ g, b (u * g) = psi E ((1 - outerOne E M) * whittakerArgument u) * b g
  le : ∃ C, ∀ g, ‖b g‖ ≤ exp (C - A * modHt (innerU M g))

theorem le_exp_self (C : ℝ) : C ≤ exp C := by linarith [add_one_le_exp C]

theorem IsProfile.decays (h : IsProfile M A b) : Decays M A b := by
  have inner (g) : b (innerU M g) = b g := by rw [← h.outer _ (outerU M g) (isOuter_outerPart _), innerU_mul_outerU]
  refine ⟨h.continuous, inner, fun u hu g => ?_, h.decay.imp fun C hC g => ?_⟩
  · rw [← inner, map_mul, h.whittaker _ (innerU_mem hu) (isInner_innerPart _), inner, characterArg_unitaryInner]
  · obtain ⟨u, hu, le⟩ := hC (innerU M g) (isInner_innerPart _)
    rw [exp_sub, le_div_iff₀ (exp_pos _), exp_nat_mul, ← inner]
    grw [modHt_le hu, exp_logHt, le, ← le_exp_self]

theorem Decays.congr (h : Decays M A b) (e : innerU M g = innerU M k) : b g = b k := by rw [← h.inner, e, h.inner]

def Congruent (M q : ℕ) (k l : UnitaryLift.AdelicOddUnitary E r) : Prop :=
  ∀ v : Place E, ¬Divides v M → ∀ i j, ‖at_ v ((mat k - mat l) i j)‖ ≤ ‖(q : v.adicCompletion E)‖

theorem Congruent.symm (h : Congruent M q k l) : Congruent M q l k := fun v hv i j => by
  rw [← neg_sub, Matrix.neg_apply, map_neg, norm_neg]; exact h v hv i j

theorem Congruent.mul_left (h : Congruent M q k l) (int : ∀ v, ¬Divides v M → ∀ i j, ‖at_ v (mat g i j)‖ ≤ 1) :
    Congruent M q (g * k) (g * l) := fun v hv i j => by
  rw [UnitaryLift.mat_mul, UnitaryLift.mat_mul, ← mul_sub, Matrix.mul_apply, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun a _ => ?_
  grw [map_mul, norm_mul, int v hv, h v hv, one_mul]

theorem at_mat_of_outerU (e : outerU M k = outerU M l) {v : Place E} (hv : ¬Divides v M) (i j) :
    at_ v (mat k i j) = at_ v (mat l i j) := by
  simpa only [mat, val_outerU, outerPart_entry, if_neg hv] using congrArg (fun g => at_ v (mat g i j)) e

theorem Congruent.of_outerU (h : Congruent M q k l) (e : outerU M g = outerU M k) : Congruent M q g l := fun v hv i j => by
  simpa only [Matrix.sub_apply, map_sub, at_mat_of_outerU e hv] using h v hv i j

theorem InLevel.of_outerU (h : InLevel M q₁ q k) (e : outerU M l = outerU M k) : InLevel M q₁ q l := by
  constructor <;> intro v hv <;> simp only [at_mat_of_outerU e hv]
  exacts [h.1 v hv, h.2 v hv, h.3 v hv, h.4 v hv]

theorem InLevel.mul_inner (h : InLevel M q₁ q k) (x) : InLevel M q₁ q (k * innerU M x) := h.of_outerU (by simp)

private theorem norm_le_of_sub {F : Type} [NormedField F] [IsUltrametricDist F] {x y : F} {c : ℝ} (h : ‖x - y‖ ≤ c) (k : ‖y‖ ≤ c) :
    ‖x‖ ≤ c := by
  simpa using (IsUltrametricDist.norm_add_le_max (x - y) y).trans (max_le h k)

theorem InLevel.of_congruent (h : InLevel M q₁ q k) (d : q₁ ∣ q) (c : Congruent M q l k) : InLevel M q₁ q l := by
  simp only [Congruent, Matrix.sub_apply, map_sub] at c
  refine ⟨fun v hv i j => norm_le_of_sub ((c v hv i j).trans (norm_nat_le v q)) (h.1 v hv i j),
    fun v hv j => norm_le_of_sub (c v hv ..) (h.2 v hv j), fun v hv j => norm_le_of_sub (c v hv ..) (h.3 v hv j),
    fun v hv => norm_le_of_sub ?_ (h.4 v hv)⟩
  obtain ⟨e, rfl⟩ := d
  grw [sub_sub_sub_cancel_right, c v hv, Nat.cast_mul, norm_mul, norm_nat_le v e, mul_one]

theorem inLevel_central (z : unitary (Adele E)) :
    InLevel M q₁ q (central r z) ↔ ∀ v, ¬Divides v M → ‖at_ v z.1 - 1‖ ≤ ‖(q₁ : v.adicCompletion E)‖ := by
  refine ⟨fun h => middle_central (r := r) z ▸ h.middle, fun h => ⟨fun v hv i j => ?_, by simp [mat_central],
    by simp [mat_central], by rwa [← middle_central (r := r) z] at h⟩⟩
  rw [mat_central, smul_one_eq_diagonal, diagonal_apply]; split_ifs
  exacts [norm_le_of_sub ((h v hv).trans (norm_nat_le ..)) norm_one.le, by simp]

namespace IsExtension

theorem isWhittakerU (h : IsExtension M q₁ q b W 𝒲) : IsWhittakerU 𝒲 := h.whittaker

theorem apply (h : IsExtension M q₁ q b W 𝒲) {u} (hu : u ∈ OddUnitaryBorelRadical r (Adele E)) (y) (hk : InLevel M q₁ q k) :
    𝒲 (u * mG y * k) = psi E (whittakerArgument u) * (b (mG y * k) * W (scale E r q * y)) := by
  rw [mul_assoc, h.whittaker u hu, h.eq y k hk]

theorem support_inner (h : IsExtension M q₁ q b W 𝒲) {x} (ne : 𝒲 (g * innerU M x) ≠ 0) :
    ∃ u ∈ OddUnitaryBorelRadical r (Adele E), ∃ y k, InLevel M q₁ q k ∧ g = u * mG y * k := by
  obtain ⟨u, hu, y, k, hk, e⟩ := h.support _ ne
  exact ⟨u, hu, y, _, hk.mul_inner x⁻¹, by rw [← mul_assoc, ← e, map_inv, mul_inv_cancel_right]⟩

theorem continuous_inner (h : IsExtension M q₁ q b W 𝒲) (hb : Continuous b) (g) : Continuous fun x => 𝒲 (g * innerU M x) := by
  by_cases zero : ∀ x, 𝒲 (g * innerU M x) = 0
  · simp only [zero, continuous_const]
  obtain ⟨u, hu, y, k, hk, rfl⟩ := h.support_inner (not_forall.1 zero).choose_spec
  simp only [mul_assoc _ k, h.apply hu y (hk.mul_inner _)]
  fun_prop

theorem level (h : IsExtension M q₁ q b W 𝒲) (hb : Decays M A b) (d : q₁ ∣ q) (c : Congruent M q l 1)
    (c' : Congruent M q l⁻¹ 1) (g) : 𝒲 (g * outerU M l) = 𝒲 g := by
  have key {g l} (c : Congruent M q l 1) (ne : 𝒲 g ≠ 0) : 𝒲 (g * outerU M l) = 𝒲 g := by
    obtain ⟨u, hu, y, k, hk, rfl⟩ := h.support _ ne
    have := (c.of_outerU (outerU_outerU l)).mul_left hk.integral
    rw [mul_one] at this
    rw [mul_assoc _ k, h.apply hu y (hk.of_congruent d this), h.apply hu y hk, hb.congr (k := mG y * k) (by simp)]
  by_cases ne : 𝒲 (g * outerU M l) = 0
  · by_contra k; exact k (key c fun e => k (ne.trans e.symm))
  · simpa using (key c' ne).symm

theorem tsum_central (h : IsExtension M q₁ q b W 𝒲) (y : G E r) :
    ∑' ε : unitary E, 𝒲 (rationalPointsToAdelic₂ (central r ε) * mG y) = centralSum M q₁ b (mG y) * W (scale E r q * y) := by
  rw [centralSum, ← tsum_mul_right]
  refine tsum_congr fun ε => ?_
  obtain ⟨z, -, e⟩ := exists_rationalPoint_central (r := r) ε
  rw [e]
  split_ifs with hz <;> rw [inLevel_central] at hz
  · rw [(central_comm z _).eq, h.eq _ _ ((inLevel_central z).2 hz)]
  rw [zero_mul]
  by_contra ne
  obtain ⟨u, hu, x, k, hk, eq⟩ := h.support _ ne
  have : middle k = z.1 := by
    rw [← middle_leviElement_mul k x, ← middle_mul_central (inv_mem hu) z, ← middle_mul_leviElement (u⁻¹ * _) y, mul_assoc, eq]
    congr 1; group
  exact hz (this ▸ hk.middle)

end IsExtension

theorem Decays.exists_term_le (hb : Decays M A b) (hE : UnitaryLift.Unr E) {κ l c : ℕ} (hA : κ + l * c ≤ A) :
    ∃ C, ∀ {q₁ q W 𝒲}, IsExtension M q₁ q b W 𝒲 → q ≠ 0 → OnCells M W → ∀ {η L : ℝ},
      (∀ y, W y ≠ 0 → ‖W y‖ ≤ exp (η - (κ + l) * degree (outerPart M y))) → ∀ g,
      (∀ u ∈ OddUnitaryBorelRadical r (Adele E), ∀ z k, g = u * mG z * k → l * L ≤ l * (degree z + degree (shift E M r q) + c * (logHt k + 1))) →
      ‖𝒲 g‖ ≤ exp (C + η + κ * degree (shift E M r q) - l * L - κ * modHt g) := by
  obtain ⟨B, hB⟩ := hb.le
  obtain ⟨I, hI⟩ := exists_logHt_innerU_le E M r
  refine ⟨B + A * (I + 1 + logHt (1 : UnitaryLift.AdelicOddUnitary E r)) + 2 * κ * logHt (1 : UnitaryLift.AdelicOddUnitary E r) + l * c,
    fun {q₁ q W 𝒲} h hq cells η L bound g gap => ?_⟩
  by_cases ne : 𝒲 g = 0
  · rw [ne, norm_zero]; positivity
  obtain ⟨u, hu, y, k, hk, e⟩ := h.support _ ne
  have val := e ▸ h.apply hu y hk
  replace ne := right_ne_zero_of_mul (right_ne_zero_of_mul (val ▸ ne))
  obtain ⟨ν, hν, int⟩ := cells _ ne
  obtain ⟨w, hw, lt⟩ := exists_modHt (innerU M (mG y * k))
  obtain ⟨k', hk'⟩ : ∃ k', k' = innerU M (w * innerU M (mG y * k)) * outerU M k := ⟨_, rfl⟩
  have mem := mul_mem (mul_mem hu (innerU_mem (M := M) (inv_mem hw))) (outerU_mem (M := M) (inv_mem (UnitaryLift.oddLevi_mem_NG_iff.2 hν)))
  have dec : g = u * innerU M w⁻¹ * outerU M (mG ν)⁻¹ * mG (outerPart M (ν * y)) * k' := by
    rw [e, hk', ← unitaryOuter_leviElement, UnitaryLift.oddLevi_mul]
    generalize mG ν = a, mG y = z
    refine eq_of_unitaryInner_eq_of_unitaryOuter_eq M ?_ ?_ <;>
      simp only [map_mul, map_inv, innerU_innerU, innerU_outerU, outerU_innerU, outerU_outerU] <;> group
  have split : outerPart M (ν * y) = (shift E M r q)⁻¹ * outerPart M (ν * (scale E r q * y)) := by
    rw [← (scale_comm q ν).left_comm, map_mul _ (scale E r q), shift, inv_mul_cancel_left]
  have h1 := gap _ mem _ _ dec
  rw [split, degree_mul, degree_inv, degree_outerPart_unitriangular_mul hν] at h1
  have h2 : modHt g ≤ (logHt (1 : UnitaryLift.AdelicOddUnitary E r) + degree (shift E M r q)) +
      (logHt (1 : UnitaryLift.AdelicOddUnitary E r) + degree (outerPart M (scale E r q * y))) + logHt k' := by
    rw [dec]
    grw [modHt_mul_le, modHt_unipotent_mul mem, modHt_le_logHt, split, UnitaryLift.oddLevi_mul, logHt_mul_le, UnitaryLift.oddLevi_inv, logHt_inv hE,
      logHeight_leviElement_outerPart_le int, degree_outerPart_unitriangular_mul hν]
    gcongr ?_ + _ + _
    exact logHeight_leviElement_outerPart_le (isIntegral_shift hq)
  have h3 : logHt k' ≤ I + (modHt (innerU M (mG y * k)) + 1) + logHt (1 : UnitaryLift.AdelicOddUnitary E r) := by
    grw [hk', logHt_mul_le, hI, lt, logHt_outerU_le_of_integral hk.integral]
  have hA' : (κ + l * c : ℝ) ≤ A := mod_cast hA
  grw [val, norm_mul, norm_mul, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK.nrm, one_mul, hB, bound _ ne, ← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left h2 κ.cast_nonneg, mul_le_mul_of_nonneg_left h3 A.cast_nonneg,
    mul_le_mul_of_nonneg_right hA' (logHt_nonneg k')]

theorem Decays.exists_norm_le (hb : Decays M A b) (hE : UnitaryLift.Unr E) {κ : ℕ} (hA : κ ≤ A) :
    ∃ C, ∀ {q₁ q W 𝒲}, IsExtension M q₁ q b W 𝒲 → q ≠ 0 → OnCells M W → ∀ {η : ℝ},
      (∀ y, W y ≠ 0 → ‖W y‖ ≤ exp (η - κ * degree (outerPart M y))) → ∀ g,
      ‖𝒲 g‖ ≤ exp (C + η + κ * degree (shift E M r q) - κ * modHt g) := by
  obtain ⟨C, hC⟩ := hb.exists_term_le hE (l := 0) (c := 0) (κ := κ) hA
  simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero] at hC
  exact ⟨C, fun h hq cells _ le g => hC h hq cells (L := 0) le g fun _ _ _ _ _ => le_rfl⟩

end FontaineMazurTheory.Automorphy.Twists
