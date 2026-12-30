import Gln.Reciprocity.FontaineMazur.Heights.MemberHeightPrice
import Gln.Reciprocity.FontaineMazur.Heights.FourPoints

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

open CenteredFamily ParabolicBundle HeightUpperBound

section Member
variable {I : 𝓞 F} (sq : (I : F) ^ 2 = -1) {m K : ℕ} {r : ℝ≥0} {n lo hi e R α β : ℝ} {a : ℝ → ℕ}
  {x : Fin 4 → CenteredFamily X (Box (sides m K))}

theorem sum_sides_mem (m K : ℕ) :
    (K + 1) * m ≤ ∑ l, (sides m K l : ℝ) ∧ ∑ l, (sides m K l : ℝ) ≤ (K + 1) * (m + K) := by
  have le (l) : side K l ≤ K := (Nat.log_mono_right ((K.choose_le_two_pow l).trans
    (Nat.pow_le_pow_left (by norm_num) K))).trans (Nat.log_pow (by norm_num) K).le
  norm_cast
  exact ⟨by simpa using sum_le_sum (s := univ) fun (l : Fin (K + 1)) _ => show m ≤ sides m K l from Nat.le_add_right ..,
    by simpa using sum_le_sum (s := univ) fun (l : Fin (K + 1)) _ => show sides m K l ≤ m + K from Nat.add_le_add_left (le l) m⟩

variable (hK : 0 < K) (he : 24 * √(K + 1) ≤ e) (hR : 6 * ‖(1 : CenteredFamily X (Box (sides m K)))‖ + e ≤ R)
  (h : IsFibreHeightConstantsPrice α β) (pos : 0 < r) (low : 0 < lo) (ha : IsCount n lo hi a)
  (fits : ∀ γ : DigitProfile, γ.IsSupportedIn (⌊n⌋₊ + K) lo hi → Fits m γ) (bounded : ∀ v, LeAlong id (x v) 1 (e / 8))
include hK he hR h pos low ha fits bounded

theorem forward_member (le : 2 * r ≤ hi)
    (absorbs : ∀ v, Absorbs (flag K (digits a) 1) (fun d => jets K v *ᵥ Box.val d) (x v))
    (mass : ∑ v, ⟪x v, 1⟫ ≤ 2 * (K + 1) * logMass (digits a) +
      (2 * ∑ l, (sides m K l : ℝ) + K * (K + 1) / 6) * Real.log 2 + e * R) :
    price α β x (fibre (fourthRoots sq) (r * K) x 0) ≤
      α * (K + 1) * (m * Real.log 2 - logMass (digits a)) / 6 + (α + β) * (m + 22 * K * (K + 1) + 38 * (e * R)) ∧
    Doubles 4 (2 * K * (K + 1) * lo / r + 26 * (e * R))
      (boxPoint X (fun l => forward r K lo a l.1) (sides m K)) (fibre (fourthRoots sq) (r * K) x 0) := by
  have hϖ : (0 : ℝ≥0) < r * K := by positivity
  replace absorbs (c v) := (absorbs v).mono (β := flag K (digits a) (digits (a + c))) fun k =>
    add_le_add_left (smul_le_smul_of_nonneg_left (digits_le_one _) _root_.zero_le) _
  constructor
  · obtain ⟨g, stack, under⟩ := fits_iff.1 (fits _ (ha.isSupportedIn.mono (Nat.le_add_right ..) le_rfl le_rfl))
    have le : a ≤ g := fun μ => le_of_forall_lt fun j lt => under j μ ((digits_ne_zero ha.measurable).2 lt)
    obtain ⟨lo', low', hi', inside⟩ := stack.exists_support_subset
    have count {b : ℝ → ℕ} (hb : Measurable b) (le : b ≤ g) : IsCount m lo' hi' b :=
      ⟨hb, fun μ => Nat.cast_le.2 ((le μ).trans (stack.apply_le μ)), fun μ ne => inside ((Nat.pos_of_ne_zero ne).trans_le (le μ)).ne'⟩
    have eq : a + (g - a) = g := funext fun μ => Nat.add_sub_cancel' (le μ)
    have := price_fibreHeightExcess_le (α := α) (β := β) sq hK he hR pos low' (count ha.measurable le)
      (count (b := g - a) (stack.measurable.sub ha.measurable) fun _ => Nat.sub_le ..) (eq.symm ▸ fits_digits stack) (absorbs _) bounded
    rw [eq, logMass_stack stack] at this
    refine this (mass.trans ?_) h
    grw [(sum_sides_mem m K).2]
    have K2 : (0 : ℝ) ≤ K * (K + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le K2]
  convert doubles_of_absorbs (G := K * (K + 1) * lo / (6 * r) + e * R) he hR 1
    (fun l => fits _ (ha.forward_inside (r := r) pos le l)) (fun l j μ => ?_) (fibre_bounded sq hϖ bounded)
    (fun w β hw compact le => ?_) ?_ using 1
  · norm_num
  · ring
  · rw [forward_apply (r := r) pos ha.measurable, NNReal.coe_one]
    split_ifs <;> try (norm_num; done)
    grw [gap_le (r := r) pos, show K + a μ - (l + j) ≤ K by omega]
    field_simp
    norm_num
  · obtain ⟨d, lo', low', hi', inside⟩ := DigitProfile.IsCompactlySupported.exists_forall_isSupportedIn compact
    let c : ℝ → ℕ := (Set.Ioc lo' hi').indicator fun _ => d + K
    refine (absorbs_fibre (n := max n (d + K : ℕ)) (hi := max hi hi') (c := c) sq pos (lt_min low low') hK
      ⟨ha.measurable, fun μ => le_max_of_le_left (ha.le μ), fun μ ne => Set.Ioc_subset_Ioc (min_le_left ..) (le_max_left ..) (ha.support μ ne)⟩
      ⟨measurable_const.indicator measurableSet_Ioc, fun μ => le_max_of_le_right (Nat.cast_le.2 (Set.indicator_le_self _ _ μ)),
        fun μ ne => Set.Ioc_subset_Ioc (min_le_right ..) (le_max_right ..) (Set.mem_of_indicator_ne_zero ne)⟩
      (absorbs c)).2 w β hw compact fun l j μ => ?_
    have g0 := gap_nonneg r μ
    by_cases zero : β l j μ = 0
    · rw [zero, gain, NNReal.coe_zero]
      split_ifs <;> try positivity
      have : -(K : ℝ) ≤ descentCoefficient K (c μ) (l + (j - a μ)) := by
        grw [descentCoefficient, show l + (j - a μ) + 1 - c μ ≤ K by omega]
        simp
      grw [← this, mul_neg, gap_le (r := r) pos]
      field_simp
      norm_num
      positivity
    obtain ⟨lt, mem⟩ := inside l zero
    refine (le l j μ).trans (add_le_add_left ?_ _)
    rw [forward_apply (r := r) pos ha.measurable, gain, show c μ = d + K from Set.indicator_of_mem mem _, descentCoefficient,
      show l + (j - a μ) + 1 - (d + K) = 0 by omega, Nat.cast_zero, sub_zero, NNReal.coe_one]
    split_ifs <;> try omega
    · norm_num
    · exact le_of_eq (by rw [show K + a μ - (l + j) = K - (l + (j - a μ)) by omega]; ring)
    · simp only [mul_zero, zero_add, mul_one, le_add_iff_nonneg_right]
      positivity
  · have := le_mass_forward (r := r) ha low pos le hK
    rw [show K * (K + 1) / (12 * r) * (r * Real.log 2) = K * (K + 1) / 12 * Real.log 2 by field_simp] at this
    rw [inner_fibre_one (zero_notMem_range_fourthRoots sq) hϖ.ne', NNReal.coe_one]
    linear_combination mass + 2 * this

theorem backward_member (absorbs : ∀ v, Absorbs (flag K 0 (digits a)) (fun d => jets K v *ᵥ Box.val d) (x v))
    (mass : ∑ v, ⟪x v, 1⟫ ≤ 2 * (K + 1) * logMass (digits a) + e * R) :
    price α β x (fibre (fourthRoots sq) (r * K) x 0) ≤
      α * (K + 1) * logMass (digits a) / 6 + (α + β) * (m + 22 * K * (K + 1) + 38 * (e * R)) ∧
    Doubles 2 (2 * K * (K + 1) * lo / r + 26 * (e * R))
      (boxPoint X (fun l => backward r K a l.1) (sides m K)) (fibre (fourthRoots sq) (r * K) x 0) := by
  have hϖ : (0 : ℝ≥0) < r * K := by positivity
  have zero : IsCount n lo hi 0 := ⟨measurable_const, fun μ => (Nat.cast_le.2 (Nat.zero_le _)).trans (ha.le μ), by simp⟩
  replace fits (γ : DigitProfile) (h : γ.IsSupportedIn ⌊n⌋₊ lo hi) := fits γ (h.mono (Nat.le_add_right ..) le_rfl le_rfl)
  replace absorbs : ∀ v, Absorbs (flag K (digits 0) (digits (0 + a))) (fun d => jets K v *ᵥ Box.val d) (x v) := by
    rwa [digits_zero, zero_add]
  constructor
  · have := price_fibreHeightExcess_le (α := α) (β := β) sq hK he hR pos low zero ha ((zero_add a).symm ▸ fits _ ha.isSupportedIn) absorbs bounded
    simp only [digits_zero, zero_add, show logMass 0 = 0 by simp [logMass], sub_zero] at this
    exact this (by linarith [show (0 : ℝ) ≤ K * (K + 1) by positivity]) h
  convert doubles_of_absorbs (G := K * (K + 1) * lo / (6 * r) + e * R) he hR 0
    (fun l => fits _ (ha.backward_inside (r := r) pos l)) (fun l j μ => ?_) (fibre_bounded sq hϖ bounded)
    (fun w β hw compact le => (absorbs_fibre sq pos low hK zero ha absorbs).2 w β hw compact fun l j μ => ?_) ?_ using 1
  · norm_num
  · ring
  · rw [backward_apply (r := r) pos ha.measurable l.is_le, NNReal.coe_zero]
    split_ifs <;> try (norm_num; done)
    have g0 := gap_nonneg r μ
    grw [show descentCoefficient K (a μ) (l + j) ≤ K from (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.2 (Nat.sub_le ..)),
      gap_le (r := r) pos]
    field_simp
    norm_num
  · refine (le l j μ).trans_eq ?_
    simp only [backward_apply (r := r) pos ha.measurable l.is_le, gain, Pi.zero_apply, Nat.not_lt_zero, ite_false, zero_add,
      Nat.sub_zero, NNReal.coe_zero]
    split_ifs <;> ring
  · rw [inner_fibre_one (zero_notMem_range_fourthRoots sq) hϖ.ne', NNReal.coe_zero]
    linarith [le_mass_backward (r := r) (K := K) ha low pos, show 0 ≤ K * (K + 1) * lo / (6 * r) by positivity]

end Member

def stepError (c r K m ε b Λ lo w u S : ℝ) : ℝ :=
  r * K * (K + 1) * ε * m / 6 + r * K * b * (m + 22 * K * (K + 1) + 38 * u) + (3 * (r * K) * b) ^ 2 * S / Λ +
    Λ * (2 * K * (K + 1) * lo / r + 26 * u) + u * w + 12 * c * Λ * K

variable (X) in
theorem cost_penalisedHeight_step_le_explicit {I : 𝓞 F} (sq : (I : F) ^ 2 = -1) : ∃ c : ℕ, ∀ {K m : ℕ} {r : ℝ≥0} {n lo hi α β ε Λ s error : ℝ},
    0 < K → (c + 1) * K ≤ m → 0 < r → 0 < lo → 2 * r ≤ hi → IsFibreHeightConstantsPrice α β → 0 ≤ ε → α ≤ Real.log 2 + ε → 0 < Λ →
    3 * (r * K) * (α + β) ≤ Λ → √m ≤ s → (∀ γ : DigitProfile, γ.IsSupportedIn (⌊n⌋₊ + K) lo hi → Fits (m - c * K) γ) →
    stepError c r K m ε (α + β) Λ lo (n * hi) ((8 * c + 48) * (8 * c + 60) * K * s) (((8 * c + 60) * s) ^ 2 * K) ≤
      2 * (K + 1) * error →
    ∀ (ι : Type) [Fintype ι] (a : ι → ℝ → ℕ) (q : ℝ), (∀ i, IsCount n lo hi (a i)) →
    (∀ m', m ≤ m' + c * K → m' ≤ m + c * K → excess X (2 * (12 * Λ)) a (fun _ => m') ≤ q) →
    let z := (∑ l, (sides m K l : ℝ)) * Real.log 2 / (K + 1)
    let d := K * Real.log 2 / 12
    cost Λ (boxPoint X (fun p : ι × Fin (K + 1) => forward r K lo (a p.1) p.2) (sides m K ·.2)) ≤
      (K + 1) * (q + ∑ i, ((z - deg (a i ·) - d) * wt (a i ·) + r * d * (z - deg (a i ·)) + error)) ∧
    cost Λ (boxPoint X (fun p : ι × Fin (K + 1) => backward r K (a p.1) p.2) (sides m K ·.2)) ≤
      (K + 1) * (q + ∑ i, ((z - deg (a i ·) + d) * wt (a i ·) + r * d * deg (a i ·) + error)) := by
  obtain ⟨c, data⟩ := exists_data X
  refine ⟨c, fun {K m r n lo hi α β ε Λ s error} hK room pos low le h hε hα hΛ small hs fits err ι _ a q ha hq => ?_⟩
  intro z d
  have hϖ : (0 : ℝ≥0) < r * K := by positivity
  have K1 : (1 : ℝ) ≤ K := Nat.one_le_cast.2 hK
  have Km : (K : ℝ) ≤ m := Nat.cast_le.2 (by nlinarith)
  have s1 : 1 ≤ s := (Real.one_le_sqrt.2 (K1.trans Km)).trans hs
  have log1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have KK := Real.sq_sqrt K.cast_nonneg
  have c0 : (0 : ℝ) ≤ c * √K := by positivity
  obtain ⟨e, R, he, hR, ce, cu, eR, R2⟩ : ∃ e R : ℝ, 24 * √(K + 1) ≤ e ∧ 6 * ‖(1 : CenteredFamily X (Box (sides m K)))‖ + e ≤ R ∧
      c * √K ≤ e / 8 ∧ c * K * √m ≤ (8 * c + 48) * (8 * c + 60) * K * s ∧ (8 * c + 48) * (8 * c + 60) * K * s = e * R ∧
      ((8 * c + 60) * s) ^ 2 * K = R ^ 2 := by
    refine ⟨(8 * c + 48) * √K, (8 * c + 60) * s * √K, ?_, ?_, by linarith [Real.sqrt_nonneg K],
      by gcongr; nlinarith [c.cast_nonneg (α := ℝ)], by grind, by grind⟩
    · linarith [Real.sqrt_le_iff.2 (show 0 ≤ 2 * √K ∧ K + 1 ≤ (2 * √K) ^ 2 from ⟨by positivity, by linarith⟩)]
    have : ‖(1 : CenteredFamily X (Box (sides m K)))‖ ≤ 2 * √K * s := by
      refine le_of_sq_le_sq ?_ (by positivity)
      grw [norm_one_box_sq, log1, (sum_sides_mem m K).2, mul_pow, mul_pow, KK, ← (Real.sqrt_le_iff.1 hs).2]
      nlinarith
    nlinarith [Real.sqrt_nonneg K]
  rw [eR] at cu err
  rw [R2, stepError] at err
  have u0 : 0 ≤ e * R := cu.trans' (by positivity)
  have fits' (γ h) : Fits m γ := (fits γ h).enlarge (Nat.sub_le ..)
  have inside (i) := (ha i).isSupportedIn.mono (Nat.le_add_right _ K) le_rfl le_rfl
  have weight (i) := (ha i).wt_mem (le.trans' (by positivity))
  have W0 : 0 ≤ Real.log 2 * ∑ i, wt (a i ·) := mul_nonneg (by positivity) (sum_nonneg fun i _ => (weight i).1)
  have mass0 (i) : 0 ≤ logMass (digits (a i)) := MeasureTheory.integral_nonneg fun _ => NNReal.coe_nonneg _
  have mass1 (i) := (fits' _ (inside i)).logMass_le (digits_le_one _)
  obtain ⟨⟨x, hx, mx, cx⟩, x', hx', mx', cx'⟩ := data K m hK (by nlinarith) ι (fun i => digits (a i)) (12 * Λ)
    (q - ∑ i, deg (a i ·) * wt (a i ·)) _ (by positivity) W0 (fun i => ⟨digits_le_one _, fits _ (inside i)⟩) fun m' h1 h2 => by
      have := hq m' h1 h2
      simp only [excess, sub_mul, sum_sub_distrib, ← mul_sum] at this
      linarith
  have hz : (K + 1) * z = (∑ l, (sides m K l : ℝ)) * Real.log 2 := mul_div_cancel₀ _ (by positivity)
  have key (σ : ℝ) (t : ℝ≥0) (x : Fin 4 → ι → CenteredFamily X (Box (sides m K))) (γ : ι → Fin (K + 1) → DigitProfile) (δ : ι → ℝ)
      (bounded : ∀ v i, LeAlong id (x v i) 1 (e / 8)) (hγ : ∀ i l, Fits m (γ i l)) (hδ : ∀ i, 0 ≤ δ i ∧ δ i ≤ m * Real.log 2)
      (member : ∀ i, price α β (x · i) (fibre (fourthRoots sq) (r * K) (x · i) 0) ≤
        α * (K + 1) * δ i / 6 + (α + β) * (m + 22 * K * (K + 1) + 38 * (e * R)) ∧
        Doubles t (2 * K * (K + 1) * lo / r + 26 * (e * R)) (boxPoint X (γ i) (sides m K)) (fibre (fourthRoots sq) (r * K) (x · i) 0))
      (total : ∑ v, cost (12 * Λ) (.pi (x v)) ≤ 2 * (K + 1) * (q - ∑ i, deg (a i ·) * wt (a i ·)) +
        (2 * ∑ l, (sides m K l : ℝ) + σ * (K * (K + 1) / 6) + c * K * √m) * (Real.log 2 * ∑ i, wt (a i ·)) +
        c * (12 * Λ) * Fintype.card ι * K) :
      cost Λ (boxPoint X (fun p : ι × Fin (K + 1) => γ p.1 p.2) (sides m K ·.2)) ≤
        (K + 1) * (q + ∑ i, ((z - deg (a i ·) + σ * d) * wt (a i ·) + r * d * δ i + error)) := by
    have h1 := cost_two_mul_penalisedHeight_le_of_doubles hΛ.le fun i => (member i).2
    have moderate (i) := isModerate_data sq hϖ (bounded · i)
    have h2 := cost_penalisedHeight_pi_fibre_le h sq hϖ hΛ small (x := x) (R := R ^ 2)
      (fun v i => pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) (((moderate i).1 v).norm_le hR) 2)
      fun i => pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) ((moderate i).2.norm_le hR) 2
    rw [cost_penalisedHeight_pi_box hΛ.le fun i l => (hγ i l).enlarge (m' := sides m K l) (Nat.le_add_right ..)] at h1
    have each (i) : r * K * price α β (x · i) (fibre (fourthRoots sq) (r * K) (x · i) 0) + (3 * (r * K) * (α + β)) ^ 2 * R ^ 2 / Λ +
        Λ * (2 * K * (K + 1) * lo / r + 26 * (e * R)) + c * (12 * Λ) * K +
        (2 * ∑ l, (sides m K l : ℝ) + σ * (K * (K + 1) / 6) + c * K * √m) * (Real.log 2 * wt (a i ·)) ≤
        2 * (K + 1) * (deg (a i ·) * wt (a i ·) + ((z - deg (a i ·) + σ * d) * wt (a i ·) + r * d * δ i + error)) := by
      obtain ⟨δ0, δ1⟩ := hδ i
      obtain ⟨w0, w1⟩ := weight i
      have h3 : α * δ i ≤ Real.log 2 * δ i + ε * m := by linear_combination δ i * hα + ε * δ1 + ε * m * log1
      have h4 : c * K * √m * (Real.log 2 * wt (a i ·)) ≤ e * R * (1 * (n * hi)) := by gcongr ?_ * (?_ * ?_)
      simp only [d]
      linear_combination r * K * (member i).1 + r * K * (K + 1) / 6 * h3 + h4 + err - 2 * wt (a i ·) * hz
    have h5 := sum_le_sum (s := univ) fun i _ => each i
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, NNReal.coe_mul, NNReal.coe_natCast] at h1 h2 h5 ⊢
    linear_combination (h1 + h2 + h5 + total) / 2
  constructor
  · refine (key (-1) 4 x (fun i l => forward r K lo (a i) l) (fun i => m * Real.log 2 - logMass (digits (a i)))
      (fun v i => (hx v i).2.mono ce) (fun i l => fits' _ ((ha i).forward_inside (r := r) pos le l))
      (fun i => by constructor <;> linarith [mass0 i, mass1 i])
      (fun i => forward_member sq hK he hR h pos low (ha i) fits' (fun v => (hx v i).2.mono ce) le (fun v => (hx v i).1)
        (by linarith [mx i])) (by linarith)).trans ?_
    simp only [(ha _).logMass_eq low, neg_one_mul, ← sub_eq_add_neg]
    gcongr
    grw [le_div_iff₀' (by positivity), ← (sum_sides_mem m K).1, mul_assoc]
  · simpa only [(ha _).logMass_eq low, one_mul] using key 1 2 x' (fun i l => backward r K (a i) l) _
      (fun v i => (hx' v i).2.mono ce)
      (fun i l => fits' _ (((ha i).backward_inside (r := r) pos l).mono (Nat.le_add_right ..) le_rfl le_rfl))
      (fun i => ⟨mass0 i, mass1 i⟩)
      (fun i => backward_member sq hK he hR h pos low (ha i) fits' (fun v => (hx' v i).2.mono ce) (fun v => (hx' v i).1)
        (by linarith [mx' i])) (by linarith)

end FontaineMazurTheory.Heights
