import Gln.Reciprocity.FontaineMazur.Heights.DigitPointApproximation
import Gln.Reciprocity.FontaineMazur.Heights.ProfileMasses
import Gln.Reciprocity.FontaineMazur.Heights.FibreCostPenalisedHeight
import Gln.Reciprocity.FontaineMazur.Heights.Fibre
import Gln.Reciprocity.FontaineMazur.Heights.DigitPointsBoxes

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

open CenteredFamily ParabolicBundle HeightUpperBound

variable {I : 𝓞 F} (sq : (I : F) ^ 2 = -1) {m K : ℕ} {r : ℝ≥0} {n lo hi e R G α β : ℝ} {a c : ℝ → ℕ}
  {x : Fin 4 → CenteredFamily X (Box (sides m K))}

theorem fibre_bounded {ϖ : ℝ≥0} (pos : 0 < ϖ) (bounded : ∀ v, LeAlong id (x v) 1 (e / 8)) :
    LeAlong id (fibre (fourthRoots sq) ϖ x 0) ((4 : ℝ≥0) • 1) (e / 2) := by
  have off := zero_notMem_range_fourthRoots sq
  have h := LeAlong.fibre off pos.ne' bounded
  have eq := fibre_coneAdd_smul_one (y := fun _ => (0 : CenteredFamily X (Box (sides m K)))) off pos.ne' fun _ => 1
  have zero : fibre (fourthRoots sq) ϖ (fun _ => (0 : CenteredFamily X (Box (sides m K)))) 0 = 0 := by
    simp [HeightUpperBound.fibre]
  simp only [zero, zero_coneAdd, one_smul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at eq
  exact (eq ▸ h).mono (by simp; linarith)

theorem isModerate_data {ϖ : ℝ≥0} (pos : 0 < ϖ) (bounded : ∀ v, LeAlong id (x v) 1 (e / 8)) :
    (∀ v, IsModerate e (x v)) ∧ IsModerate e (fibre (fourthRoots sq) ϖ x 0) :=
  have := (bounded 0).nonneg
  ⟨fun v => isModerate_of_leAlong (c := 1) (by simpa using bounded v) (by norm_num) (by linarith),
    isModerate_of_leAlong (fibre_bounded sq pos bounded) (by norm_num) (by linarith)⟩

theorem le_smul_of_coe {α β : κ → DigitProfile} (t : ℝ≥0) (h : ∀ k j μ, (α k j μ : ℝ) ≤ t * β k j μ) : α ≤ t • β := h

theorem fin_div_mem (k : Fin (K + 1)) : 0 ≤ (k.1 / K : ℝ) ∧ (k.1 / K : ℝ) ≤ 1 :=
  ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.2 k.is_le) K.cast_nonneg⟩

theorem flag_integrals {A B b : DigitProfile} (hK : 0 < K) (hB : B.IsCompactlySupported)
    (cases : ∀ j μ, A j μ = 0 ∧ B j μ = 0 ∨ A j μ = 0 ∧ B j μ = 1 ∨ A j μ = 1 ∧ B j μ = 1)
    (hb : ∀ j μ, 4 * A j μ ≤ (b j μ : ℝ) ∧ (b j μ : ℝ) ≤ 2 * A j μ + 2 * B j μ) :
    (∀ k, flag K A B k ≤ B) ∧ b ≤ (4 : ℝ≥0) • B ∧
    (K + 1) * (logMass A + logMass B) / 2 ≤ profileMass (flag K A B) ∧
    profileInner (flag K A B) (flag K A B) ≤ (K + 1) * (2 * logMass A + logMass B) / 3 + logMass B / 3 ∧
    (K + 1) * (4 * logMass A + logMass b) / 2 ≤ profileInner (fun _ => b) (flag K A B) ∧
    logInner b b ≤ 12 * logMass A + 4 * logMass B := by
  have le (j μ) : (A j μ : ℝ) ≤ B j μ := by rcases cases j μ with h | h | h <;> simp [h.1, h.2]
  have le1 (k) : flag K A B k ≤ B := fun j μ => by
    rw [← NNReal.coe_le_coe, coe_flag hK]
    nlinarith [le j μ, (fin_div_mem k).1]
  have le2 : b ≤ (4 : ℝ≥0) • B := fun j μ => show (b j μ : ℝ) ≤ 4 * B j μ by linarith [le j μ, (hb j μ).2]
  have hA : A.IsCompactlySupported := hB.of_le le
  have hb' := (hB.smul 4).of_le le2
  have K1 : (1 : ℝ) ≤ K := Nat.one_le_cast.2 hK
  have mean (p q : ℝ) : (K + 1) * (p + q) / 2 = ∑ k : Fin (K + 1), (k.1 / K * p + (1 - k.1 / K) * q) :=
    Eq.trans (by field_simp; ring) ((sum_fin_quadratic K q ((p - q) / K) 0).symm.trans (sum_congr rfl fun _ _ => by ring))
  refine ⟨le1, le2, ?_, ?_, ?_, logInner_le_masses hA hB fun j μ => ?_⟩
  · rw [mean, ← profileInner_one_right]
    exact sum_le_sum fun k _ => masses_le_logInner hA hB (hB.of_le (le1 k)) fun j μ => by simp [coe_flag hK, add_comm]
  · refine (sum_le_sum fun k _ => (logInner_le_masses (s := 1 - (1 - k.1 / K) ^ 2) (t := (1 - k.1 / K) ^ 2) hA hB
      fun j μ => ?_).trans_eq (by ring)).trans ((sum_fin_quadratic K (logMass B)
        (2 * (logMass A - logMass B) / K) ((logMass B - logMass A) / K ^ 2)).trans_le ?_)
    · rcases cases j μ with h | h | h <;> simp [coe_flag hK, h.1, h.2, pow_two]
    have nonneg (A) : 0 ≤ logMass A := MeasureTheory.integral_nonneg fun _ => NNReal.coe_nonneg _
    field_simp
    nlinarith [nonneg A, nonneg B]
  · rw [mean]
    refine sum_le_sum fun k _ => ?_
    rw [← mul_assoc]
    refine masses_le_logInner hA hb' hb' fun j μ => ?_
    obtain ⟨h1, h2⟩ := hb j μ
    obtain ⟨h3, h4⟩ := fin_div_mem k
    rcases cases j μ with h | h | h <;> simp only [coe_flag hK, h.1, h.2, NNReal.coe_zero, NNReal.coe_one] at h1 h2 ⊢ <;> nlinarith
  · obtain ⟨h1, h2⟩ := hb j μ
    rcases cases j μ with h | h | h <;> simp only [h.1, h.2, NNReal.coe_zero, NNReal.coe_one] at h1 h2 ⊢ <;> nlinarith

theorem zeta_stacks [DecidableEq κ] {n : κ → ℕ} {g : κ → ℝ → ℕ} (stack : ∀ k, IsIndicatorSum 2 (n k) (g k)) (u : κ → ℝ≥0) :
    zeta X (fun k => u k • digits (g k)) Box.val = coneSum univ fun k => u k • infoComp X fun d : Box n => d k := by
  have full : Full X (fun k => u k • digits (g k)) Box.val := full_box fun k => (fits_digits (stack k)).smul _
  rw [← univ_sum_single fun k => u k • digits (g k)] at full ⊢
  rw [full.zeta_sum]
  refine coneSum_congr fun k _ => ?_
  rw [Pi.single_smul', zeta_smul]
  congr 1
  have full : Full X (Pi.single k (digits (g k))) (Box.val (n := n)) := full_box fun l => by
    by_cases h : l = k <;> simp [h, fits_zero, fits_digits (stack k)]
  have le := (absorbs_infoComp (X := X) (π := fun d : Box n => d k) (c := 1) (α := Pi.single k (digits (g k))) (φ := Box.val)
    (fun l => by by_cases h : l = k <;> simp [h, digits_le_one])
    fun l => by by_cases h : l = k <;> [(subst h; simp +contextual [Box.val]); simp [h]]).profileInner_le
      full.isCompactlySupported full
  refine (full_and_eq_of_le_inner full.isCompactlySupported ?_ (by simpa using le)).2
  rw [← one_comap (isBalanced_eval k), norm_comap, norm_one_sq, profileInner,
    sum_eq_single k (by simp +contextual [logInner]) (by simp)]
  simp [logInner_digits_self, logMass_stack (stack k)]

def Doubles (t : ℝ≥0) (d : ℝ) (z y : CenteredFamily X Γ) : Prop :=
  ∃ w w', HtLE w 0 ∧ HtLE w' 0 ∧ dist ((2 : ℝ≥0) • z ∔ t • 1) (y ∔ w ∔ w') ^ 2 ≤ d

theorem cost_two_mul_penalisedHeight_le_of_doubles {t : ℝ≥0} {d Λ : ℝ} (hΛ : 0 ≤ Λ) {z y : ι → CenteredFamily X Γ} (h : ∀ i, Doubles t d (z i) (y i)) :
    2 * cost Λ (.pi z) ≤ cost Λ (.pi y) + ∑ _ : ι, Λ * d := by
  choose w w' hw hw' near using h
  have half : 0 ≤ Λ / 2 := by positivity
  have := cost_penalisedHeight_le_of_dist half (.pi fun i => (2 : ℝ≥0) • z i ∔ t • 1) (.pi fun i => y i ∔ w i ∔ w' i)
  rw [dist_pi_sq] at this
  simp only [pi_coneAdd, pi_smul, pi_one, cost_penalisedHeight_coneAdd_one half, cost_penalisedHeight_smul half, NNReal.coe_ofNat,
    mul_div_cancel₀ Λ two_ne_zero, mul_sum] at this
  refine this.trans (add_le_add ?_ (sum_le_sum fun i _ => by grw [near i]))
  exact (cost_penalisedHeight_coneAdd_le_of_heightLE_zero hΛ fun D _ => by simpa using HtLE.pi hw' D).trans
    (cost_penalisedHeight_coneAdd_le_of_heightLE_zero hΛ fun D _ => by simpa using HtLE.pi hw D)

variable (hK : 0 < K) (he : 24 * √(K + 1) ≤ e) (hR : 6 * ‖(1 : CenteredFamily X (Box (sides m K)))‖ + e ≤ R)
include he hR

theorem doubles_of_absorbs {α : Fin (K + 1) → DigitProfile} (t : ℝ≥0) (fits : ∀ l, Fits m (α l))
    (le : ∀ l j μ, (α l j μ + t : ℝ) ≤ 2) {y : CenteredFamily X (Box (sides m K))}
    (bounded : LeAlong id y ((4 : ℝ≥0) • 1) (e / 2))
    (absorbs : ∀ w β, Absorbs (fun l : Fin (K + 1) => (2 * l.1 / K : ℝ≥0) • (1 : DigitProfile)) Box.val w →
      (∀ l, (β l).IsCompactlySupported) → (∀ l j μ, (β l j μ : ℝ) ≤ 2 * α l j μ + 2 * t + 2 * l.1 / K) →
      Absorbs β Box.val (y ∔ w))
    (mass : ⟪y, 1⟫ ≤ 2 * profileMass α + 2 * t * ((∑ l, (sides m K l : ℝ)) * Real.log 2) + G) :
    Doubles (2 * t + 2) (12 * G + 14 * (e * R)) (boxPoint X α (sides m K)) y := by
  choose g stack under using fun l => fits_iff.1 ((fits l).enlarge (m' := sides m K l) (Nat.le_add_right ..))
  let θ (u : Fin (K + 1) → ℝ≥0) (l) := u l • digits (g l)
  have θ_le (u l j μ) : (θ u l j μ : ℝ) ≤ u l := mul_le_of_le_one_right (u l).2 (digits_le_one _ j μ)
  have fullθ (u) : Full X (θ u) (Box.val (n := sides m K)) := full_box fun l => (fits_digits (stack l)).smul _
  have full (u) : Full X ((2 : ℝ≥0) • α + θ u) (Box.val (n := sides m K)) := full_box fun l =>
    fits_iff.2 ⟨_, stack l, fun j μ ne => by
      by_contra h
      exact ne (by simp [θ, not_not.1 (mt (under l j μ) h), digits_apply (stack l).measurable, h])⟩
  have step (u v) : zeta X ((2 : ℝ≥0) • α + θ (u + v)) (Box.val (n := sides m K)) =
      zeta X ((2 : ℝ≥0) • α + θ u) Box.val ∔ zeta X (θ v) Box.val := by
    have := full (u + v)
    rw [show θ (u + v) = θ u + θ v from funext fun _ => add_smul .., ← add_assoc] at this ⊢
    exact this.zeta_add
  have const (s : ℝ≥0) : zeta X ((2 : ℝ≥0) • α + θ fun _ => s) Box.val = (2 : ℝ≥0) • boxPoint X α (sides m K) ∔ s • 1 := by
    have f : Full X _ _ := full_box fun l => fits_digits (stack l)
    rw [(full _).zeta_add, zeta_smul, show θ (fun _ => s) = s • fun l => digits (g l) from rfl, zeta_smul,
      (full_and_eq_of_le_inner (y := 1) f.isCompactlySupported ?_ ?_).2, boxPoint] <;>
      simp [norm_one_box_sq, f.inner_one, profileInner, profileMass, logInner_digits_self, logMass_stack (stack _), sum_mul]
  have free (u) : HtLE (zeta X (θ u) (Box.val (n := sides m K))) 0 := by
    rw [zeta_stacks stack]
    simpa using HtLE.coneSum fun l => (htLE_infoComp (X := X) fun d : Box (sides m K) => d l).smul (u l)
  let u (l : Fin (K + 1)) : ℝ≥0 := 2 * l.1 / K
  have hu (l) : (u l : ℝ) ≤ 2 := by simpa [u, mul_div_assoc] using (fin_div_mem l).2
  have hw : Absorbs (fun l => u l • (1 : DigitProfile)) Box.val (zeta X (θ u) (Box.val (n := sides m K))) := by
    rw [zeta_stacks stack, ← univ_sum_single fun l => u l • (1 : DigitProfile)]
    refine coneSum_induction_on (P := fun s z => Absorbs (∑ l ∈ s, Pi.single l (u l • (1 : DigitProfile))) Box.val z) _ ?_ ?_
    · simpa [EuclideanCone.zero_smul] using (fullθ u).absorbs.smul 0
    intro k _ s hk z hz
    rw [sum_cons]
    refine .coneAdd (absorbs_infoComp (fun l => ?_) fun l => ?_) hz <;> by_cases h : l = k <;> try simp [h]; done
    subst h; simp +contextual [Box.val]
  have value (l j μ) : (((2 : ℝ≥0) • α + θ ((fun _ => 2 * t) + u)) l j μ : ℝ) ≤ 2 * α l j μ + 2 * t + u l :=
    (add_le_add_right (θ_le _ l j μ) (2 * α l j μ : ℝ)).trans (by simp [add_assoc])
  have le2 : θ u ≤ (2 : ℝ≥0) • 1 := le_smul_of_coe _ fun l j μ => by simpa using (θ_le u l j μ).trans (hu l)
  have both := bounded.coneAdd ((nearlyAdditive_val _).leAlong (fullθ u) le2 (absorbs_one le2))
  rw [smul_coneAdd_smul] at both
  have near := dist_sq_le_of_absorbs hR (nearlyAdditive_val _) (by simpa using he) (full _)
    (le_smul_of_coe _ fun l j μ => (value l j μ).trans (by simp; linarith [le l j μ, hu l]))
    (absorbs _ _ hw (full _).isCompactlySupported value)
    (isModerate_of_leAlong both (by norm_num) (by simp; linarith [Real.sqrt_nonneg (K + 1)]))
  refine ⟨_, _, free u, free (2 - u), ?_⟩
  rw [← const, show (fun _ => 2 * t + 2) = (fun _ => 2 * t) + u + (2 - u) from
    funext fun l => by simp [add_assoc, add_tsub_cancel_of_le (show u l ≤ 2 from hu l)], step _ (2 - u)]
  grw [dist_coneAdd_right_le, near]
  have fullα : Full X α (Box.val (n := sides m K)) := full_box fun l => fits_iff.2 ⟨_, stack l, under l⟩
  rw [← (full _).inner_one, step, const]
  simp only [inner_coneAdd_one, EuclideanCone.inner_smul_left, boxPoint, fullα.inner_one, EuclideanCone.inner_self,
    norm_one_box_sq, NNReal.coe_mul, NNReal.coe_ofNat]
  linarith

include hK in
theorem price_fibreHeightExcess_le (pos : 0 < r) (low : 0 < lo) (ha : IsCount n lo hi a) (hc : IsCount n lo hi c)
    (fits : Fits m (digits (a + c)))
    (absorbs : ∀ v, Absorbs (flag K (digits a) (digits (a + c))) (fun d => jets K v *ᵥ Box.val d) (x v))
    (bounded : ∀ v, LeAlong id (x v) 1 (e / 8))
    (mass : ∑ v, ⟪x v, 1⟫ ≤ 2 * (K + 1) * (logMass (digits a) + logMass (digits (a + c))) + 3 * K * (K + 1) + e * R)
    (h : IsFibreHeightConstantsPrice α β) : price α β x (fibre (fourthRoots sq) (r * K) x 0) ≤
      α * (K + 1) * (logMass (digits (a + c)) - logMass (digits a)) / 6 + (α + β) * (m + 22 * K * (K + 1) + 38 * (e * R)) := by
  have off := zero_notMem_range_fourthRoots sq
  have hϖ : (0 : ℝ≥0) < r * K := by positivity
  obtain ⟨hx, hy⟩ := isModerate_data sq hϖ bounded
  obtain ⟨b, hb, massb⟩ := exists_common_profile (r := r) pos hK ha.measurable hc.measurable fits.isCompactlySupported
  obtain ⟨le1, le2, i1, i2, i3, i4⟩ := flag_integrals hK fits.isCompactlySupported (fun j μ => by
    rw [digits_apply ha.measurable, digits_apply (a := a + c) (ha.measurable.add hc.measurable), Pi.add_apply]
    split_ifs <;> first | omega | simp) fun j μ => (hb j μ).2
  have common := (absorbs_fibre sq pos low hK ha hc absorbs).1 b fun j μ => (hb j μ).1
  have total := inner_fibre_one (y := x) off hϖ.ne'
  have super := sum_inner_le_inner_fibre (y := x) off hϖ.ne' _ (uniform_uniformVariable _)
    (fibre (fourthRoots sq) (r * K) x 0 (uniformVariable _))
  generalize fibre (fourthRoots sq) (r * K) x 0 = y at *
  have det (v) : (jets K v).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_jetMatrix ..)).ne_zero
  have full : Full X (fun _ => digits (a + c)) (Box.val (n := sides m K)) := full_box fun _ => fits.enlarge (Nat.le_add_right ..)
  have fullb : Full X (fun _ => b) _ := full.of_le_smul fun _ => le2
  have fullx (v) := (full.mulVec (det v) fun _ _ _ => le_rfl).of_le le1
  have one (j μ) : (digits (a + c) j μ : ℝ) ≤ 1 := digits_le_one _ j μ
  have six : (fun _ : Fin (K + 1) => b) ≤ (6 : ℝ≥0) • 1 := le_smul_of_coe _ fun _ j μ =>
    (show (b j μ : ℝ) ≤ 4 * digits (a + c) j μ from le2 j μ).trans (by simp; linarith [one j μ])
  have add := nearlyAdditive_val (sides m K)
  replace he : 24 * √(Fintype.card (Fin (K + 1))) ≤ e := by simpa using he
  have h1 := norm_sq_le_of_absorbs hR add he fullb six common hy
  have h2 := sum_le_sum (s := univ) fun v _ => norm_sq_le_of_absorbs hR (add.mulVec _) he (fullx v)
    (fun k j μ => ((le1 k).trans (digits_le_one _) j μ).trans (by simp)) (absorbs v) (hx v)
  have h3 := sum_le_sum (s := univ) fun v _ => (zeta_mulVec (X := X) (φ := Box.val (n := sides m K)) (α := fun _ => b) (det v) (fun _ _ _ => le_rfl) ▸
    (absorbs v).profileInner_le (fullx v).isCompactlySupported (fullb.mulVec (det v) fun _ _ _ => le_rfl)).trans
      (inner_le_of_absorbs hR add he fullb six common hy (hx v)).1
  have small : logMass (digits (a + c)) ≤ m := (fits.logMass_le (digits_le_one _)).trans
    (mul_le_of_le_one_right m.cast_nonneg (by linarith [Real.log_two_lt_d9]))
  have u0 : 0 ≤ e * R := mul_nonneg (LeAlong.nonneg hy) ((EuclideanCone.norm_nonneg _).trans (hy.norm_le hR))
  have K0 : (0 : ℝ) ≤ K + 1 := by positivity
  have K2 := mul_nonneg K0 K.cast_nonneg
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  replace massb := mul_le_mul_of_nonneg_left massb K0
  replace i4 := mul_le_mul_of_nonneg_left i4 K0
  simp only [profileInner, profileMass, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ] at h1
  simp only [Fin.sum_univ_four, inner_apply, norm_apply, EuclideanCone.inner_self, EuclideanCone.inner_comm y (x _)] at h2 h3 super total mass
  have first : ∑ v, ‖x v‖ ^ 2 - ‖y‖ ^ 2 / 4 ≤ (K + 1) * (logMass (digits (a + c)) - logMass (digits a)) / 3 +
      2 * (m + 22 * K * (K + 1) + 38 * (e * R)) := by rw [Fin.sum_univ_four]; linarith
  have second : ‖y‖ ^ 2 - ∑ v, ⟪x v, y⟫ ≤ 4 * (m + 22 * K * (K + 1) + 38 * (e * R)) := by rw [Fin.sum_univ_four]; linarith
  obtain ⟨_, _⟩ := h
  unfold price
  linear_combination α / 2 * first + β / 4 * second

end FontaineMazurTheory.Heights
