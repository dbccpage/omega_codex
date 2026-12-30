import Gln.Reciprocity.FontaineMazur.Heights.Contact.Pairing
import Gln.Reciprocity.FontaineMazur.Heights.Sizes.Residue

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

open CenteredFamily IsDedekindDomain

private theorem coneSum_bool (z : Bool → X) : coneSum univ z = z true ∔ z false := by
  refine Eq.trans (coneSum_induction_on (P := fun t x => x =
    (if true ∈ t then z true else 0) ∔ if false ∈ t then z false else 0) univ (by simp) ?_) (by simp)
  rintro (_ | _) - t out x rfl
  · simp [out, coneAdd_comm]
  · simp [out]

theorem cost_penalisedHeight_coneAdd_add_sum_log_le {Λ R : ℝ} (h : 0 < Λ) (hR : 0 ≤ R) (x y : CenteredFamily X Γ) {S : Finset ℕ}
    (good : ∀ p ∈ S, p.Prime ∧ ¬(p : ℤ) ∣ discr F) {g : ℕ → ℝ}
    (test : ∀ p ∈ S, ∃ u : CenteredFamily X Γ, ‖u‖ ^ 2 ≤ R ∧ ∀ (M : ℕ) (D : SampleSpace → Fin M → Γ), Uniform D →
      ∀ 𝔭 : HeightOneSpectrum (𝓞 F), 𝔭.point.p = p → M * (g p + ‖u‖ * ‖x ∔ y‖ - ⟪x, u⟫) ≤
        (X.localPairingAt 𝔭).pair (CenteredFamily.pi (fun _ => y) D) (CenteredFamily.pi (fun _ => u) D)) :
    cost Λ (x ∔ y) + ∑ p ∈ S, Real.log p * g p ≤
      cost (3 * Λ) x + cost (3 * Λ) y + 2 * (∑ p ∈ S, Real.log p) ^ 2 * R / Λ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨M, z, D, hM, H⟩ := exists_proLApproximants (Λ := 3 * Λ) (by positivity) (cond · x y) (half_pos hε)
  have hE := uniform_uniformVariable (Fin M → Γ)
  generalize uniformVariable (Fin M → Γ) = E at hE
  let copies (u : CenteredFamily X Γ) := CenteredFamily.pi fun _ : Fin M => u
  have inner (u v) : ⟪copies u, copies v⟫ = M * ⟪u, v⟫ := by simp [copies, inner_pi]
  have norm (u) : ‖copies u‖ = √M * ‖u‖ := by
    rw [← Real.sqrt_sq (EuclideanCone.norm_nonneg (copies u)), ← EuclideanCone.inner_self, inner,
      EuclideanCone.inner_self, Real.sqrt_mul M.cast_nonneg, Real.sqrt_sq (EuclideanCone.norm_nonneg u)]
  have good₁ : D true + 3 * Λ * dist (z true) (copies x) ^ 2 ≤ M * (cost (3 * Λ) x + ε / 2) := (H true).2
  have good₂ : D false + 3 * Λ * dist (z false) (copies y) ^ 2 ≤ M * (cost (3 * Λ) y + ε / 2) := (H false).2
  set d₁ := dist (z true) (copies x) with hd₁
  set d₂ := dist (z false) (copies y) with hd₂
  have near : dist (z true ∔ z false) (copies (x ∔ y)) ≤ d₁ + d₂ := by
    simp only [copies, pi_coneAdd]
    exact dist_coneAdd_coneAdd_le ..
  have saved := nearHeightLE_coneSum_sub_gain (S := primesAbove F S) (R := √M * √R)
    (gain := fun 𝔭 => M * g 𝔭.residueChar - 2 * (d₁ + d₂) * (√M * √R)) (fun i => (H i).1 E) heightLE_zero le_rfl
    (by positivity) fun 𝔭 mem => by
      obtain ⟨u, short, le⟩ := test _ (mem_primesAbove.1 mem)
      replace short : ‖copies u‖ ≤ √M * √R := by grw [norm, Real.le_sqrt_of_sq_le short]
      refine ⟨copies u E, (norm_apply ..).trans_le short, ?_⟩
      have h₁ := localPairing_le_add 𝔭 (copies x E) (z true E) (copies u E)
      have h₂ := localPairing_le_add 𝔭 (copies y E) (z false E) (copies u E)
      have h₃ := localPairing_le_add 𝔭 ((z true ∔ z false) E) (copies (x ∔ y) E) (copies u E)
      have h₄ := (X.localPairingAt 𝔭).inner_le_pairing (copies x E) (copies u E)
      have h₅ : (X.localPairingAt 𝔭).pair (copies (x ∔ y) E) (copies u E) ≤ M * (‖u‖ * ‖x ∔ y‖) := by
        refine (le_of_abs_le ((X.localPairingAt 𝔭).abs_pair_le _ _)).trans_eq ?_
        simp only [norm_apply, norm]
        linear_combination ‖u‖ * ‖x ∔ y‖ * Real.mul_self_sqrt (M.cast_nonneg (α := ℝ))
      rw [dist_apply, norm_apply] at h₁ h₂ h₃
      rw [dist_comm] at h₁ h₂
      rw [CenteredFamily.inner_apply, inner] at h₄
      rw [coneSum_bool, coneAdd_zero, Fintype.sum_bool, BusemannPairing.zero_left, ← CenteredFamily.add_apply]
      linarith [le M E hE 𝔭 rfl, mul_le_mul_of_nonneg_right near (EuclideanCone.norm_nonneg (copies u)),
        mul_le_mul_of_nonneg_left short (dist_nonneg.trans near)]
  have weights (f : ℕ → ℝ) :
      ∑ 𝔭 ∈ primesAbove F S, 𝔭.normalizedLogNorm * f 𝔭.residueChar = ∑ p ∈ S, Real.log p * f p := by
    rw [← sum_fiberwise_of_maps_to fun _ => mem_primesAbove.1]
    refine sum_congr rfl fun p mem => ?_
    rw [← sum_normalizedLogNorm_eq_log (good p mem).1 (good p mem).2, sum_mul]
    exact sum_congr (by ext; simp +contextual [mem]) (by simp +contextual)
  rw [weights fun p => M * g p - 2 * (d₁ + d₂) * (√M * √R), coneSum_bool, coneAdd_zero,
    ← CenteredFamily.add_apply, sum_const_zero] at saved
  have h₁ := cost_card_mul_penalisedHeight_le_of_heightLE (x := x ∔ y) h.le saved
  simp only [Fintype.card_fin, Fintype.sum_bool, mul_zero, add_zero, mul_sub, sum_sub_distrib, ← sum_mul,
    mul_left_comm (Real.log _) (M : ℝ), ← mul_sum] at h₁
  generalize ∑ p ∈ S, Real.log p = W at h₁ ⊢
  have split (d : ℝ) : 0 ≤ Λ * d ^ 2 + M * (2 * W ^ 2 * R / Λ) / 2 - 2 * W * d * (√M * √R) := by
    refine (div_nonneg (sq_nonneg (Λ * d - W * (√M * √R))) h.le).trans_eq ?_
    simp only [sub_sq, mul_pow, Real.sq_sqrt hR, Real.sq_sqrt M.cast_nonneg]
    field_simp
    ring
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hM)
  linarith [split d₁, split d₂,
    mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ dist_nonneg near 2).trans add_sq_le) h.le]

variable {n w p : ℕ} {lo hi t : ℝ} {s T : ℝ≥0} {A B : ℝ → ℕ} (measA : Measurable A) (measB : Measurable B)
  (sep : s ≤ t) (hA : ∀ μ, A μ ≠ 0 → μ ≤ s) (hB : ∀ μ, B μ ≠ 0 → t < μ)
include measA measB sep hA hB

private theorem digits_add_apart : digits (A + B) = digits A + digits B :=
  DigitProfile.ext fun j => ModP.Profile.ext fun μ => by
    have : A μ = 0 ∨ B μ = 0 := by by_contra! h; linarith [hA μ h.1, hB μ h.2]
    rcases this with h | h <;> simp [digits_apply measA, digits_apply measB, digits_apply (measA.add measB), h]

variable (low : 0 < lo) (hs : 0 < s) (count : IsCount n lo hi (A + B))
include low hs count

theorem exists_test_profiles (hp : 1 < p) : ∃ σ e : DigitProfile, σ ≤ (2 * n * s) • digits (A + B) ∧
    logInner (digits B) e = contactAt p (s / p) (A ·) (B ·) ∧ (∀ j μ, j < A μ → (σ j μ : ℝ) = 2 * n * s) ∧
    ∀ j μ, j < B μ → σ j μ = (B μ - j : ℕ) * orbitBase p (s / p) μ ∧
      e j μ = A (orbitBase p (s / p) μ) * orbitBase p (s / p) μ := by
  have le (μ) : A μ + B μ ≤ n := mod_cast count.le μ
  have base (μ) (ne : B μ ≠ 0) : 0 ≤ orbitBase p (s / p) μ ∧ orbitBase p (s / p) μ ≤ s := by
    have := orbitBase_mem (t := s / p) hp (by positivity)
      (((div_le_self s.2 (mod_cast hp.le)).trans sep).trans_lt (hB μ ne))
    exact ⟨le_trans (by positivity) this.1.le, this.2.trans_eq (by field_simp)⟩
  have bound (k : ℕ) (μ) (h : k ≤ n) (zero : B μ = 0 → k = 0) :
      0 ≤ k * orbitBase p (s / p) μ ∧ k * orbitBase p (s / p) μ ≤ 2 * n * s := by
    by_cases ne : B μ = 0
    · simp only [zero ne, Nat.cast_zero, zero_mul]; exact ⟨le_rfl, by positivity⟩
    exact ⟨mul_nonneg k.cast_nonneg (base μ ne).1,
      mul_le_mul (by norm_cast; omega) (base μ ne).2 (base μ ne).1 (by positivity)⟩
  have stair (j μ) := bound (B μ - j) μ (by have := le μ; omega) (by omega)
  have rise (μ) (ne : B μ ≠ 0) := bound (A (orbitBase p (s / p) μ)) μ (le_of_add_le_left (le _)) (absurd · ne)
  have hσ := profile_apply (C := 2 * n * s)
    (f := fun j μ => if j < A μ then 2 * n * s else (B μ - j : ℕ) * orbitBase p (s / p) μ)
    (fun j => .ite (measurableSet_lt measurable_const measA) measurable_const (by fun_prop))
    (fun j μ => by split_ifs; exacts [by positivity, (stair j μ).1])
    (fun μ => by split_ifs; exacts [le_rfl, (stair 0 μ).2]) fun j μ => by
      split_ifs
      · rfl
      · omega
      · exact (stair _ μ).2
      by_cases ne : B μ = 0
      · simp [ne]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (base μ ne).1
  have he := profile_apply (C := 2 * n * s)
    (f := fun _ μ => if 0 < B μ then A (orbitBase p (s / p) μ) * orbitBase p (s / p) μ else 0)
    (fun _ => .ite (measurableSet_lt measurable_const measB) (by fun_prop) measurable_const)
    (fun _ μ => by split_ifs with h; exacts [(rise μ h.ne').1, le_rfl])
    (fun μ => by split_ifs with h; exacts [(rise μ h.ne').2, by positivity]) fun _ _ => le_rfl
  generalize profile _ = σ at hσ
  generalize profile _ = e at he
  refine ⟨σ, e, DigitProfile.le_def.2 fun j μ => ?_, ?_, fun j μ lt => by rw [hσ, if_pos lt],
    fun j μ lt => ⟨?_, by rw [he, if_pos lt.pos]⟩⟩
  · show (σ j μ : ℝ) ≤ 2 * n * s * digits (A + B) j μ
    rw [hσ, digits_apply count.measurable, Pi.add_apply]
    split_ifs
    · simp
    · omega
    · simpa using (stair j μ).2
    · simp [show B μ - j = 0 by omega]
  · rw [logInner_eq_deg low (count.below measB fun _ => Nat.le_add_left ..).isSupportedIn]
    refine congrArg deg (funext fun μ => ?_)
    have : {j ∈ range n | j < B μ} = range (B μ) := by
      ext j; have := le μ; simp only [mem_filter, mem_range]; omega
    simp only [he, ← sum_mul]
    rcases (B μ).eq_zero_or_pos with h | h
    · simp [h]
    · simp [digits_apply measB, apply_ite NNReal.toReal, this, h, mul_comm]
  · rw [hσ, if_neg fun h => by linarith [hA μ h.ne_zero, hB μ lt.ne_zero]]

theorem exists_test_point (hT : T ≠ 0) (hw : 2 ≤ w) (ratio : hi ≤ 2 ^ w * lo) (hp : p.Prime)
    (short : ∀ μ, B μ ≠ 0 → μ ≤ p * t) {φ : Δ → Unit → ℤ} (full : Full X (fun _ => digits (A + B)) φ)
    (balanced : IsBalanced fun d k => (φ d k : ZMod (p ^ (2 * (n * w))))) :
    ∃ u : CenteredFamily X Δ, ‖u‖ ^ 2 ≤ (2 * n * s + T) ^ 2 * deg ((A + B) ·) ∧
      ∀ (M : ℕ) (D : SampleSpace → Fin M → Δ), Uniform D → ∀ 𝔭 : HeightOneSpectrum (𝓞 F), 𝔭.point.p = p →
        M * (contactAt p (s / p) (A ·) (B ·) - (2 * n * s) ^ 2 * deg ((A + B) ·) / (2 * T) +
          ‖u‖ * ‖zeta X (fun _ => digits (A + B)) φ‖ - ⟪zeta X (fun _ => digits A) φ, u⟫) ≤
        (X.localPairingAt 𝔭).pair (CenteredFamily.pi (fun _ => zeta X (fun _ => digits B) φ) D)
          (CenteredFamily.pi (fun _ => u) D) := by
  obtain ⟨σ, e, le, contact, onA, onB⟩ := exists_test_profiles measA measB sep hA hB low hs count hp.one_lt
  have sum := digits_add_apart measA measB sep hA hB
  have one (j μ) (lt : j < A μ + B μ) : digits (A + B) j μ = 1 := (digits_apply count.measurable ..).trans (if_pos lt)
  have mass := (logInner_digits_self _).trans (count.logMass_eq low)
  have inside := count.isSupportedIn
  rw [Nat.floor_natCast] at inside
  generalize digits (A + B) = f at *
  have under {α} {c : ℝ≥0} (h : α ≤ c • f) : Full X (fun _ => α) φ := full.of_le_smul (c := c) fun _ => h
  have inner {α β} {c c' : ℝ≥0} (h : α ≤ c • f) (h' : β ≤ c' • f) :
      ⟪zeta X (fun _ => α) φ, zeta X (fun _ => β) φ⟫ = logInner α β :=
    ((under ((add_le_add h h').trans (add_smul ..).ge)).inner_zeta
      (fun _ _ _ => le_self_add) fun _ _ _ => le_add_self).trans (Fintype.sum_unique _)
  have norm {α} {c : ℝ≥0} (h : α ≤ c • f) : ‖zeta X (fun _ => α) φ‖ ^ 2 ≤ c ^ 2 * deg ((A + B) ·) := by
    rw [← EuclideanCone.inner_self, inner h h]
    refine (((full.isCompactlySupported ()).smul c).logInner_le_logInner (b := c • f)
      fun j μ => mul_le_mul' (h j μ) (h j μ)).trans_eq ?_
    rw [DigitProfile.logInner_smul_right, DigitProfile.logInner_comm, DigitProfile.logInner_smul_right, mass]
    ring
  have add {α} {c : ℝ≥0} (h : α ≤ c • f) (β γ) : logInner α (β + γ) = logInner α β + logInner α γ := by
    simpa [profileInner] using
      profileInner_add_right (b := fun _ => β) (v := fun _ => γ) (under h).isCompactlySupported
  have hx : σ + T • f ≤ (2 * n * s + T) • f := by rw [add_smul]; exact add_le_add le le_rfl
  have hf : f ≤ (1 : ℝ≥0) • f := (one_smul ..).ge
  have ha : digits A ≤ (1 : ℝ≥0) • f := by rw [one_smul, sum]; exact fun _ _ => le_self_add
  have hb : digits B ≤ (1 : ℝ≥0) • f := by rw [one_smul, sum]; exact fun _ _ => le_add_self
  refine ⟨zeta X (fun _ => σ + T • f) φ, norm hx, fun M D hD 𝔭 eq => ?_⟩
  subst eq
  have pos := hp.pos
  have cancel : 𝔭.point.p * (s / 𝔭.point.p : ℝ) = s := by field_simp
  have few (μ) : A μ + B μ ≤ n := mod_cast count.le μ
  rw [← (Full.pi fun _ : Fin M => under hb).2, ← (Full.pi fun _ : Fin M => under hx).2, zeta_apply _ _ hD,
    zeta_apply _ _ hD]
  refine le_trans ?_ (le_pairing_contact (X := X) 𝔭.point (t := s / 𝔭.point.p) (n := n) (m := n * w) (T := T)
    (x := σ + T • f) (y := σ + T • f + e) (by positivity) measA measB (by nlinarith)
    (uniformMod_of_isBalanced (φ := fun (d : Fin M → Δ) (k : Fin M × Unit) => φ (d k.1) k.2)
      ((IsBalanced.of_bijective (Equiv.curry ..).symm.bijective).comp (.piMap fun _ => balanced)) hD)
    (hasWindowModulus_of_isSupportedIn hp low (ratio.trans (by gcongr; exact_mod_cast hp.two_le))
      fun _ => (inside.smul _).of_le hx)
    (fun j μ lt => ?_) (fun j μ lt => ?_) (cancel.trans_le sep) (le_of_add_le_left <| few ·)
    (le_of_add_le_right <| few ·) fun μ ne => ⟨hB μ ne, short μ ne⟩)
  · have split : zeta X (fun _ => σ + T • f) φ = zeta X (fun _ => σ) φ ∔ T • zeta X (fun _ => f) φ := by
      have eq : (fun _ : Unit => σ + T • f) = (fun _ => σ) + T • fun _ => f :=
        funext fun _ => by rw [Pi.add_apply, Pi.smul_apply]
      have := under hx
      rw [eq] at this
      rw [eq, this.zeta_add, zeta_smul]
    have h₁ := norm_coneAdd_smul_mul_norm_le (zeta X (fun _ => σ) φ) (zeta X (fun _ => f) φ) hT
    rw [← split, ← EuclideanCone.inner_self, inner hf hf, inner le hf] at h₁
    have h₂ := add hx (digits A) (digits B)
    simp only [← sum, DigitProfile.logInner_comm (σ + T • f)] at h₂
    rw [add hf, DigitProfile.logInner_smul_right, DigitProfile.logInner_comm f σ] at h₂
    have h₃ := div_le_div_of_nonneg_right (norm le) (show (0 : ℝ) ≤ 2 * T by positivity)
    simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] at h₃
    simp only [profileInner, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
      mul_one, nsmul_eq_mul]
    rw [inner ha hx, add hb _ e, contact]
    exact mul_le_mul_of_nonneg_left (by linarith) M.cast_nonneg
  · simp [cancel, onA j μ lt, one j μ (by omega)]
  · show _ ≤ (σ j μ + T * f j μ : ℝ) ∧ (σ j μ + T * f j μ + e j μ : ℝ) ≤ _
    rw [(onB j μ lt).1, (onB j μ lt).2, one j μ (by omega), Nat.add_sub_assoc lt.le, Nat.cast_add, NNReal.coe_one]
    constructor <;> linarith

variable (X) in
theorem cost_penalisedHeight_add_contact (hT : T ≠ 0) (hw : 2 ≤ w) (ratio : hi ≤ 2 ^ w * lo) {S : Finset ℕ}
    (good : ∀ p ∈ S, p.Prime ∧ ¬(p : ℤ) ∣ discr F) (short : ∀ p ∈ S, ∀ μ, B μ ≠ 0 → μ ≤ p * t) {z : ℕ}
    (large : (∏ p ∈ S, p) * (2 * (n * w)) ≤ z) {Λ : ℝ} (h : 0 < Λ) :
    cost Λ (boxPoint X (fun _ : Unit => digits (A + B)) fun _ => z) +
        ∑ p ∈ S, Real.log p * contactAt p (s / p) (A ·) (B ·) ≤
      cost (6 * Λ) (boxPoint X (fun _ : Unit => digits A) fun _ => z) +
        cost (6 * Λ) (boxPoint X (fun _ : Unit => digits B) fun _ => z) + 768 * Λ + deg ((A + B) ·) *
        ((∑ p ∈ S, Real.log p) * (2 * n * s) ^ 2 / (2 * T) + 2 * (∑ p ∈ S, Real.log p) ^ 2 * (2 * n * s + T) ^ 2 / Λ) := by
  have pos : 0 < ∏ p ∈ S, p := prod_pos fun p mem => (good p mem).1.pos
  obtain ⟨Q, _, small, dvd⟩ : ∃ Q : ℕ, NeZero Q ∧ Q ≤ 2 ^ z ∧ ∀ p ∈ S, p ^ (2 * (n * w)) ∣ Q :=
    ⟨(∏ p ∈ S, p) ^ (2 * (n * w)), ⟨(pow_pos pos _).ne'⟩,
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos large),
      fun p mem => pow_dvd_pow_of_dvd (dvd_prod_of_mem _ mem) _⟩
  have box := full_box (X := X) fun _ : Unit => fits_of_isSupportedIn (m := z) low count.isSupportedIn ratio
    (by rw [Nat.floor_natCast]; linarith [Nat.le_mul_of_pos_left (2 * (n * w)) pos, Nat.zero_le (n * w)])
  let ψ (r : ZMod Q) (_ : Unit) : ℤ := r.val
  let φ (d : Box (fun _ : Unit => z) × ZMod Q) := Box.val d.1 + ψ d.2
  have full : Full X (fun _ => digits (A + B)) φ := box.add_fresh ψ
  have sum := digits_add_apart measA measB sep hA hB
  have split : zeta X (fun _ => digits (A + B)) φ = zeta X (fun _ => digits A) φ ∔ zeta X (fun _ => digits B) φ := by
    have eq : (fun _ : Unit => digits (A + B)) = (fun _ => digits A) + fun _ => digits B := funext fun _ => sum
    rw [eq] at full
    rw [eq, full.zeta_add]
  have each {α} (le : α ≤ digits A + digits B) : cost (3 * Λ) (zeta X (fun _ => α) φ) ≤
      cost (6 * Λ) (boxPoint X (fun _ : Unit => α) fun _ => z) + 384 * Λ := by
    rw [← sum] at le
    refine ((full.of_le fun _ => le).cost_penalisedHeight_le_box (n := fun _ => z) (b := 2) (c := 1) (by positivity)
      (fun _ => by simpa using le.trans (digits_le_one _)) (fun d k => (abs_add_le _ _).trans
        ((add_le_add (d.1.abs_val_le k) ?_).trans (two_mul _).ge)) one_pos).trans_eq ?_
    · exact (Nat.abs_cast _).trans_le (mod_cast d.2.val_lt.le.trans small)
    · simp only [Fintype.card_unit]; push_cast; ring_nf
  have key := cost_penalisedHeight_coneAdd_add_sum_log_le h (R := (2 * n * s + T) ^ 2 * deg ((A + B) ·))
    (mul_nonneg (sq_nonneg _) (Tame.deg_nonneg fun _ => Nat.cast_nonneg _))
    (zeta X (fun _ => digits A) φ) (zeta X (fun _ => digits B) φ) good
    (g := fun p => contactAt p (s / p) (A ·) (B ·) - (2 * n * s) ^ 2 * deg ((A + B) ·) / (2 * T)) fun p mem => by
      rw [← split]
      refine exists_test_point measA measB sep hA hB low hs count hT hw ratio (good p mem).1 (short p mem) full ?_
      have := ((IsBalanced.of_bijective (Equiv.funUnique Unit _).symm.bijective).comp
        (.of_surjective_addMonoidHom (ZMod.castHom (dvd p mem) (ZMod (p ^ (2 * (n * w))))).toAddMonoidHom
          (ZMod.castHom_surjective (dvd p mem)))).comp (isBalanced_snd.comp (.of_bijective
            (Equiv.prodCongrRight fun x : Box fun _ : Unit => z => Equiv.addLeft (Box.val x () : ZMod Q)).bijective))
      convert this using 1
      funext d k
      show _ = ZMod.castHom (dvd p mem) (ZMod (p ^ (2 * (n * w)))) ((Box.val d.1 () : ZMod Q) + d.2)
      rw [map_add, map_intCast]
      simp [φ, ψ]
  have fresh : cost Λ (boxPoint X (fun _ : Unit => digits (A + B)) fun _ => z) ≤
      cost Λ (zeta X (fun _ => digits (A + B)) φ) :=
    (box.cost_penalisedHeight_le_add_independent h.le ψ 0).trans_eq (by rw [EuclideanCone.zero_smul, coneAdd_zero])
  simp only [← split, mul_sub, sum_sub_distrib, ← sum_mul] at key
  linear_combination key + fresh + each (α := digits A) (fun _ _ => le_self_add) +
    each (α := digits B) fun _ _ => le_add_self

end FontaineMazurTheory.Heights
