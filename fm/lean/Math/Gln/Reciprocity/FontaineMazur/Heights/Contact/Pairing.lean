import Gln.Reciprocity.FontaineMazur.Heights.Contact.ContactIntegralBits
import Gln.Reciprocity.FontaineMazur.Heights.DigitPointLaws
import Gln.GaussianModel.AbcAndZeta.Zeta.FixedPrime.Main

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

open LatticeBox

theorem stairs_one {p e i m j : ℕ} {t μ : ℝ} (φ : Frobenius κ p) (ht : 0 < t) (γ : κ → ModP.Profile) (k)
    (mem : μ ∈ period p t e) : φ.stairs ht γ m (.replicate m i) k j μ =
      ((if e = i then m - j else 0 : ℕ) : ℝ≥0) * γ ((φ.c ^ e) k) (μ / p ^ e) := by
  induction m with
  | zero => simp [Frobenius.stairs]
  | succ m ih =>
    show φ.stairs ht γ m (.replicate m i) k j μ + φ.weightedDigits ht _ γ k j μ = _
    rw [ih, Frobenius.weightedDigits_apply_of_mem mem, ← boole_mul (j < _), ← add_mul]
    congr 1
    simp only [Multiset.coe_count, List.count_replicate, beq_iff_eq]
    norm_cast
    split_ifs <;> omega

theorem stairs_two {p e i m n j : ℕ} {t μ : ℝ} (φ : Frobenius κ p) (ht : 0 < t) (γ : κ → ModP.Profile) (k)
    (ne : i ≠ 0) (mem : μ ∈ period p t e) :
    φ.stairs ht γ (m + n) (.replicate n i ++ .replicate m 0) k j μ =
      ((if e = i then n - j else if e = 0 ∧ j < m then m + n - j else 0 : ℕ) : ℝ≥0) *
        γ ((φ.c ^ e) k) (μ / p ^ e) := by
  induction n with
  | zero =>
    refine (stairs_one φ ht γ k mem).trans ?_
    congr 2
    split_ifs <;> omega
  | succ n ih =>
    show φ.stairs ht γ (m + n) (.replicate n i ++ .replicate m 0) k j μ +
      φ.weightedDigits ht _ γ k j μ = _
    rw [ih, Frobenius.weightedDigits_apply_of_mem mem, ← boole_mul (j < Multiset.count _ _), ← add_mul]
    congr 1
    simp only [Multiset.coe_count, List.count_append, List.count_replicate, beq_iff_eq]
    norm_cast
    split_ifs <;> omega

variable (Q : ResiduePoint (𝓞 F)) {V : SampleSpace → κ → ℤ} {n m : ℕ} {t : ℝ} {A B : ℝ → ℕ} {x y : DigitProfile}
  {T : ℝ≥0} (ht : 0 < t) (measA : Measurable A) (measB : Measurable B) (few : 2 * n ≤ m)
  (hV : UniformMod (Pi.basisFun ℤ κ) (Q.p ^ (2 * m)) V) (hx : HasWindowModulus Q.p (Q.p ^ m) fun _ : κ => x)
  (low : ∀ j μ, j < A μ → 2 * n * (Q.p * t) + T ≤ x j μ)
  (high : ∀ j μ, j < B μ → (B μ - j : ℕ) * orbitBase Q.p t μ + T ≤ x j μ ∧
    y j μ ≤ (A (orbitBase Q.p t μ) + B μ - j : ℕ) * orbitBase Q.p t μ + T)
include ht measA measB few hV hx low high

theorem le_pairing_of_sort {i r s : ℕ} (hi : i ≠ 0) (hr : r ≤ n) (hs : s ≤ n) {a : κ → DigitProfile}
    (sort : ∀ k j μ, a k j μ ≠ 0 → μ ∈ period Q.p t i ∧ A (μ / Q.p ^ i) = r ∧ B μ = s ∧ j < s) :
    profileInner a (fun _ => y) ≤ (FiltrationCone.localPairing (X := X) Q).pair
      (X.digitPoint a fun o k => V o k) (X.digitPoint (fun _ => x) fun o k => V o k) := by
  classical
  have hp := Q.prime.out.one_lt
  let φ : Frobenius κ Q.p := ⟨1, hp⟩
  let U := {μ | A μ = r ∧ B (Q.p ^ i * μ) = s}
  have hU : MeasurableSet U := (measA (.singleton r)).inter (measB.comp (measurable_const_mul _) (.singleton s))
  let γ (_ : κ) := (ModP.Profile.ramp (Q.p * t).toNNReal).indicator U hU
  let δ (_ : κ) := (ModP.Profile.const T).indicator U hU
  have values {e μ} (mem : μ ∈ period Q.p t e) (on : μ / Q.p ^ e ∈ U) (k) :
      (γ k (μ / Q.p ^ e) : ℝ) = orbitBase Q.p t μ ∧ δ k (μ / Q.p ^ e) = T := by
    obtain ⟨h₁, h₂⟩ := orbitBase_mem hp ht ((mem_period hp ht).1 mem).1
    rw [← orbitBase_eq hp ht mem] at on ⊢
    simp [γ, δ, on, ModP.Profile.ramp, (ht.trans h₁).le, h₂]
  let M := List.replicate s i ++ List.replicate r 0
  have length : M.length = r + s := by simp [M, add_comm]
  have count (e) : (M : Multiset ℕ).count e = if e = i then s else if e = 0 then r else 0 := by
    simp only [M, Multiset.coe_count, List.count_append, List.count_replicate, beq_iff_eq]
    split_ifs <;> omega
  have under {K : Multiset ℕ} (le : s ≤ K.count i) : EqOneOnSupport (φ.periodDigits ht K) a := fun k j μ ne => by
    obtain ⟨mem, -, -, lt⟩ := sort k j μ ne
    obtain ⟨h, rfl⟩ := (mem_period hp ht).1 mem
    rw [φ.periodDigits_apply, if_pos ⟨h, lt.trans_le le⟩]
  have below : φ.stairs ht γ M.length M + φ.weightedDigits ht M δ ≤ fun _ => x := fun k =>
      DigitProfile.le_def.2 fun j μ => by
    by_cases ne : (φ.stairs ht γ M.length M + φ.weightedDigits ht M δ) k j μ = 0
    · exact ne.trans_le _root_.zero_le
    have one := (φ.eqOneOnSupport_stairs ht le_rfl).add (φ.eqOneOnSupport_weightedDigits ht le_rfl δ) k j μ ne
    rw [φ.periodDigits_apply] at one
    obtain ⟨above, lt⟩ := (ite_ne_right_iff.1 (one.trans_ne one_ne_zero)).1
    have mem := (mem_period hp ht).2 ⟨above, rfl⟩
    generalize periodIndex Q.p t μ = e at mem lt
    show φ.stairs ht γ M.length M k j μ + φ.weightedDigits ht M δ k j μ ≤ x j μ
    rw [length, stairs_two φ ht γ k hi mem, Frobenius.weightedDigits_apply_of_mem mem, if_pos lt]
    by_cases on : μ / Q.p ^ e ∈ U
    swap
    · simp [γ, δ, on]
    rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, (values mem on k).1, (values mem on k).2,
      NNReal.coe_natCast]
    rw [count] at lt
    split_ifs at lt with h h'
    · obtain rfl : B μ = s := by simpa [h, mul_div_cancel₀ _ (φ.pow_pos i).ne'] using on.2
      simpa only [if_pos h] using (high j μ lt).1
    · obtain rfl : A μ = r := by simpa [h'] using on.1
      obtain ⟨h₁, h₂⟩ := orbitBase_mem hp ht above
      rw [if_neg h, if_pos ⟨h', lt⟩]
      exact (add_le_add (mul_le_mul (by norm_cast; omega) h₂ (ht.trans h₁).le (by positivity)) le_rfl).trans
        (low j μ lt)
    · omega
  have moved : profileInner a (φ.stairs ht γ M.length (.replicate (r + s) i) + φ.weightedDigits ht M δ) ≤ _ :=
    (isFrobenius_intCoordinates (A := X) (κ := κ) Q).profileInner_stairs_add_le_pairing ht (γ := γ)
      (fun k μ lt => (NNReal.coe_le_coe.2 (Set.indicator_le_self ..)).trans
        (by simp [ModP.Profile.ramp, (ht.trans lt).le]))
      (by simp [length]) (by omega) hV (under (by rw [count, if_pos rfl])) (under (by simp)) hx below
  refine (profileInner_le_profileInner_of_le_on_support (fun k => ⟨s, _, mul_pos (φ.pow_pos i) ht, _,
    fun j μ ne => ⟨(sort k j μ ne).2.2.2, (sort k j μ ne).1⟩⟩) fun k j μ ne => ?_).trans moved
  obtain ⟨mem, hA, hB, lt⟩ := sort k j μ ne
  have on : μ / Q.p ^ i ∈ U := ⟨hA, by rwa [mul_div_cancel₀ _ (φ.pow_pos i).ne']⟩
  show y j μ ≤ φ.stairs ht γ M.length _ k j μ + φ.weightedDigits ht M δ k j μ
  rw [length, stairs_one φ ht γ k mem, Frobenius.weightedDigits_apply_of_mem mem, count, if_pos rfl, if_pos rfl,
    if_pos lt, ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, (values mem on k).1, (values mem on k).2,
    NNReal.coe_natCast, ← hA, ← hB, ← orbitBase_eq hp ht mem]
  exact (high j μ (hB ▸ lt)).2

theorem le_pairing_contact {t' : ℝ} (sep : Q.p * t ≤ t') (hA : ∀ μ, A μ ≤ n) (hB : ∀ μ, B μ ≤ n)
    (inside : ∀ μ, B μ ≠ 0 → μ ∈ Set.Ioc t' (Q.p * t')) :
    profileInner (fun _ : κ => digits B) (fun _ => y) ≤ (FiltrationCone.localPairing (X := X) Q).pair
      (X.digitPoint (fun _ => digits B) fun o k => V o k) (X.digitPoint (fun _ => x) fun o k => V o k) := by
  classical
  have hp := Q.prime.out.one_lt
  let φ : Frobenius κ Q.p := ⟨1, hp⟩
  have lt : t < t' := (lt_mul_of_one_lt_left ht φ.one_lt_cast).trans_le sep
  have ht' := ht.trans lt
  let sort (μ) := (periodIndex Q.p t μ, A (orbitBase Q.p t μ), B μ)
  have meas : Measurable sort := by fun_prop
  have mem (μ) (ne : B μ ≠ 0) := (mem_period hp ht).2 ⟨lt.trans (inside μ ne).1, rfl⟩
  let S := Ioc 0 (periodIndex Q.p t (Q.p * t')) ×ˢ Iic n ×ˢ Iic n
  have bounds (ν) : ν ∈ S ↔ (ν.1 ≠ 0 ∧ ν.1 ≤ periodIndex Q.p t (Q.p * t')) ∧ ν.2.1 ≤ n ∧ ν.2.2 ≤ n := by
    simp only [S, mem_product, mem_Ioc, mem_Iic, pos_iff_ne_zero]
  let b (ν : ℕ × ℕ × ℕ) := φ.weightedDigits ht' (.replicate ν.2.2 0)
    fun _ => ModP.Profile.indicator 1 _ (meas (.singleton ν))
  have b_apply (ν k j μ) : b ν k j μ = if sort μ = ν then digits B j μ else 0 := by
    obtain rfl | ne := eq_or_ne (sort μ) ν
    · by_cases h : j < B μ
      · simp [b, sort, φ.weightedDigits_replicate_apply, digits_apply measB, h, inside μ h.ne_zero, -Set.mem_Ioc]
      · simp [b, sort, φ.weightedDigits_replicate_apply, digits_apply measB, h]
    · simp [b, φ.weightedDigits_replicate_apply, ne]
  have split : ∑ ν ∈ S, b ν = fun _ => digits B := by
    ext k j μ : 3
    simp only [Finset.sum_apply, DigitProfile.sum_apply, b_apply, sum_ite_eq]
    refine ite_eq_left_iff.2 fun out => (by_contra fun ne => out ?_ : digits B j μ = 0).symm
    replace ne := ((digits_ne_zero measB).1 ne).ne_zero
    refine (bounds _).2 ⟨⟨fun (zero : periodIndex Q.p t μ = 0) => ?_, ?_⟩, hA _, hB _⟩
    · have := (mem μ ne).2
      rw [zero] at this
      linarith [(inside μ ne).1]
    · exact Nat.sub_le_sub_right (Nat.clog_mono_right _ (by gcongr; exact (inside μ ne).2)) _
  have support (ν k) : (b ν k).IsSupportedIn ν.2.2 t' (Q.p * t') := fun j μ => by
    simp +contextual [b, φ.weightedDigits_replicate_apply]
  rw [← split, profileInner_sum_left (support · · |>.isCompactlySupported ht')]
  refine le_trans (sum_le_sum fun ν hν => ?_) ((isFrobenius_intCoordinates (A := X) (κ := κ) Q).sum_pairing_le ht' S
    (fun ν h => ((bounds ν).1 h).2.2) _ (hV.mono (pow_dvd_pow _ (by omega)) .rfl) _)
  obtain ⟨⟨h₀, -⟩, h₁, h₂⟩ := (bounds ν).1 hν
  refine le_pairing_of_sort Q ht measA measB few hV hx low high h₀ h₁ h₂ fun k j μ ne => ?_
  rw [b_apply, ite_ne_right_iff, digits_ne_zero measB] at ne
  obtain ⟨rfl, lt⟩ := ne
  exact ⟨mem μ lt.ne_zero, rfl, rfl, lt⟩

end FontaineMazurTheory.Heights
