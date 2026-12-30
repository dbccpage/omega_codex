import Gln.Reciprocity.FontaineMazur.Automorphy.WhittakerFunctions.Basic
import Gln.Reciprocity.FontaineMazur.Automorphy.WhittakerFunctions.WhittakerCoefficient
import Gln.Reciprocity.FontaineMazur.Automorphy.WhittakerFunctions.Shintani
import Gln.Reciprocity.FontaineMazur.Automorphy.WhittakerFunctions.Truncation
import Gln.Reciprocity.FontaineMazur.Automorphy.CuspForms.RankinSelbergBounds
import Gln.Reciprocity.FontaineMazur.Automorphy.Poles.Places

open Filter MeasureTheory NumberField
open LocalHarmonicAnalysis.FlathNumberField (jG)

namespace FontaineMazurTheory.Automorphy

variable {K : Type} [Field K] [NumberField K] {n k N M : ℕ} {β : Place K → Fin n → ℂ} {φ : G K n → ℂ} {v : Place K}

namespace Forms

open Hecke (infinite)

private theorem isCuspidal_of_isForm (h : IsForm N β φ) (le : ∀ g, ‖φ g‖ ≤ 1) : RankinSelbergTheory.Cu fun x => φ (jG x) := by
  refine ⟨⟨h.continuous.comp LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous, fun γ g => by rw [map_mul, Bridges.jG_ratG_eq_rat, h.automorphic]⟩,
    fun g b ⟨c, lt⟩ ν E q y => ?_⟩
  refine (integral_congr_ae (.of_forall fun u => congrArg φ ?_)).trans
    ((Bridges.integral_radical_eq_constantTerm h.continuous h.automorphic le q (jG (y.1 * g))).trans
      (congrFun (h.cuspidal _ (by omega) (by omega)) _))
  exact (congrArg jG (mul_assoc u.1.1 y.1 g)).trans (map_mul ..)

variable (K) in
private theorem exists_point (hn : 0 < n) : ∃ m c : ℕ, ∀ᶠ N : ℕ in divisible, ∀ β (φ : G K n → ℂ), IsForm N β φ →
    HasOscillation N m 1 φ → (∃ g, 1 ≤ N * ‖φ g‖) →
    ∃ M > 0, M ≤ N ^ c ∧ ∃ y ∈ ball K n M, 1 ≤ N ^ c * ‖whittaker φ y‖ := by
  obtain ⟨m, visible⟩ := exists_visible_columns K hn
  obtain ⟨c, stable⟩ := exists_stable_of_large K n
  let ι := {p : ℕ × (G K n → ℂ) // 2 ≤ p.1 ∧ (RankinSelbergTheory.Cu fun x => p.2 (jG x)) ∧ HasOscillation p.1 m 1 p.2 ∧
    ∃ y ∈ ball K n (p.1 ^ c), 1 ≤ p.1 * ‖p.2 y‖}
  choose two cu osc y hy using fun i : ι => i.2
  have pos (i) := two_pos.trans_le (two i)
  obtain ⟨M, R, z, pM, pR, h⟩ := visible pos cu osc
    ⟨fun i => i.1.1 ^ c, _, y, by simpa using IsPoly.self.pow c, .self, fun i => ⟨pow_pos (pos i) c, hy i⟩⟩
  obtain ⟨e, he⟩ := (pM.add pR).exists_pow two
  use m + 2, e
  filter_upwards [stable, eventually_ge_nat 2] with N stable two β φ form osc ⟨g, big⟩
  have two' : (2 : ℝ) ≤ N := mod_cast two
  obtain ⟨-, -, γ, κ, hκ, eq⟩ := stable 2 two_pos φ 1 form.automorphic form.cuspidal (osc.of_le (by omega)) g
    (by rw [div_lt_iff₀ (by positivity)]; nlinarith)
  rw [← form.automorphic γ, eq, lines_const, (form.central _).choose_spec.2, norm_mul, (form.central _).choose_spec.1,
    one_mul] at big
  let i : ι := ⟨(N, φ), two, isCuspidal_of_isForm form osc.norm_le, osc.of_le (by omega), κ, hκ, big⟩
  have le : M i + R i ≤ N ^ e := he i
  have large : 1 ≤ R i * ‖whittaker φ (z i)‖ := columns_one form.automorphic form.continuous _ ▸ (h i).2.2
  have R0 := pos_of_mul_pos_left (one_pos.trans_le large) (norm_nonneg _)
  exact ⟨M i, (h i).1, by rify; linarith, z i, (h i).2.1, large.trans (by gcongr; linarith [(M i).cast_nonneg (α := ℝ)])⟩

private theorem eigen_whittaker {b : Fin n → ℂ} (h : IsEigenAt v b φ) (cont : Continuous φ) :
    IsEigenAt v b (whittaker φ) := by
  refine ⟨fun k hk g => by simp only [← whittaker_mul_right, h.1 k hk], fun ϖ u i hi g => ?_⟩
  simp only [← whittaker_const_mul, ← h.2 ϖ u i hi, heckeAt, finsum_mem_eq_finite_toFinset_sum _ (Hecke.finite_orbit' _)]
  rw [whittaker_sum _ fun _ _ => by fun_prop]
  simp only [whittaker_mul_right]

variable (K) in
private theorem prod_inv_norm (hM : 0 < M) :
    ∏ v ∈ Poles.above K M, ‖(M : v.adicCompletion K)‖⁻¹ = M ^ Module.finrank ℚ K := by
  have h := FinitePlace.prod_eq_inv_abs_norm (x := (M : K)) (mod_cast hM.ne')
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm] at h
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, map_natCast] at h
  rw [Finset.prod_inv_distrib, ← finprod_eq_prod_of_mulSupport_subset _ fun v hv =>
    (Poles.mem_above hM).2 (not_not.1 (mt norm_natCast_eq_one hv)), h, ← map_natCast (algebraMap ℚ K), Algebra.norm_algebraMap]
  simp

private theorem exists_split (K : Type) [Field K] [NumberField K] (N : ℕ) (hM : M ≠ 0) : ∃ M₁ M₂, M = M₁ * M₂ ∧
    ∀ v : Place K, (Divides v M₁ → Divides v N) ∧ (Divides v M₂ → ¬Divides v N) := by
  induction M using induction_on_primes with
  | zero => contradiction
  | one => exact ⟨1, 1, rfl, fun v => by simp [Poles.divides_iff, (Poles.under_prime v).ne_one]⟩
  | prime_mul p M hp ih =>
    obtain ⟨a, b, rfl, h⟩ := ih (right_ne_zero_of_mul hM)
    have key (v : Place K) (d : Divides v p) : Divides v N ↔ p ∣ N := by
      rw [Poles.divides_iff, (Nat.prime_dvd_prime_iff_eq (Poles.under_prime v) hp).1 (Poles.divides_iff.1 d)]
    by_cases d : p ∣ N
    · exact ⟨p * a, b, by ring, fun v => by have := h v; have := key v; rw [Poles.divides_mul]; tauto⟩
    · exact ⟨a, p * b, by ring, fun v => by have := h v; have := key v; rw [Poles.divides_mul]; tauto⟩

private theorem exists_removed {W : G K n → ℂ} (y : G K n) (s : Finset (Place K)) {A : Place K → ℝ} (A0 : ∀ v, 0 ≤ A v)
    (h : ∀ v ∈ s, ∀ z, component v z = 1 → ‖W (single v (component v y) * z)‖ ≤ A v * ‖W z‖) :
    ∃ z, infinite z = infinite y ∧ (∀ v ∈ s, component v z = 1) ∧ (∀ v ∉ s, component v z = component v y) ∧
      ‖W y‖ ≤ (∏ v ∈ s, A v) * ‖W z‖ := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨y, by simp⟩
  | cons v s hv ih =>
    rw [Finset.forall_mem_cons] at h
    obtain ⟨z, inf, one, same, le⟩ := ih h.2
    have here : component v ((single v (component v y))⁻¹ * z) = 1 := by simp [same v hv]
    refine ⟨_, by simp [inf], (Finset.forall_mem_cons _ _).2 ⟨here, fun w hw => ?_⟩, fun w hw => ?_, ?_⟩
    · simp [Hecke.component_single_ne (ne_of_mem_of_not_mem hw hv), one w hw]
    · rw [Finset.mem_cons, not_or] at hw
      simp [Hecke.component_single_ne hw.1, same w hw.2]
    · rw [Finset.prod_cons, mul_comm (A v), mul_assoc]
      exact le.trans (mul_le_mul_of_nonneg_left (by simpa using h.1 _ here) (Finset.prod_nonneg fun v _ => A0 v))

private theorem entry_le {y : G K n} (h : SizeLE M y.val) (v : Place K) (i j : Fin n) :
    ‖(M : v.adicCompletion K)‖ * ‖(component v y).val i j‖ ≤ 1 := by
  have := h.1 v i j
  rwa [Matrix.smul_apply, map_nsmul, nsmul_eq_mul, norm_mul] at this

private theorem sizeLE_removed {M₁ M₂ L : ℕ} {y z : G K n} (h : SizeLE (M₁ * M₂) y.val) (le : M₁ * M₂ ≤ L * M₁)
    (inf : infinite z = infinite y) (one : ∀ v, Divides v M₂ → component v z = 1)
    (same : ∀ v, ¬Divides v M₂ → component v z = component v y) : SizeLE (L * M₁) z.val := by
  refine ⟨mul_smul L M₁ z.val ▸ IsIntegral.nsmul (fun v i j => ?_) L, ?_⟩
  · rw [Matrix.smul_apply, map_nsmul]
    change ‖M₁ • (component v z).val i j‖ ≤ 1
    by_cases d : Divides v M₂
    · rw [one v d]
      exact (IsUltrametricDist.norm_nsmul_le _ _).trans ((Hecke.mem_maximalCompact_iff_integral_inv.1 (one_mem _)).1 i j)
    · simpa [same v d, norm_natCast_eq_one d] using entry_le h v i j
  · rw [archNorm_eq, show arch z.val = arch y.val from congrArg Units.val inf, ← archNorm_eq]
    exact h.2.trans (mod_cast le)

variable (K n) in
private theorem exists_point_off : ∃ C : ℕ, ∀ᶠ N : ℕ in divisible, ∀ m β (φ : G K n → ℂ), HasComplexity N m β → IsForm N β φ →
    ∀ M > 0, ∀ L ≥ M, ∀ y ∈ ball K n M, ∃ M₁, M₁ ∣ M ∧ (∀ v : Place K, Divides v M₁ → Divides v N) ∧
      ∃ z ∈ ball K n (L * M₁), ‖whittaker φ y‖ ≤ L ^ C * ‖whittaker φ z‖ := by
  have top : Tendsto (fun v : Place K => RamanujanSelberg.q v) cofinite atTop := tendsto_atTop_mono
    (fun v => Poles.q_eq v ▸ le_self_pow₀ (Nat.one_le_cast.2 (Poles.under_prime v).one_le) (Poles.inertia_pos v).ne')
    (tendsto_natCast_atTop_atTop.comp Poles.tendsto_under : Tendsto (fun v : Place K => (Poles.under v : ℝ)) _ _)
  use Module.finrank ℚ K * (3 * n ^ 2 + 4 * n + 1)
  filter_upwards [Poles.eventually_of_cofinite (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram.and
    ((top.eventually_ge_atTop (3 * n + 1)).and (top.eventually_ge_atTop (n.factorial : ℝ))))] with N good m β φ hβ form M pos L hL y hy
  obtain ⟨M₁, M₂, rfl, parts⟩ := exists_split K N pos.ne'
  obtain ⟨p₁, p₂⟩ := CanonicallyOrderedAdd.mul_pos.1 pos
  obtain ⟨z, inf, one, same, le⟩ := exists_removed (W := whittaker φ) y (Poles.above K M₂)
    (A := fun v => ‖(M₂ : v.adicCompletion K)‖⁻¹ ^ (3 * n ^ 2 + 4 * n + 1)) (fun _ => by positivity) fun v hv z hz => by
      rw [Poles.mem_above p₂] at hv
      have off := (parts v).2 hv
      obtain ⟨e, he⟩ := exists_norm_eq_pow (x := (M₂ : v.adicCompletion K)⁻¹) (by
        rwa [norm_inv, one_lt_inv₀ (norm_natCast_pos v p₂), norm_natCast_lt_one_iff])
      rw [norm_inv] at he
      have entry {y : G K n} (h : SizeLE (M₁ * M₂) y.val) (i j) : ‖(component v y).val i j‖ ≤ RamanujanSelberg.q v ^ (e + 1) := by
        rw [← he, ← one_div, le_div_iff₀' (norm_natCast_pos v p₂)]
        simpa [norm_natCast_eq_one (mt (parts v).1 off)] using entry_le h v i j
      rw [he]
      exact norm_single_mul_le (fun x g => by rw [form.automorphic.fixedBy.whittaker_upper form.continuous, psi_neg])
        (eigen_whittaker (form.eigen v off) form.continuous) (good v off).1 (good v off).2.1 (good v off).2.2
        (fun i => by nlinarith [hβ.norm_sq_lt off i, Hecke.two_le_q v]) (hβ.norm_prod off) hz e.succ_pos (entry hy.1)
        (map_inv (component v) y ▸ entry hy.2)
  simp only [Poles.mem_above p₂] at one same
  have big := hL.le.trans (Nat.le_mul_of_pos_right L p₁)
  refine ⟨M₁, dvd_mul_right .., fun v => (parts v).1, z, ⟨sizeLE_removed hy.1 big inf one same,
    sizeLE_removed hy.2 big (by simpa) (by simpa) (by simpa)⟩, le.trans ?_⟩
  rw [Finset.prod_pow, prod_inv_norm K p₂, ← pow_mul]
  gcongr
  exact (Nat.le_mul_of_pos_left M₂ p₁).trans hL

end Forms

variable (K) in
theorem exists_good_vector (hk : 0 < k) : ∃ c : ℕ, ∀ m ≥ c, ∀ᶠ N : ℕ in divisible, ∀ β : Place K → Fin k → ℂ,
    HasComplexity N m β → ∃ N' > 0, N ∣ N' ∧ N' ≤ N ^ c ∧ (∀ v : Place K, Divides v N' ↔ Divides v N) ∧
      ∃ φ, IsForm N β φ ∧ HasOscillation N' m N' φ ∧ whittaker φ 1 = 1 := by
  obtain ⟨m₀, c, point⟩ := Forms.exists_point K hk
  obtain ⟨C, remove⟩ := Forms.exists_point_off K k
  refine ⟨m₀ + (1 + 5 * c + c * C), fun m hm => ?_⟩
  filter_upwards [point, remove, eventually_ge_nat 1] with N point remove pos β hβ
  obtain ⟨φ, form, osc, big⟩ := id hβ
  obtain ⟨M, M0, le, y, hy, large⟩ := point β φ form (osc.of_le (by omega)) big
  obtain ⟨M₁, dvd, primes, z, hz, cost⟩ := remove m β φ hβ form M M0 _ le y hy
  have M₁0 := Nat.pos_of_dvd_of_pos dvd M0
  replace primes (v : Place K) (h : Divides v (N ^ c * M₁)) := (Poles.divides_mul.1 h).elim Hecke.divides_of_pow (primes v)
  replace large : 1 ≤ (N ^ (c + c * C) : ℕ) * ‖whittaker φ z‖ := by
    grw [large, cost]; push_cast; exact le_of_eq (by ring)
  have ne : 0 < ‖whittaker φ z‖ := pos_of_mul_pos_right (one_pos.trans_le large) (by positivity)
  have d : N ∣ N * (N ^ c * M₁) ^ 2 * N ^ (c + c * C) := (dvd_mul_right ..).mul_right _
  refine ⟨_, by positivity, d, ?_, fun v => ⟨fun h => ?_, (Hecke.divides_of_dvd · d)⟩, _,
    (form.mul_right fun v hv => Hecke.mem_unitsOff_of_ball hz v (mt (primes v) hv)).const_mul (whittaker φ z)⁻¹,
    (((osc.right hz).const_mul _).of_dvd (dvd_mul_right ..) (by positivity)).mono ?_, ?_⟩
  · grw [(Nat.le_of_dvd M0 dvd).trans le]
    exact le_of_eq_of_le (by ring) (Nat.pow_le_pow_right pos (Nat.le_add_left _ m₀))
  · exact (Poles.divides_mul.1 h).elim
      (fun h => (Poles.divides_mul.1 h).elim id fun h => primes v (Hecke.divides_of_pow h)) Hecke.divides_of_pow
  · rw [mul_one, norm_inv]
    exact ((inv_le_iff_one_le_mul₀ ne).2 large).trans (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (by positivity)))
  · rw [whittaker_const_mul, whittaker_mul_right, one_mul, inv_mul_cancel₀ (norm_pos_iff.1 ne)]

end FontaineMazurTheory.Automorphy
