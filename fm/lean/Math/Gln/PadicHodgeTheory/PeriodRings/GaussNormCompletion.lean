import Gln.PadicHodgeTheory.PeriodRings.WittVectorGaussValuation

open WittVector NNReal Filter Topology UniformSpace
noncomputable section
namespace PeriodRingTheory

variable (p : ℕ) [Fact p.Prime] {F S : Type} [Field F] [CommRing S] [Algebra S F] [CharP S p]
  [PerfectRing S p] {v : Valuation F ℝ≥0} (hv : v.Integers S) (ρ : Set.Ioo (0 : ℝ≥0) 1)

def B0 (_ : v.Integers S) (_ : Set.Ioo (0 : ℝ≥0) 1) : Type :=
  Localization.Away (p : WittVector p S)
deriving CommRing

instance : Algebra (WittVector p S) (B0 p hv ρ) :=
  inferInstanceAs (Algebra _ (Localization.Away (p : WittVector p S)))

instance : IsLocalization.Away (p : WittVector p S) (B0 p hv ρ) :=
  inferInstanceAs (IsLocalization.Away _ (Localization.Away (p : WittVector p S)))

def gv0 (σ : Set.Ioo (0 : ℝ≥0) 1) : Valuation (B0 p hv ρ) ℝ≥0 :=
  (WittGaussValuation.gaussValuation hv σ).extendToLocalization (S := .powers (p : WittVector p S))
    (by rintro _ ⟨n, rfl⟩; simp [Ideal.primeCompl, σ.2.1.ne']) _

instance : NormedCommRing (B0 p hv ρ) where
  __ := RingNorm.toNormedRing
    { toFun x := gv0 p hv ρ ρ x
      map_zero' := by simp
      add_le' x y := by
        norm_cast
        exact (Valuation.map_add _ x y).trans (max_le_add_of_nonneg zero_le zero_le)
      neg' x := by simp
      mul_le' x y := by simp
      eq_zero_of_map_eq_zero' x hx := by
        obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (.powers (p : WittVector p S)) x
        obtain ⟨s, n, rfl⟩ := s
        have : a = 0 := by_contra fun h => by
          simp [gv0, WittGaussValuation.gaussValuation_ne_zero hv ρ h, ρ.2.1.ne'] at hx
        simp [this] }
  mul_comm := mul_comm

def GaussNormCompletionRing : Type := Completion (B0 p hv ρ)

instance : NormedCommRing (GaussNormCompletionRing p hv ρ) := inferInstanceAs (NormedCommRing (Completion _))
instance : CompleteSpace (GaussNormCompletionRing p hv ρ) := inferInstanceAs (CompleteSpace (Completion _))

theorem norm_B0 (x : B0 p hv ρ) : ‖x‖ = gv0 p hv ρ ρ x := rfl

instance : NormMulClass (Completion (B0 p hv ρ)) where
  norm_mul x y := by
    induction x, y using Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x y => simp [← Completion.coe_mul, norm_B0]

instance : IsUltrametricDist (Completion (B0 p hv ρ)) :=
  .isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    induction x, y using Completion.induction_on₂ with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih x y =>
      simp only [← Completion.coe_add, Completion.norm_coe, norm_B0]
      exact_mod_cast Valuation.map_add _ x y

instance : NormMulClass (GaussNormCompletionRing p hv ρ) := inferInstanceAs (NormMulClass (Completion _))
instance : NormOneClass (GaussNormCompletionRing p hv ρ) :=
  ⟨(Completion.norm_coe (1 : B0 p hv ρ)).trans (by simp [norm_B0])⟩
instance : IsUltrametricDist (GaussNormCompletionRing p hv ρ) := inferInstanceAs (IsUltrametricDist (Completion _))
instance : IsDomain (GaussNormCompletionRing p hv ρ) :=
  have := NormOneClass.nontrivial (G := GaussNormCompletionRing p hv ρ)
  NoZeroDivisors.to_isDomain _

local notation "B" => GaussNormCompletionRing p hv ρ

def ιB : WittVector p S →+* B :=
  (Completion.coeRingHom (α := B0 p hv ρ)).comp (algebraMap _ _)

theorem isUnit_p_gaussCompletion : IsUnit (p : B) := by
  simpa using! (IsLocalization.Away.algebraMap_isUnit (S := B0 p hv ρ) (p : WittVector p S)).map
    (Completion.coeRingHom (α := B0 p hv ρ))

def pB : (B)ˣ := (isUnit_p_gaussCompletion p hv ρ).unit

variable {p hv ρ}

theorem norm_ιB (a : WittVector p S) : ‖ιB p hv ρ a‖ = WittGaussValuation.gaussValuation hv ρ a :=
  (Completion.norm_coe (algebraMap _ (B0 p hv ρ) a)).trans (by simp [norm_B0, gv0])

@[simp] theorem coe_pB_eq_p : (pB p hv ρ : B) = p := rfl

theorem norm_p_gaussCompletion : ‖(p : B)‖ = ρ := by
  simpa using norm_ιB (hv := hv) (ρ := ρ) (p : WittVector p S)

theorem B_induction {P : B → Prop} (x : B) (hP : IsClosed {x | P x})
    (h : ∀ (k : ℕ) a y, p ^ k * y = ιB p hv ρ a → P y) : P x := by
  refine Completion.induction_on x hP fun y => ?_
  obtain ⟨k, a, e⟩ := IsLocalization.Away.surj (p : WittVector p S) y
  refine h k a _ ?_
  simpa [mul_comm] using! congrArg (Completion.coeRingHom (α := B0 p hv ρ)) e

theorem exists_near (x : B) {ε : ℝ} (h : 0 < ε) :
    ∃ (k : ℕ) (a : WittVector p S) (y : B), p ^ k * y = ιB p hv ρ a ∧ ‖x - y‖ < ε := by
  have : x ∈ closure {y : B | ∃ k a, p ^ k * y = ιB p hv ρ a} :=
    B_induction x isClosed_closure fun k a y e => subset_closure ⟨k, a, e⟩
  obtain ⟨y, ⟨k, a, e⟩, hy⟩ := Metric.mem_closure_iff.1 this ε h
  exact ⟨k, a, y, e, by rwa [← dist_eq_norm]⟩

theorem exists_ιB_near (x : B) {ε : ℝ} (h : 0 < ε) :
    ∃ (k : ℕ) (a : WittVector p S), ‖x - (pB p hv ρ ^ k)⁻¹ * ιB p hv ρ a‖ < ε := by
  obtain ⟨k, a, y, e, hy⟩ := exists_near x h
  refine ⟨k, a, ?_⟩
  rwa [← e, ← coe_pB_eq_p, ← Units.val_pow_eq_pow_val, Units.inv_mul_cancel_left]

theorem teichmullerCoeff_map {S' : Type} [CommRing S'] [CharP S' p] [PerfectRing S' p]
    (f : S →+* S') (a : WittVector p S) (n : ℕ) :
    WittGaussValuation.teichmullerCoeff (WittVector.map f a) n = f (WittGaussValuation.teichmullerCoeff a n) := by
  apply (iterateFrobeniusEquiv S' p n).injective
  rw [WittGaussValuation.teichmullerCoeff, RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_def, ← map_pow,
    ← iterateFrobeniusEquiv_def, WittGaussValuation.teichmullerCoeff, RingEquiv.apply_symm_apply, map_coeff]

theorem exists_gaussCompletion_map {F' S' : Type} [Field F'] [CommRing S'] [Algebra S' F'] [CharP S' p]
    [PerfectRing S' p] {v' : Valuation F' ℝ≥0} (hv' : v'.Integers S') (f : S →+* S')
    (hf : ∀ x, v' (algebraMap _ _ (f x)) ≤ v (algebraMap _ _ x)) :
    ∃ g : B →+* GaussNormCompletionRing p hv' ρ, (∀ a, g (ιB p hv ρ a) = ιB p hv' ρ (WittVector.map f a)) ∧
      ∀ x, ‖g x‖ ≤ ‖x‖ := by
  let g0 : B0 p hv ρ →+* GaussNormCompletionRing p hv' ρ := IsLocalization.Away.lift (p : WittVector p S)
    (g := (ιB p hv' ρ).comp (WittVector.map f)) (by simpa using isUnit_p_gaussCompletion p hv' ρ)
  have h0 a : g0 (algebraMap _ _ a) = ιB p hv' ρ (WittVector.map f a) :=
    IsLocalization.Away.lift_eq ..
  have hle x : ‖g0 x‖ ≤ ‖x‖ := by
    obtain ⟨k, a, e⟩ := IsLocalization.Away.surj (p : WittVector p S) x
    have e1 := congrArg (fun y => ‖g0 y‖) e
    have e2 := congrArg (fun y => (gv0 p hv ρ ρ y : ℝ)) e
    simp only [map_mul, map_pow, h0, norm_mul, norm_pow, norm_ιB, map_natCast (WittVector.map f),
      WittGaussValuation.gaussValuation_p] at e1
    simp only [map_mul, map_pow, gv0, Valuation.extendToLocalization_apply_map_apply,
      WittGaussValuation.gaussValuation_p, NNReal.coe_mul, NNReal.coe_pow] at e2
    refine le_of_mul_le_mul_right ?_ (pow_pos (show (0 : ℝ) < ρ from ρ.2.1) k)
    rw [e1, norm_B0, gv0, e2, NNReal.coe_le_coe, WittGaussValuation.gaussValuation_le_iff]
    refine fun n => le_trans ?_ (WittGaussValuation.gaussTerm_le hv ρ a n)
    simp only [WittGaussValuation.gaussTerm, teichmullerCoeff_map]
    gcongr
    exact hf _
  have hc : Continuous g0 := AddMonoidHomClass.continuous_of_bound _ 1 (by simpa using hle)
  refine ⟨Completion.extensionHom g0 hc, fun a => (Completion.extensionHom_coe ..).trans (h0 a),
    fun x => Completion.induction_on x (isClosed_le
      (Completion.continuous_extension (f := g0)).norm continuous_norm) fun y => ?_⟩
  exact (congrArg _ (Completion.extensionHom_coe g0 hc y)).trans_le
    ((hle y).trans (Completion.norm_coe y).ge)

theorem gaussCompletion_ringHom_ext {T : Type} [Ring T] [TopologicalSpace T] [T2Space T] {f g : B →+* T}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ a, f (ιB p hv ρ a) = g (ιB p hv ρ a)) :
    f = g := by
  ext x
  refine B_induction x (isClosed_eq hf hg) fun k a y e => ?_
  have hu : IsUnit ((p : T) ^ k) := by simpa using ((isUnit_p_gaussCompletion p hv ρ).pow k).map f
  refine hu.mul_left_cancel ?_
  simpa [← e] using h a

variable (p hv ρ) in
theorem exists_fr : ∃ f : B →+* B, (∀ a, f (ιB p hv ρ a) = ιB p hv ρ (frobenius a)) ∧
    ∀ x, ‖f x‖ ≤ ‖x‖ := by
  simpa only [← frobenius_eq_map_frobenius] using exists_gaussCompletion_map (ρ := ρ) (hv := hv) hv
    (_root_.frobenius S p) fun x => by
      rw [frobenius_def, map_pow, map_pow]
      exact pow_le_of_le_one zero_le (hv.map_le_one x) (Fact.out : p.Prime).ne_zero

def fr : B →+* B := (exists_fr p hv ρ).choose

theorem fr_ιB (a : WittVector p S) : fr (ιB p hv ρ a) = ιB p hv ρ (frobenius a) :=
  (exists_fr p hv ρ).choose_spec.1 a

theorem norm_fr_le (x : B) : ‖fr x‖ ≤ ‖x‖ := (exists_fr p hv ρ).choose_spec.2 x

theorem norm_fr_iterate_le (n : ℕ) (x : B) : ‖fr^[n] x‖ ≤ ‖x‖ := by
  induction n with
  | zero => rfl
  | succ n ih => exact Function.iterate_succ_apply' fr n x ▸ (norm_fr_le _).trans ih

theorem continuous_of_le {T : Type} [NormedRing T] {f : B →+* T} (h : ∀ x, ‖f x‖ ≤ ‖x‖) :
    Continuous f := AddMonoidHomClass.continuous_of_bound _ 1 (by simpa using h)

theorem continuous_fr : Continuous (fr : B →+* B) := continuous_of_le norm_fr_le

theorem le_of_le_ιB {f g : B → ℝ≥0} (hf : Continuous f) (hg : Continuous g)
    (hf' : ∀ k x, f (p ^ k * x) = ρ.1 ^ k * f x) (hg' : ∀ k x, g (p ^ k * x) = ρ.1 ^ k * g x)
    (h : ∀ a, f (ιB p hv ρ a) ≤ g (ιB p hv ρ a)) (x : B) : f x ≤ g x :=
  B_induction x (isClosed_le hf hg) fun k a y e =>
    le_of_mul_le_mul_left (by rw [← hf', ← hg', e]; exact h a) (pow_pos ρ.2.1 k)

variable (v) in
def valuationRpow (P : ℝ) : Valuation F ℝ≥0 :=
  v.map ⟨⟨(· ^ max P 1), zero_rpow (by positivity)⟩, one_rpow _, fun _ _ => mul_rpow⟩
    fun _ _ h => rpow_le_rpow h (by positivity)

omit [CharP S p] [PerfectRing S p] in
variable (hv) in
include hv in
theorem integers_vpow (P : ℝ) : (valuationRpow v P).Integers S :=
  ⟨hv.1, fun x => rpow_le_one (hv.2 x) (by positivity),
    fun _ h => hv.3 (not_lt.1 fun h' => h.not_gt (one_lt_rpow h' (by positivity)))⟩

theorem exists_nrm : ∃ N : ℝ → Valuation B ℝ≥0,
    (∀ x, N 1 x = ‖x‖₊) ∧ (∀ P, 1 ≤ P → N P p = ρ) ∧
    (∀ P, 1 ≤ P → ∀ s : S, N P (ιB p hv ρ (teichmuller p s)) = v (algebraMap _ _ s) ^ P) ∧
    (∀ P, 1 ≤ P → ∀ s a, N P (ιB p hv ρ (teichmuller p s + a * (p : WittVector p S))) =
      max (v (algebraMap _ _ s) ^ P) (ρ * N P (ιB p hv ρ a))) ∧
    (∀ P Q, 1 ≤ P → P ≤ Q → ∀ x, N Q x ≤ N P x) ∧ (∀ P, 1 ≤ P → ∀ x, N P (fr x) = N (p * P) x) ∧
    (∀ P, 1 ≤ P → ∀ x, N P x = 0 → x = 0) ∧
    ∀ P Q s, 1 ≤ P → 1 ≤ Q → 0 ≤ s → s ≤ 1 → ∀ x,
      N (s * P + (1 - s) * Q) x ≤ N P x ^ s * N Q x ^ (1 - s) := by
  have hp : (1 : ℝ) ≤ p := by simpa using (Fact.out : p.Prime).one_le
  have hρ := ρ.2.1.ne'
  have anti {P Q : ℝ} (hP : 1 ≤ P) (h : P ≤ Q) (s : S) :
      v (algebraMap _ _ s) ^ Q ≤ v (algebraMap _ _ s) ^ P :=
    Real.rpow_le_rpow_of_exponent_ge' (NNReal.coe_nonneg _) (hv.2 s) (by linarith) h
  choose g hg hle using fun P => exists_gaussCompletion_map (p := p) (ρ := ρ) (hv := hv) (integers_vpow hv P)
    (RingHom.id S) fun x => (anti le_rfl (le_max_right P 1) x).trans (rpow_one _).le
  let N (P : ℝ) : Valuation B ℝ≥0 :=
    { toFun x := ‖g P x‖₊
      map_zero' := by simp
      map_one' := by simp
      map_mul' := by simp
      map_add_le_max' x y := by simpa using IsUltrametricDist.nnnorm_add_le_max (g P x) (g P y) }
  have hc P : Continuous (N P) := (continuous_of_le (hle P)).nnnorm
  have hι P a : N P (ιB p hv ρ a) = WittGaussValuation.gaussValuation (integers_vpow hv P) ρ a :=
    NNReal.eq (show ‖g P _‖ = _ by simp [hg, norm_ιB])
  have hNp P : N P p = ρ := by simpa using hι P p
  have hk P k x : N P (p ^ k * x) = ρ.1 ^ k * N P x := by rw [map_mul, map_pow, hNp]
  have hvp {P : ℝ} (hP : 1 ≤ P) x : valuationRpow v P x = v x ^ P := congrArg (v x ^ ·) (max_eq_left hP)
  have term {P : ℝ} (hP : 1 ≤ P) a n :
      v (algebraMap _ _ (WittGaussValuation.teichmullerCoeff a n)) ^ P * ρ.1 ^ n ≤ N P (ιB p hv ρ a) := by
    rw [hι, ← hvp hP]
    exact WittGaussValuation.gaussTerm_le _ ρ a n
  have le {P : ℝ} (hP : 1 ≤ P) {a r}
      (h : ∀ n, v (algebraMap _ _ (WittGaussValuation.teichmullerCoeff a n)) ^ P * ρ.1 ^ n ≤ r) :
      N P (ιB p hv ρ a) ≤ r := by
    rw [hι, WittGaussValuation.gaussValuation_le_iff]
    simpa only [WittGaussValuation.gaussTerm, hvp hP] using h
  have h1 x : N 1 x = ‖x‖₊ := by
    refine le_antisymm (hle 1 x) (le_of_le_ιB continuous_nnnorm (hc 1) (fun k x => ?_) (hk 1)
      (fun a => ?_) x)
    · exact NNReal.eq (by simp [norm_p_gaussCompletion])
    · refine (NNReal.eq (n := ‖ιB p hv ρ a‖₊) (norm_ιB a)).trans_le ((WittGaussValuation.gaussValuation_le_iff ..).2 fun n => ?_)
      simpa using term le_rfl a n
  have hfr a n : v (algebraMap _ _ (WittGaussValuation.teichmullerCoeff (frobenius (p := p) a) n : S)) =
      v (algebraMap _ _ (WittGaussValuation.teichmullerCoeff a n)) ^ (p : ℝ) := by
    simp [frobenius_eq_map_frobenius, teichmullerCoeff_map, frobenius_def]
  have cvx P Q s (hP : 1 ≤ P) (hQ : 1 ≤ Q) (h0 : 0 ≤ s) (hs : s ≤ 1) x :
      N (s * P + (1 - s) * Q) x ≤ N P x ^ s * N Q x ^ (1 - s) := by
    have h0' := sub_nonneg.2 hs
    have e (r : ℝ≥0) : r = r ^ s * r ^ (1 - s) := by rw [← rpow_add_of_nonneg _ h0 h0']; simp
    refine le_of_le_ιB (hc _) (g := fun x => N P x ^ s * N Q x ^ (1 - s))
      (((continuous_rpow_const h0).comp (hc P)).mul ((continuous_rpow_const h0').comp (hc Q)))
      (hk _) (fun k x => ?_)
      (fun a => le (by nlinarith) fun n => ?_) x
    · simp only [hk, mul_rpow]
      rw [mul_mul_mul_comm, ← e]
    · rw [e (ρ.1 ^ n), rpow_add_of_nonneg _ (by positivity) (by positivity), mul_comm s,
        mul_comm (1 - s), rpow_mul, rpow_mul, mul_mul_mul_comm, ← mul_rpow, ← mul_rpow]
      gcongr <;> apply term <;> assumption
  have mono P Q (hP : 1 ≤ P) (h : P ≤ Q) x : N Q x ≤ N P x :=
    le_of_le_ιB (hc Q) (hc P) (hk Q) (hk P)
      (fun a => le (hP.trans h) fun n => (mul_le_mul_left (anti hP h _) _).trans (term hP a n)) x
  refine ⟨N, h1, fun P _ => hNp P, fun P hP s => by simp [hι, hvp hP], fun P hP s a => by
    rw [hι, hι, WittGaussValuation.gaussValuation_add_mul, hvp hP], mono, fun P hP x => ?_, fun P hP x hx => ?_, cvx⟩
  · have hk' k x : N P (fr (p ^ k * x)) = ρ.1 ^ k * N P (fr x) := by simp [hNp]
    have hP' : 1 ≤ p * P := by nlinarith
    have hc' := (hc P).comp continuous_fr
    refine (le_of_le_ιB hc' (hc _) hk' (hk _) (fun a => ?_) x).antisymm
      (le_of_le_ιB (hc _) hc' (hk _) hk' (fun a => le hP' fun n => ?_) x)
    · rw [Function.comp, fr_ιB]
      exact le hP fun n => by simpa only [hfr, rpow_mul] using term hP' a n
    · simpa only [hfr, rpow_mul, Function.comp, fr_ιB] using term hP (frobenius a) n
  · by_contra h0
    obtain ⟨k, a, y, e, hy⟩ := exists_near x (norm_pos_iff.2 h0)
    have hlt : N 1 (p ^ k * (y - x)) < N 1 (ιB p hv ρ a) := by
      rw [← e, hk, hk, Valuation.map_eq_of_sub_lt (N 1) (x := x) (y := y)] <;>
        simpa [h1, ← NNReal.coe_lt_coe, norm_sub_rev, pow_pos, ρ.2.1] using hy
    refine hlt.not_ge (le le_rfl fun n => ?_)
    have hs : ∀ᶠ s in 𝓝[>] (0 : ℝ), v (algebraMap _ _ (WittGaussValuation.teichmullerCoeff a n)) ^
        (s * P + (1 - s) * 1) * ρ.1 ^ n ≤ N 1 (p ^ k * (y - x)) := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
      have hQ : 1 ≤ s * P + (1 - s) * 1 := by nlinarith [hs.1]
      have hx' := cvx P 1 s hP le_rfl hs.1.le hs.2.le x
      rw [hx, zero_rpow hs.1.ne', zero_mul, nonpos_iff_eq_zero] at hx'
      refine (term hQ a n).trans (le_trans ?_ (mono _ _ le_rfl hQ _))
      rw [← e, hk, hk]
      gcongr
      simpa only [hx', sub_add_cancel, max_eq_left zero_le] using
        (N (s * P + (1 - s) * 1)).map_add (y - x) x
    refine le_of_tendsto (Tendsto.mul_const _ (tendsto_nhdsWithin_of_tendsto_nhds ?_)) hs
    refine tendsto_const_nhds.nnrpow (Continuous.tendsto' (by fun_prop) _ _ (by simp)) (by simp)

theorem fr_injective : Function.Injective (fr : B →+* B) := by
  obtain ⟨N, -, -, -, -, -, h1, h2, -⟩ := exists_nrm (p := p) (hv := hv) (ρ := ρ)
  refine (injective_iff_map_eq_zero _).2 fun x hx => h2 (p * 1) ?_ x ?_
  · simpa using (Fact.out : p.Prime).one_le
  · rw [← h1 1 le_rfl, hx, map_zero]

theorem exists_cut (k : ℕ) (a : WittVector p S) : ∃ a' : WittVector p S,
    a = ∑ i ∈ Finset.range k, teichmuller p (WittGaussValuation.teichmullerCoeff a i) * p ^ i + a' * p ^ k ∧
      ∀ n, WittGaussValuation.teichmullerCoeff a' n = WittGaussValuation.teichmullerCoeff a (n + k) := by
  induction k with
  | zero => exact ⟨a, by simp⟩
  | succ k ih =>
    obtain ⟨a', e, h⟩ := ih
    obtain ⟨c, a'', rfl⟩ := WittGaussValuation.exists_eq_teichmuller_add_mul a'
    refine ⟨a'', ?_, fun n => by simpa [add_assoc, add_comm 1] using h (n + 1)⟩
    have : c = WittGaussValuation.teichmullerCoeff a k := by simpa using h 0
    rw [Finset.sum_range_succ, ← this]
    linear_combination e

theorem norm_ιB_le (a : WittVector p S) : ‖ιB p hv ρ a‖ ≤ 1 :=
  (norm_ιB a).trans_le (WittGaussValuation.gaussSup_le_one hv ρ.2.2 a)

theorem fr_iterate_teich (n : ℕ) (s : S) :
    fr^[n] (ιB p hv ρ (teichmuller p s)) = ιB p hv ρ (teichmuller p (s ^ p ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, fr_ιB, frobenius_eq_map_frobenius, map_teichmuller,
      frobenius_def, ← pow_mul, pow_succ]

theorem fr_iterate_p_mul (n k : ℕ) (x : B) :
    (fr : B →+* B)^[n] ((p : B) ^ k * x) = (p : B) ^ k * fr^[n] x := by
  simp [← RingHom.coe_pow]

theorem exists_cut_le {k : ℕ} {a : WittVector p S} {y : B} (e : p ^ k * y = ιB p hv ρ a)
    (hy : ‖y‖ ≤ 1) : ∃ a' : WittVector p S,
      (∀ n, WittGaussValuation.teichmullerCoeff a' n = WittGaussValuation.teichmullerCoeff a (n + k)) ∧
        ∀ n, ‖fr^[n] (y - ιB p hv ρ a')‖ ≤ ρ ^ (p ^ n - 1) := by
  obtain ⟨a', ea, h⟩ := exists_cut k a
  refine ⟨a', h, fun n => ?_⟩
  have hρ : (0 : ℝ) < ρ := ρ.2.1
  have e2 : p ^ k * (y - ιB p hv ρ a') = ∑ i ∈ Finset.range k,
      p ^ i * ιB p hv ρ (teichmuller p (WittGaussValuation.teichmullerCoeff a i)) := by
    rw [mul_sub, e, congrArg (ιB p hv ρ) ea]
    simp [mul_comm]
  refine le_of_mul_le_mul_left ?_ (pow_pos hρ k)
  rw [← norm_p_gaussCompletion (p := p) (hv := hv), ← norm_pow, ← norm_mul, ← fr_iterate_p_mul, e2,
    ← RingHom.coe_pow, map_sum, norm_pow, norm_p_gaussCompletion]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
  have h1 : (v (algebraMap _ _ (WittGaussValuation.teichmullerCoeff a i)) : ℝ) * ρ ^ i ≤ ρ ^ k := by
    refine le_trans (b := ‖ιB p hv ρ a‖) (norm_ιB (hv := hv) (ρ := ρ) a ▸
      NNReal.coe_le_coe.2 (WittGaussValuation.gaussTerm_le hv ρ a i)) ?_
    rw [← e, norm_mul, norm_pow, norm_p_gaussCompletion]
    exact mul_le_of_le_one_right (by positivity) hy
  have h2 : (v (algebraMap _ _ (WittGaussValuation.teichmullerCoeff a i)) : ℝ) ≤ ρ :=
    le_of_mul_le_mul_right (h1.trans (pow_succ' (ρ : ℝ) i ▸
      pow_le_pow_of_le_one hρ.le ρ.2.2.le (Finset.mem_range.1 hi))) (pow_pos hρ i)
  rw [RingHom.coe_pow, fr_iterate_p_mul, fr_iterate_teich, norm_mul, norm_pow, norm_p_gaussCompletion, norm_ιB,
    WittGaussValuation.gaussValuation_teichmuller, map_pow, map_pow, NNReal.coe_pow,
    ← mul_pow_sub_one (pow_ne_zero n (Fact.out : p.Prime).ne_zero), ← mul_assoc, mul_comm (_ ^ i)]
  gcongr

def Eig (h : ℕ) (a : ℤ) (x : B) : Prop := fr^[h] x = (pB p hv ρ ^ a : (B)ˣ) * x

theorem Eig.eq_zero {h : ℕ} {a : ℤ} {x : B} (hx : Eig h a x) (ha : a < 0) : x = 0 := by
  obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat ha.le
  have e : (p : B) ^ n * fr^[h] x = x := by
    rw [hx, zpow_neg, zpow_natCast, ← coe_pB_eq_p, ← Units.val_pow_eq_pow_val, Units.mul_inv_cancel_left]
  have h1 : (ρ : ℝ) ^ n < 1 := pow_lt_one₀ (NNReal.coe_nonneg _) ρ.2.2 (by omega)
  have h2 : ‖x‖ ≤ ρ ^ n * ‖x‖ := by
    conv_lhs => rw [← e, norm_mul, norm_pow, norm_p_gaussCompletion]
    gcongr
    exact norm_fr_iterate_le h x
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg x])

theorem Eig.mul {h : ℕ} {a b : ℤ} {x y : B} (hx : Eig h a x) (hy : Eig h b y) :
    Eig h (a + b) (x * y) := by
  rw [Eig, iterate_map_mul, hx, hy, zpow_add, Units.val_mul]
  ring

theorem exists_of_fixed {h : ℕ} (hh : 0 < h)
    (hS : ∀ s : S, v (algebraMap _ _ (s ^ p ^ h - s)) < 1 →
      ∃ s', s' ^ p ^ h = s' ∧ v (algebraMap _ _ (s - s')) < 1) {x : B} (hx : fr^[h] x = x)
    (h1 : ‖x‖ ≤ 1) :
    ∃ a : WittVector p S, (∀ n, a.coeff n ^ p ^ h = a.coeff n) ∧ x = ιB p hv ρ a := by
  have hρ : (0 : ℝ) < ρ := ρ.2.1
  have hρ1 : (ρ : ℝ) < 1 := ρ.2.2
  have tri {x y z : B} (h1 : ‖x - y‖ ≤ ρ) (h2 : ‖y - z‖ ≤ ρ) : ‖x - z‖ ≤ ρ :=
    sub_add_sub_cancel x y z ▸ (IsUltrametricDist.norm_add_le_max ..).trans (max_le h1 h2)
  have frs {x y : B} (hx : fr^[h] x = x) (h1 : ‖x - y‖ ≤ ρ) n : ‖x - fr^[h * n] y‖ ≤ ρ := by
    rw [← Function.iterate_fixed hx n, ← Function.iterate_mul, ← iterate_map_sub]
    exact (norm_fr_iterate_le ..).trans h1
  have tei (s s' : S) : ‖ιB p hv ρ (teichmuller p s) - ιB p hv ρ (teichmuller p s')‖ ≤ ρ ↔
      v (algebraMap _ _ (s - s')) ≤ ρ := by
    obtain ⟨c, b, e⟩ := WittGaussValuation.exists_eq_teichmuller_add_mul (teichmuller p s - teichmuller p s')
    obtain rfl : s - s' = c := by
      have := congrArg constantCoeff e
      simp only [map_sub, map_add, map_mul, map_natCast] at this
      simpa using this
    rw [← map_sub, e, norm_ιB, WittGaussValuation.gaussValuation_add_mul, NNReal.coe_le_coe, max_le_iff]
    exact and_iff_left (mul_le_of_le_one_right' (WittGaussValuation.gaussSup_le_one hv ρ.2.2 b))
  have step (x : {x : B // fr^[h] x = x ∧ ‖x‖ ≤ 1}) :
      ∃ (s : S) (y : {x : B // fr^[h] x = x ∧ ‖x‖ ≤ 1}), s ^ p ^ h = s ∧
        x.1 = ιB p hv ρ (teichmuller p s) + p * y.1 := by
    obtain ⟨x, hx, h1⟩ := x
    obtain ⟨k, a, y, e, hy⟩ := exists_near x hρ
    obtain ⟨a', -, ha⟩ := exists_cut_le e (sub_add_cancel y x ▸
      (IsUltrametricDist.norm_add_le_max ..).trans
        (max_le (norm_sub_rev x y ▸ (hy.trans hρ1).le) h1))
    obtain ⟨c, b, rfl⟩ := WittGaussValuation.exists_eq_teichmuller_add_mul a'
    have h2 : ‖x - ιB p hv ρ (teichmuller p (c ^ p ^ (h * 1)))‖ ≤ ρ := by
      refine tri (frs hx hy.le 1) (tri ((iterate_map_sub (fr : B →+* B) _ _ _ ▸ ha (h * 1)).trans
        (pow_le_of_le_one hρ.le hρ1.le (Nat.sub_ne_zero_of_lt
          (Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt)))) ?_)
      rw [← fr_iterate_teich, ← iterate_map_sub]
      refine (norm_fr_iterate_le ..).trans ?_
      simpa [norm_p_gaussCompletion, hρ] using norm_ιB_le b
    generalize c ^ p ^ (h * 1) = s at h2
    have h3 n := fr_iterate_teich (hv := hv) (ρ := ρ) _ s ▸ frs hx h2 n
    obtain ⟨s', hs, hs'⟩ := hS s (((tei _ _).1 (tri (norm_sub_rev x _ ▸ mul_one h ▸ h3 1) h2)).trans_lt
      ρ.2.2)
    obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one ρ.2.1 hs'
    have hsn : s' ^ p ^ (h * n) = s' := by
      simpa [pow_iterate, pow_mul] using Function.iterate_fixed (f := fun x : S => x ^ p ^ h) hs n
    have h4 := tri (h3 n) ((tei _ s').2 (by
      rw [← hsn, ← sub_pow_char_pow, map_pow, map_pow]
      exact (pow_le_pow_of_le_one zero_le hs'.le ((Nat.le_mul_of_pos_left n hh).trans
        (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)).trans hn.le))
    obtain ⟨z, hz⟩ := (isUnit_p_gaussCompletion p hv ρ).dvd (a := x - ιB p hv ρ (teichmuller p s'))
    refine ⟨s', ⟨z, (isUnit_p_gaussCompletion p hv ρ).mul_left_cancel ?_, by simpa [hz, norm_p_gaussCompletion, hρ] using h4⟩, hs,
      by simp [← hz]⟩
    rw [← pow_one (p : B), ← fr_iterate_p_mul, pow_one, ← hz, iterate_map_sub, hx, fr_iterate_teich, hs]
  choose s y hs e using step
  let a : WittVector p S := mk p fun n => s (y^[n] ⟨x, hx, h1⟩) ^ p ^ n
  have ha n : WittGaussValuation.teichmullerCoeff a n = s (y^[n] ⟨x, hx, h1⟩) :=
    (iterateFrobeniusEquiv S p n).symm_apply_apply _
  refine ⟨a, fun n => by simp only [a, coeff_mk]; rw [pow_right_comm, hs],
    eq_of_norm_sub_le_zero (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1)
      fun n => ?_)⟩
  obtain ⟨a', ea, -⟩ := exists_cut n a
  have ex : x = ιB p hv ρ (∑ i ∈ Finset.range n, teichmuller p (WittGaussValuation.teichmullerCoeff a i) * p ^ i) +
      p ^ n * (y^[n] ⟨x, hx, h1⟩).1 := by
    clear ea
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, map_mul, map_pow, map_natCast, ha,
        Function.iterate_succ_apply']
      linear_combination ih + p ^ n * e (y^[n] ⟨x, hx, h1⟩)
  rw [show x - ιB p hv ρ a = p ^ n * ((y^[n] ⟨x, hx, h1⟩).1 + -ιB p hv ρ a') by
    rw [congrArg (ιB p hv ρ) ea, map_add, map_mul, map_pow, map_natCast]
    linear_combination ex, norm_mul, norm_pow, norm_p_gaussCompletion]
  exact mul_le_of_le_one_right (by positivity) ((IsUltrametricDist.norm_add_le_max ..).trans
    (max_le (y^[n] ⟨x, hx, h1⟩).2.2 (by simpa using norm_ιB_le a')))

theorem Eig.exists_of_zero {h : ℕ} (hh : 0 < h) {x : B} (hx : Eig h 0 x)
    (hS : ∀ s : S, v (algebraMap _ _ (s ^ p ^ h - s)) < 1 →
      ∃ s', s' ^ p ^ h = s' ∧ v (algebraMap _ _ (s - s')) < 1) :
    ∃ (k : ℕ) (a : WittVector p S), (∀ n, a.coeff n ^ p ^ h = a.coeff n) ∧
      (p : B) ^ k * x = ιB p hv ρ a := by
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg ρ) ρ.2.2).mul_const
    ‖x‖).eventually_le_const (show 0 * ‖x‖ < 1 by simp) |>.exists
  exact ⟨k, exists_of_fixed hh hS (by rw [fr_iterate_p_mul, hx]; simp)
    (by simpa [norm_p_gaussCompletion] using hk)⟩

variable (p hv ρ) in
def Bpp (T : Subring S) : Set B :=
  closure {x | ∃ (k : ℕ) (a : WittVector p S),
    (∀ n, a.coeff n ∈ T ∧ v (algebraMap _ _ (a.coeff n)) < 1) ∧ (p : B) ^ k * x = ιB p hv ρ a}

variable (p hv) in
def WittMaximalIdealPart (T : Subring S) : AddSubgroup (WittVector p S) :=
  (WittVector.map T.subtype).range.toAddSubgroup ⊓ (RingHom.ker (WittVector.map (Ideal.Quotient.mk
    (⟨((v.comap (algebraMap S F)).ltAddSubgroup 1).toAddSubmonoid, fun c x (h : _ < _) =>
      ((v.comap _).map_mul c x).trans_lt
        (mul_lt_one_of_nonneg_of_lt_one_right (hv.2 c) zero_le h)⟩ :
        Ideal S)))).toAddSubgroup

omit [CharP S p] [PerfectRing S p] in
theorem mem_wittMaximal_iff_coeff {T : Subring S} {a : WittVector p S} :
    a ∈ WittMaximalIdealPart p hv T ↔ ∀ n, a.coeff n ∈ T ∧ v (algebraMap _ _ (a.coeff n)) < 1 := by
  rw [forall_and]
  refine and_congr ⟨?_, fun h => ⟨mk p fun n => ⟨_, h n⟩, rfl⟩⟩ ?_
  · rintro ⟨b, rfl⟩ n
    exact (b.coeff n).2
  · exact (WittVector.map_eq_zero_iff ..).trans (forall_congr' fun n => Ideal.Quotient.eq_zero_iff_mem)

theorem mem_Wm' {T : Subring S} (hT : ∀ x, x ^ p ∈ T → x ∈ T) {a : WittVector p S} :
    a ∈ WittMaximalIdealPart p hv T ↔ ∀ n, WittGaussValuation.teichmullerCoeff a n ∈ T ∧
      v (algebraMap _ _ (WittGaussValuation.teichmullerCoeff a n)) < 1 := by
  have hT' n x : x ^ p ^ n ∈ T → x ∈ T := by
    induction n generalizing x with
    | zero => simp
    | succ n ih => exact fun h => hT _ (ih _ (by rwa [← pow_mul, ← pow_succ']))
  refine mem_wittMaximal_iff_coeff.trans (forall_congr' fun n => ?_)
  rw [← (iterateFrobeniusEquiv S p n).apply_symm_apply (a.coeff n), iterateFrobeniusEquiv_def,
    map_pow, map_pow, pow_lt_one_iff (pow_ne_zero n (Fact.out : p.Prime).ne_zero)]
  exact and_congr_left' ⟨hT' n _, fun h => pow_mem h _⟩

variable (p hv ρ) in
def WittMaximalIdealSubgroup (T : Subring S) : AddSubgroup B where
  carrier := {x | ∃ k, ∃ a ∈ WittMaximalIdealPart p hv T, (p : B) ^ k * x = ιB p hv ρ a}
  zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
  neg_mem' := fun ⟨k, a, h, e⟩ => ⟨k, -a, neg_mem h, by simp [e]⟩
  add_mem' := fun ⟨k, a, h, e⟩ ⟨l, b, h', e'⟩ => ⟨k + l, p ^ l • a + p ^ k • b,
    add_mem (nsmul_mem h _) (nsmul_mem h' _), by simp [← e, ← e']; ring⟩

theorem mem_Bpp {T : Subring S} {x : B} :
    x ∈ Bpp p hv ρ T ↔ x ∈ (WittMaximalIdealSubgroup p hv ρ T).topologicalClosure := by
  simp only [Bpp, ← mem_wittMaximal_iff_coeff (hv := hv)]
  rfl

theorem teichmuller_mem_wittMaximal {T : Subring S} {s : S} (h : s ∈ T ∧ v (algebraMap _ _ s) < 1) :
    teichmuller p s ∈ WittMaximalIdealPart p hv T :=
  mem_wittMaximal_iff_coeff.2 fun n => by cases n <;> simp [h, teichmuller_coeff_pos]

theorem tendsto_fr_teich {s : S} (h : v (algebraMap _ _ s) < 1) :
    Tendsto (fun n => fr^[n] (ιB p hv ρ (teichmuller p s))) atTop (𝓝 0) := by
  simp only [fr_iterate_teich, map_pow]
  exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by simpa [norm_ιB] using h)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt)

theorem mem_Bpp_top {x : B} : x ∈ Bpp p hv ρ ⊤ ↔ Tendsto (fun n => fr^[n] x) atTop (𝓝 0) := by
  have hρ : (0 : ℝ) < ρ := ρ.2.1
  have near {x : B} (h : ∀ ε > 0, ∃ y, Tendsto (fun n => fr^[n] y) atTop (𝓝 0) ∧ ‖x - y‖ < ε) :
      Tendsto (fun n => fr^[n] x) atTop (𝓝 0) := by
    refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨y, hy, hxy⟩ := h ε hε
    filter_upwards [NormedAddGroup.tendsto_nhds_zero.1 hy ε hε] with n hn
    rw [← sub_add_cancel x y, iterate_map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
      (max_lt ((norm_fr_iterate_le ..).trans_lt hxy) hn)
  have cut m a : ‖ιB p hv ρ a - ιB p hv ρ (∑ i ∈ Finset.range m,
      p ^ i • teichmuller p (WittGaussValuation.teichmullerCoeff a i))‖ ≤ ρ ^ m := by
    obtain ⟨a', e, -⟩ := exists_cut m a
    rw [congrArg (ιB p hv ρ) e]
    simpa [mul_comm, norm_p_gaussCompletion, hρ] using norm_ιB_le a'
  rw [mem_Bpp]
  refine ⟨fun h => near fun ε hε => ?_, fun h => Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  · obtain ⟨y, ⟨k, a, ha, e⟩, hy⟩ := Metric.mem_closure_iff.1 h ε hε
    refine ⟨y, ?_, by rwa [← dist_eq_norm]⟩
    have : Tendsto (fun n => fr^[n] (ιB p hv ρ a)) atTop (𝓝 0) := near fun δ hδ => by
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (show (ρ : ℝ) < 1 from ρ.2.2)
      refine ⟨_, ?_, (cut m a).trans_lt hm⟩
      simpa [← RingHom.coe_pow] using tendsto_finsetSum (Finset.range m) fun i _ =>
        (tendsto_fr_teich (ρ := ρ) (hv := hv) ((mem_Wm' (by simp)).1 ha i).2).const_mul
          ((p : B) ^ i)
    obtain ⟨u, hu⟩ := ((isUnit_p_gaussCompletion p hv ρ).pow k).exists_left_inv
    simpa only [← e, fr_iterate_p_mul, ← mul_assoc, hu, one_mul, mul_zero] using this.const_mul u
  · obtain ⟨k, a, y, e, hy⟩ := exists_near x hε
    by_cases ha : ∃ m, ¬ v (algebraMap _ _ (WittGaussValuation.teichmullerCoeff a m)) < 1
    · classical
      obtain ⟨z, hz⟩ := ((isUnit_p_gaussCompletion p hv ρ).pow k).dvd (a := ιB p hv ρ (∑ i ∈ Finset.range
        (Nat.find ha), p ^ i • teichmuller p (WittGaussValuation.teichmullerCoeff a i)))
      refine ⟨z, ⟨k, _, sum_mem fun i hi => nsmul_mem (teichmuller_mem_wittMaximal ⟨Subring.mem_top _,
        not_not.1 (Nat.find_min ha (Finset.mem_range.1 hi))⟩) _, hz.symm⟩, ?_⟩
      obtain ⟨n, hn⟩ := (NormedAddGroup.tendsto_nhds_zero.1 h ε hε).exists
      have h1 : ‖fr^[n] y‖ < ε := by
        rw [← sub_add_cancel y x, iterate_map_add]
        exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
          (max_lt ((norm_fr_iterate_le ..).trans_lt (norm_sub_rev x y ▸ hy)) hn)
      have h2 : (ρ : ℝ) ^ Nat.find ha ≤ ‖fr^[n] (ιB p hv ρ a)‖ := by
        have : fr^[n] (ιB p hv ρ a) = ιB p hv ρ (WittVector.map (iterateFrobenius S p n) a) := by
          rw [← (Function.Semiconj.iterate_right (fun a => (fr_ιB a).symm) n a)]
          congr 1
          ext i
          simp [iterate_frobenius_coeff, iterateFrobenius_def]
        rw [this, norm_ιB]
        refine le_trans ?_ (NNReal.coe_le_coe.2 (WittGaussValuation.gaussTerm_le hv ρ _ (Nat.find ha)))
        rw [WittGaussValuation.gaussTerm, teichmullerCoeff_map, iterateFrobenius_def, map_pow, map_pow,
          (hv.2 _).antisymm (not_lt.1 (Nat.find_spec ha)), one_pow, one_mul, NNReal.coe_pow]
      have h3 := (cut _ a).trans h2
      rw [hz, ← e, ← mul_sub, fr_iterate_p_mul, norm_mul, norm_mul, norm_pow, norm_p_gaussCompletion,
        mul_le_mul_iff_right₀ (pow_pos hρ k)] at h3
      rw [dist_eq_norm, ← sub_add_sub_cancel x y z]
      exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hy (h3.trans_lt h1))
    · exact ⟨y, ⟨k, a, (mem_Wm' (by simp)).2 (by simpa using ha), e⟩, by rwa [dist_eq_norm]⟩

theorem telescope (Z : AddSubgroup B) (hZ : IsClosed (Z : Set B)) {f g : B →+ B}
    (hf : Continuous f) (hg : Continuous g) (u : ℕ → B) (hu : ∀ n, u n ∈ Z)
    (h0 : Tendsto u atTop (𝓝 0)) {c : ℝ} (hc : ∀ n, ‖u n‖ ≤ c) (h : ∀ n, f (u (n + 1)) = g (u n)) :
    ∃ y ∈ Z, f y - g y = f (u 0) ∧ ‖y‖ ≤ c := by
  have hs : Summable u := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (Nat.cofinite_eq_atTop ▸ h0)
  refine ⟨∑' n, u n, hZ.mem_of_tendsto hs.hasSum (.of_forall fun s => sum_mem fun n _ => hu n), ?_,
    IsUltrametricDist.norm_tsum_le_of_forall_le hc⟩
  rw [hs.map_tsum f hf, hs.map_tsum g hg, Summable.tsum_eq_zero_add (f := fun i => f (u i)) (hs.map f hf)]
  simp [h]

theorem exists_solve {h : ℕ} (hh : 0 < h) (a b : ℕ) : ∃ c : ℝ, ∀ T : Subring S,
    (∀ x, x ^ p ∈ T → x ∈ T) → ∀ w ∈ Bpp p hv ρ T, ∃ y ∈ Bpp p hv ρ T,
      (p : B) ^ a * y - p ^ b * fr^[h] y = w ∧ ‖y‖ ≤ c * ‖w‖ := by
  have hρ : (0 : ℝ) < ρ := ρ.2.1
  have hρ1 : (ρ : ℝ) < 1 := ρ.2.2
  let q : B := ((pB p hv ρ)⁻¹ : (B)ˣ)
  have hq : (p : B) * q = 1 := (pB p hv ρ).mul_inv
  have hqk k : (p : B) ^ k * q ^ k = 1 := by rw [← mul_pow, hq, one_pow]
  have nq : ‖q‖ = (ρ : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right (by
    simpa [norm_p_gaussCompletion] using congrArg norm hq)
  have fq n : fr^[n] q = q := Function.iterate_fixed ((isUnit_p_gaussCompletion p hv ρ).mul_left_cancel (by
    rw [hq]; simpa using congrArg fr hq)) n
  have fp n : fr^[n] (p : B) = p := Function.iterate_fixed (map_natCast _ p) n
  let e (n : ℕ) : ℝ := (ρ : ℝ)⁻¹ ^ (a * (n + 1)) * ρ ^ (p ^ (h * n) - 1)
  have he : Tendsto e atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => by positivity) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1)
    filter_upwards [eventually_ge_atTop (2 * (a + 1) + 4)] with n hn
    have h2 : (n - 1 + 1) ^ 2 ≤ 4 * 2 ^ (n - 1) := by
      induction n - 1 with
      | zero => simp
      | succ m ih => have := m.lt_two_pow_self; rw [pow_succ 2]; nlinarith
    have h3 : 2 ^ n ≤ p ^ (h * n) := (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le n).trans
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_mul_of_pos_left n hh))
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [e]
    rw [inv_pow, inv_mul_le_iff₀ (by positivity), ← pow_add]
    refine pow_le_pow_of_le_one hρ.le hρ1.le (Nat.le_sub_one_of_lt ?_)
    rw [pow_succ, Nat.add_sub_cancel] at *
    nlinarith
  obtain ⟨c, hc⟩ := he.bddAbove_range
  replace hc n : e n ≤ c := hc ⟨n, rfl⟩
  let c' := max c ((ρ : ℝ)⁻¹ ^ (a + b))
  refine ⟨c' / ρ + 1, fun T hT w hw => ?_⟩
  let Z := (WittMaximalIdealSubgroup p hv ρ T).topologicalClosure
  have hZ : IsClosed (Z : Set B) := isClosed_closure
  let f : B →+ B := (AddMonoidHom.mulLeft ((p : B) ^ a))
  let g : B →+ B := (AddMonoidHom.mulLeft ((p : B) ^ b)).comp ((fr ^ h : B →+* B) : B →+ B)
  have hf : Continuous f := continuous_const_mul _
  have hg : Continuous g := (continuous_const_mul _).comp
    (by simpa [RingHom.coe_pow] using continuous_fr.iterate h)
  have Kp k {x} (hx : x ∈ WittMaximalIdealSubgroup p hv ρ T) : (p : B) ^ k * x ∈ WittMaximalIdealSubgroup p hv ρ T := by
    simpa using nsmul_mem hx (p ^ k)
  have Kq k {x} : x ∈ WittMaximalIdealSubgroup p hv ρ T → q ^ k * x ∈ WittMaximalIdealSubgroup p hv ρ T := fun ⟨l, a, ha, e⟩ =>
    ⟨l + k, a, ha, by rw [← e]; linear_combination p ^ l * x * hqk k⟩
  have Kf n {x} (hx : x ∈ WittMaximalIdealSubgroup p hv ρ T) : fr^[n] x ∈ WittMaximalIdealSubgroup p hv ρ T := by
    refine Set.MapsTo.iterate (s := (WittMaximalIdealSubgroup p hv ρ T : Set B)) (fun x ⟨l, a, ha, e⟩ => ⟨l, frobenius a, mem_wittMaximal_iff_coeff.2 fun n => ?_,
      by simp [← fr_ιB, ← e]⟩) n hx
    simpa [(Fact.out : p.Prime).ne_zero, pow_lt_one_iff] using
      (mem_wittMaximal_iff_coeff.1 ha n).imp_left fun h => pow_mem h p
  have ser {x} (hx : x ∈ WittMaximalIdealSubgroup p hv ρ T) (h0 : Tendsto (fun n => q ^ (a * (n + 1)) *
      (p ^ (b * n) * fr^[h * n] x)) atTop (𝓝 0)) (h1 : ∀ n, ‖q ^ (a * (n + 1)) *
      (p ^ (b * n) * fr^[h * n] x)‖ ≤ c') : ∃ y ∈ Z, f y - g y = x ∧ ‖y‖ ≤ c' := by
    obtain ⟨y, hy, e, hn⟩ := telescope Z hZ hf hg _
      (fun n => subset_closure (Kq _ (Kp _ (Kf _ hx)))) h0 h1 fun n => by
        simp only [f, g, AddMonoidHom.coe_mulLeft, AddMonoidHom.comp_apply, AddMonoidHom.coe_coe,
          RingHom.coe_pow, iterate_map_mul, iterate_map_pow, fq, fp,
          mul_add h n, mul_one, add_comm (h * n), Function.iterate_add_apply]
        linear_combination (q ^ (a * (n + 1)) * p ^ (b * (n + 1)) * fr^[h] (fr^[h * n] x)) * hqk a
    exact ⟨y, hy, e.trans (by simp [f, ← mul_assoc, hqk]), hn⟩
  have one {x} (hx : x ∈ WittMaximalIdealSubgroup p hv ρ T) (h1 : ‖x‖ ≤ 1) : ∃ y ∈ Z, f y - g y = x ∧ ‖y‖ ≤ c' := by
    rcases le_or_gt a b with hab | hab
    · have le n : ‖q ^ (a * (n + 1)) * (p ^ (b * n) * fr^[h * n] x)‖ ≤
          (ρ : ℝ)⁻¹ ^ a * ‖fr^[h * n] x‖ := by
        obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le hab
        rw [show q ^ (a * (n + 1)) * (p ^ ((a + δ) * n) * fr^[h * n] x) =
          p ^ (δ * n) * (q ^ a * fr^[h * n] x) by
            linear_combination (p ^ (δ * n) * (q ^ a * fr^[h * n] x)) * hqk (a * n),
          norm_mul, norm_mul, norm_pow, norm_pow, nq, norm_p_gaussCompletion]
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hρ.le hρ1.le)
      obtain ⟨l, a₀, ha, e⟩ := id hx
      have := (mem_Bpp_top.1 (subset_closure ⟨l, a₀, fun n => ⟨Subring.mem_top _, (mem_wittMaximal_iff_coeff.1 ha n).2⟩,
        e⟩)).comp (tendsto_id.const_mul_atTop' hh)
      refine ser hx (squeeze_zero_norm le (by simpa using this.norm.const_mul _)) fun n =>
        (le n).trans (le_max_of_le_right ((mul_le_of_le_one_right (by positivity)
          ((norm_fr_iterate_le ..).trans h1)).trans ?_))
      exact pow_le_pow_right₀ ((one_le_inv₀ hρ).2 hρ1.le) (by omega)
    obtain ⟨l, a₀, ha, e₀⟩ := id hx
    obtain ⟨a', ha', hle⟩ := exists_cut_le e₀ h1
    replace ha' : a' ∈ WittMaximalIdealPart p hv T := (mem_Wm' hT).2 fun n => ha' n ▸ (mem_Wm' hT).1 ha _
    have le n : ‖q ^ (a * (n + 1)) * (p ^ (b * n) * fr^[h * n] (x - ιB p hv ρ a'))‖ ≤ e n := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, nq, norm_p_gaussCompletion]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ hρ.le hρ1.le)).trans (hle _)) (by positivity)
    obtain ⟨y, hy, ey, hn⟩ := ser (sub_mem hx ⟨0, a', ha', by simp⟩) (squeeze_zero_norm le he)
      fun n => (le n).trans ((hc n).trans (le_max_left ..))
    obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_lt hab
    let r (n : ℕ) := ιB p hv ρ ((frobeniusEquiv p S).symm^[n] a')
    have hr m n : fr^[m] (r (m + n)) = r n := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply, add_right_comm, ← ih]
        simp only [r, fr_ιB, Function.iterate_succ_apply']
        exact congrArg (fr^[m] <| ιB p hv ρ ·) ((frobeniusEquiv p S).apply_symm_apply _)
    have Kr n : r n ∈ WittMaximalIdealSubgroup p hv ρ T := by
      refine ⟨0, _, Set.MapsTo.iterate (s := (WittMaximalIdealPart p hv T : Set (WittVector p S)))
        (f := (frobeniusEquiv p S).symm) (fun x hx => mem_wittMaximal_iff_coeff.2 fun n => ?_) n ha',
        by rw [pow_zero, one_mul]⟩
      have := mem_wittMaximal_iff_coeff.1 hx n
      rw [← (frobeniusEquiv p S).apply_symm_apply x, WittVector.frobeniusEquiv_apply,
        coeff_frobenius_charP,
        map_pow, map_pow, pow_lt_one_iff (Fact.out : p.Prime).ne_zero] at this
      exact this.imp_left (hT _)
    have le' n : ‖q ^ b * (p ^ ((δ + 1) * n) * r (h * (n + 1)))‖ ≤ (ρ : ℝ)⁻¹ ^ b * ρ ^ n := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, nq, norm_p_gaussCompletion]
      gcongr
      exact (mul_le_of_le_one_right (by positivity) (norm_ιB_le _)).trans
        (pow_le_pow_of_le_one hρ.le hρ1.le (by nlinarith))
    obtain ⟨y', hy', ey', hn'⟩ := telescope (c := c') Z hZ hg hf _
      (fun n => subset_closure (Kq _ (Kp _ (Kr _)))) (squeeze_zero_norm le' (by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1).const_mul _))
      (fun n => (le' n).trans (le_max_of_le_right ((mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ hρ.le hρ1.le)).trans
          (pow_le_pow_right₀ ((one_le_inv₀ hρ).2 hρ1.le) (by omega))))) fun n => by
        simp only [f, g, AddMonoidHom.coe_mulLeft, AddMonoidHom.comp_apply, AddMonoidHom.coe_coe,
          RingHom.coe_pow, iterate_map_mul, iterate_map_pow, fq, fp,
          show h * (n + 1 + 1) = h + h * (n + 1) by ring, hr]
        ring
    refine ⟨y - y', sub_mem hy hy', ?_, ?_⟩
    · have : g y' - f y' = ιB p hv ρ a' := ey'.trans (by
        simpa [g, RingHom.coe_pow, fq, ← mul_assoc, hqk] using! hr h 0)
      rw [map_sub, map_sub]
      linear_combination ey + this
    · rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hn (by rwa [norm_neg]))
  have c0 : 0 < c' := lt_max_of_lt_right (by positivity)
  have := hZ.completeSpace_coe
  let L : NormedAddGroupHom Z B := ((f - g).comp Z.subtype).mkNormedAddGroupHom 2 fun y => by
    have h1 k (z : B) : ‖(p : B) ^ k * z‖ ≤ ‖z‖ := by
      rw [norm_mul, norm_pow, norm_p_gaussCompletion]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hρ.le hρ1.le)
    refine (norm_sub_le ..).trans (two_mul ‖y‖ ▸ add_le_add (h1 ..) ((h1 ..).trans ?_))
    simpa [RingHom.coe_pow] using norm_fr_iterate_le h y.1
  suffices H : L.SurjectiveOnWith (WittMaximalIdealSubgroup p hv ρ T) (c' / ρ) by
    obtain ⟨y, e, hy⟩ := controlled_closure_of_complete (div_pos c0 hρ) one_pos H w (mem_Bpp.1 hw)
    exact ⟨y, mem_Bpp.2 y.2, by simpa [L, f, g, RingHom.coe_pow] using e, hy⟩
  intro x hx
  rcases eq_or_ne x 0 with rfl | h0
  · exact ⟨0, map_zero _, by simp⟩
  obtain ⟨n, h1, h2⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 h0) ((one_lt_inv₀ hρ).2 hρ1)
  obtain ⟨k, l, hkl⟩ : ∃ k l : ℕ, n + 1 = k - l := ⟨(n + 1).toNat, (-(n + 1)).toNat, by omega⟩
  have nk : (ρ : ℝ)⁻¹ ^ (n + 1) = (ρ : ℝ)⁻¹ ^ k * ρ ^ l := by
    rw [hkl, zpow_sub₀ (by positivity)]
    simp [div_eq_mul_inv]
  obtain ⟨y, hy, e, hn⟩ := one (Kp k (Kq l hx)) (by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, nq, norm_p_gaussCompletion]
    grw [h2, nk, inv_pow, inv_pow]
    exact le_of_eq (by field_simp))
  refine ⟨⟨q ^ k * (p ^ l * y), map_mem_closure (f := fun y => q ^ k * (p ^ l * y)) (by fun_prop)
    hy fun y hy => Kq k (Kp l hy)⟩, ?_, ?_⟩
  · simp only [f, g, AddMonoidHom.coe_mulLeft, AddMonoidHom.comp_apply, AddMonoidHom.coe_coe,
      RingHom.coe_pow] at e
    simp [L, f, g, RingHom.coe_pow, fq, fp]
    linear_combination q ^ k * p ^ l * e + x * hqk (k + l)
  · change ‖q ^ k * (p ^ l * y)‖ ≤ _
    rw [norm_mul, norm_mul, norm_pow, norm_pow, nq, norm_p_gaussCompletion, ← mul_assoc, ← nk,
      zpow_add_one₀ (by positivity)]
    grw [hn, h1.le]
    exact le_of_eq (by field_simp)

theorem exists_newton {M : Type} [NormedRing M] [CompleteSpace M] (φ : M →+ M)
    (hφ : Continuous φ) (D E : M) {c : ℝ} (h0 : 0 ≤ c) (hc : c * max ‖(1 : M)‖ 1 ≤ 1 / 4)
    (step : ∀ X, ∃ Y, Y * D - D * φ Y = E * φ X ∧ ‖Y‖ ≤ c * ‖X‖) :
    ∃ Z, IsUnit (1 + Z) ∧ Z * D - D * φ Z = E * φ (1 + Z) := by
  choose Y e hY using step
  have hn n : ‖Y^[n + 1] 1‖ ≤ 1 / 4 * (1 / 2) ^ n := by
    induction n with
    | zero => exact (hY 1).trans (by grw [le_max_left ‖(1 : M)‖ 1]; linarith)
    | succ n ih =>
      have : c ≤ 1 / 2 := by grw [← le_max_right] at hc; linarith
      grw [Function.iterate_succ_apply', hY, ih, this]
      exact le_of_eq (by ring)
  have hg := hasSum_geometric_two.mul_left (1 / 4)
  have hs := (Summable.of_norm_bounded hg.summable hn).hasSum
  have hlt := tsum_of_norm_bounded hg hn
  set Z := ∑' n, Y^[n + 1] 1
  have h2 : HasSum (fun n => Y^[n] 1) (1 + Z) := (hasSum_nat_add_iff' 1).1 (by simpa using hs)
  refine ⟨Z, ⟨Units.oneSub (-Z) (by rw [norm_neg]; linarith), sub_neg_eq_add ..⟩,
    ((hs.mul_right D).sub ((hs.map φ hφ).mul_left D)).unique ?_⟩
  simpa only [Function.iterate_succ_apply', Function.comp_def, e] using (h2.map φ hφ).mul_left E

theorem exists_eigenbasis {d h : ℕ} (hh : 0 < h) (a : Fin d → ℕ) (Φ : Matrix (Fin d) (Fin d) B)
    (hΦ : ∀ i j, (Φ - Matrix.diagonal fun j => (p : B) ^ a j) i j ∈ Bpp p hv ρ ⊤) :
    ∃ (k : ℕ) (P : Matrix (Fin d) (Fin d) B), IsUnit P ∧
      Φ.map fr^[h * k] * P.map fr^[h] = P * Matrix.diagonal fun j => (p : B) ^ a j := by
  let _ : NormedRing (Matrix (Fin d) (Fin d) B) := Matrix.linftyOpNormedRing
  have : @CompleteSpace (Matrix (Fin d) (Fin d) B) PseudoMetricSpace.toUniformSpace :=
    (inferInstance : CompleteSpace (Fin d → Fin d → B))
  choose c hc using fun i j => exists_solve (p := p) (hv := hv) (ρ := ρ) hh (a j) (a i)
  obtain ⟨c₀, hc₀⟩ := (Set.finite_range fun x : Fin d × Fin d => (c x.1 x.2).toNNReal).bddAbove
  have le {X Y : Matrix (Fin d) (Fin d) B} {r : ℝ≥0} (h : ∀ i j, ‖X i j‖ ≤ r * ‖Y i j‖) :
      ‖X‖ ≤ r * ‖Y‖ := by
    change ‖X‖₊ ≤ r * ‖Y‖₊
    rw [Matrix.linfty_opNNNorm_def, Matrix.linfty_opNNNorm_def, NNReal.mul_finset_sup]
    exact Finset.sup_mono_fun fun i _ =>
      (Finset.sum_le_sum fun j _ => show ‖X i j‖₊ ≤ r * ‖Y i j‖₊ from h i j).trans_eq (Finset.mul_sum _ _ r).symm
  set D := Matrix.diagonal fun j => (p : B) ^ a j
  have hE : Tendsto (fun k => (Φ - D).map fr^[h * k]) atTop (𝓝 0) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      (mem_Bpp_top.1 (hΦ i j)).comp (tendsto_id.const_mul_atTop' hh)
  obtain ⟨k, hk⟩ := ((hE.norm.const_mul (c₀ * max ‖(1 : Matrix (Fin d) (Fin d) B)‖ 1 : ℝ)
    ).eventually_le_const (show _ < (1 / 4 : ℝ) by simp)).exists
  set E := (Φ - D).map fr^[h * k] with hE'
  have step (X : Matrix (Fin d) (Fin d) B) : ∃ Y : Matrix (Fin d) (Fin d) B,
      Y * D - D * Y.map fr^[h] = E * X.map fr^[h] ∧ ‖Y‖ ≤ c₀ * ‖E‖ * ‖X‖ := by
    choose Y _ e hY using fun i j => hc i j ⊤ (by simp) ((E * X.map fr^[h]) i j) (mem_Bpp_top.2 (by
      simp only [Matrix.mul_apply, ← RingHom.coe_pow, map_sum, map_mul]
      rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin d)))]
      refine tendsto_finsetSum _ fun l _ => Tendsto.zero_mul_isBoundedUnder_le ?_
        (isBoundedUnder_of ⟨_, fun n => by
          rw [Function.comp, RingHom.coe_pow]; exact norm_fr_iterate_le n _⟩)
      simpa [E, RingHom.coe_pow, Function.comp_def, Function.iterate_add_apply] using
        (mem_Bpp_top.1 (hΦ i l)).comp (tendsto_add_atTop_nat (h * k))))
    refine ⟨Matrix.of Y, Matrix.ext fun i j => by
      rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]; exact e i j, ?_⟩
    refine (le (X := Matrix.of Y) fun i j => (hY i j).trans (mul_le_mul_of_nonneg_right
      ((Real.le_coe_toNNReal _).trans (hc₀ ⟨(i, j), rfl⟩)) (norm_nonneg _))).trans ?_
    grw [norm_mul_le, mul_assoc, le (X := X.map _) (Y := X) (r := 1)
      (by simpa using fun i j => norm_fr_iterate_le h (X i j)), NNReal.coe_one, one_mul]
  let φ := ((fr ^ h : B →+* B).mapMatrix (m := Fin d)).toAddMonoidHom
  have hφ : Continuous φ := continuous_id.matrix_map
    (by simpa [RingHom.coe_pow] using continuous_fr.iterate h)
  have h5 (X : Matrix (Fin d) (Fin d) B) : X.map fr^[h] = φ X := by
    rw [← RingHom.coe_pow]; rfl
  obtain ⟨Z, hZ, h3⟩ := exists_newton φ hφ D E (c := c₀ * ‖E‖) (by positivity)
    (mul_right_comm (c₀ : ℝ) _ _ ▸ hk) (by simpa only [h5] using step)
  refine ⟨k, 1 + Z, hZ, ?_⟩
  have h4 : Φ.map fr^[h * k] = E + D := by
    ext i j
    have : fr^[h * k] (p : B) = p := Function.iterate_fixed (map_natCast _ p) _
    rcases eq_or_ne i j with rfl | hij
    · simp [E, D, this]
    · simp [E, D, hij]
  rw [h4, h5, add_mul, ← h3]
  rw [map_add, show φ 1 = 1 from map_one (fr ^ h : B →+* B).mapMatrix]
  noncomm_ring

end PeriodRingTheory
