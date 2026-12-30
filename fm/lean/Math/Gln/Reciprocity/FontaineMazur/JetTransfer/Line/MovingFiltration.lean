import Gln.Reciprocity.FontaineMazur.WittVectors.Curves
import Gln.Reciprocity.FontaineMazur.Heights.DigitPointLaws
import Gln.Reciprocity.FontaineMazur.JetTransfer.Pencil.Cone

open Finset Filter Topology MetricLattice CompleteMetricLattice ValuedModule RankModule ParabolicBundle
open RealFiltration (indicator lovasz)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer

namespace LineFamily
open NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone ModP FiltrationCone FontaineMazurTheory.Window Plane
open Real (exp log)

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}

open LimitBundleFiltration (const)

section Hub

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {Y : Type*} [CatZeroCone Y] [WeightCone K M Y]
  {ξ : LimitBundleFiltration Y} {s t : OnePoint K} {x y : Y} {ν ρ : ℝ≥0} {d : ℝ}

theorem nonneg_of_degreeLE_localParabolicDegree (h : ξ.DegreeLE (localParabolicDegree s (ρ • x) ξ + d)) : 0 ≤ ρ * ⟪ξ, const x⟫ + d := by
  have := h.localParabolicDegree_le s (ρ • x)
  rw [LimitBundleFiltration.const_smul, EuclideanCone.inner_smul_right] at this
  linarith

theorem fibre_eq_of_full (pos : 0 < ν) (short : ‖ξ‖ ≤ ‖y‖) (full : ν * ‖y‖ ^ 2 ≤ localParabolicDegree t (ν • y) ξ) :
    ξ.fibre t = y := by
  have := full.trans (localParabolicDegree_le_inner_fibre ..)
  rw [EuclideanCone.inner_smul_left, mul_le_mul_iff_right₀ (NNReal.coe_pos.2 pos), EuclideanCone.inner_comm] at this
  exact eq_of_norm_sq_add_norm_sq_le_two_mul_inner
    (by linarith [pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) ((ξ.norm_fibre_le t).trans short) 2])

theorem inner_nonpos_of_inner_const_nonpos (ne : s ≠ t) (h : ξ.DegreeLE (localParabolicDegree s (ρ • x) ξ)) (hub : ⟪ξ, const x⟫ ≤ 0)
    (pos : 0 < ν) (short : ‖ξ‖ ≤ ‖y‖) (full : ν * ‖y‖ ^ 2 ≤ localParabolicDegree t (ν • y) ξ) : ⟪x, y⟫ ≤ 0 := by
  by_contra! acute
  have hy : 0 < ‖y‖ := pos_of_mul_pos_right (acute.trans_le (inner_le_norm_mul_norm x y)) (EuclideanCone.norm_nonneg _)
  obtain ⟨σ, hσ, small⟩ := exists_pos_mul_lt (mul_pos (NNReal.coe_pos.2 pos) acute) (‖x‖ ^ 2)
  lift σ to ℝ≥0 using hσ.le
  have h1 := add_localParabolicDegree_sub_degree_le ne ⟨_, h⟩ (ρ • x) (σ • x)
  rw [smul_coneAdd_smul, LimitBundleFiltration.const_smul, EuclideanCone.inner_smul_right] at h1
  have h2 := localParabolicDegree_sub_sub_le t (ν • y) (σ • x) ξ (const 0)
  simp only [localParabolicDegree_const, EuclideanCone.inner_zero_right] at h2
  grw [LimitBundleFiltration.const_zero, ← norm_def, short] at h2
  have far : ν * ‖y‖ ≤ dist (ν • y) (σ • x) :=
    le_of_mul_le_mul_right (by linarith [h.degree_le, mul_nonpos_of_nonneg_of_nonpos (ρ + σ).coe_nonneg hub]) hy
  replace far := pow_le_pow_left₀ (by positivity) far 2
  rw [dist_sq_eq, EuclideanCone.norm_smul, EuclideanCone.norm_smul, inner_smul_smul, EuclideanCone.inner_comm] at far
  linarith [mul_lt_mul_of_pos_left small hσ, sq_nonneg (σ * ‖x‖)]

end Hub

variable (P : ResiduePoint (𝓞 F)) {ℓ : ℕ} [Fact ℓ.Prime] {a b : DigitProfile}

variable (X ℓ) in
abbrev win (a : DigitProfile) (ν : ℝ) (c : OnePoint (𝓞 F)) : X := path X (fun _ => a) (form ℓ c) (log ν)

theorem inner_window_eq_logInner (ha : a ≤ steep ℓ) (ν c) : ⟪win X ℓ (flat ℓ) ν c, win X ℓ a ν c⟫ = logInner (flat ℓ) a := by
  refine (((alwaysFull_form (X := X) isSupportedIn_steep c).full _).inner_digitPoint_of_le
    (fun _ => dilate_mono _ flat_le_steep) fun _ => dilate_mono _ ha).trans ?_
  simp [profileInner, OneDigit.logInner_dilate (oneDigit_window one_pos ℓ), flat]

theorem inner_win_flat_info_eq_log (ν c) : ⟪win X ℓ (flat ℓ) ν c, info X (seed ℓ)⟫ = log ℓ := by
  refine (((alwaysFull_form (X := X) isSupportedIn_flat c).full _).inner_digitPoint_info (uniform_seed ℓ)
    fun o o' h => funext fun _ => by simp only [form, h]).trans ?_
  simp [profileMass, OneDigit.logMass_dilate (oneDigit_window one_pos ℓ), flat,
    DigitProfile.logMass_window one_pos (Nat.one_le_cast.2 (Fact.out : ℓ.Prime).pos)]

theorem splits_info_opposite_win (ν c) : Splits (info X (seed ℓ)) (opposite X ℓ) (win X ℓ a ν c) :=
  (isOppositeInfo_opposite X ℓ).splits (dependsOnVar_digitPoint.mono fun o o' h => funext fun _ => by simp only [form, h])

variable (X ℓ) in
theorem exists_meets {ν : ℝ≥0} (pos : 0 < ν) : ∃ (ξ : LimitBundleFiltration X) (Test : _),
    ‖ξ‖ ≤ √(log ℓ) ∧ log ℓ ≤ ⟪ξ, const (info X (seed ℓ))⟫ ∧ -log ℓ ≤ ⟪ξ, const (opposite X ℓ)⟫ ∧
    ξ.MeetsConditions Test (ν * (ℓ - 1)) ∧ ∀ {a f : DigitProfile} (t : ℝ≥0), a.IsSupportedIn 1 1 ℓ → f ≤ t • a → IsLow f →
      ∀ c, Test c ((ν * t) • win X ℓ a ν c) (ν * logInner (flat ℓ) f) := by
  have hν : (0 : ℝ) < ν := pos
  have eq : DigitProfile.window 1 ν (ℓ * ν) = dilate (log ν) (flat ℓ) := by rw [flat, dilate_window, Real.exp_log hν, one_mul]
  have one : OneDigit (flat ℓ) := oneDigit_window one_pos ℓ
  have top (c) : (fun o _ => Witt.top (F := F) (fun o => (seed ℓ o 0).val) (fun o => (seed ℓ o 1).val) c o) = form ℓ c := by
    cases c <;> rfl
  obtain ⟨Ω, degree, fibres, tests⟩ := Witt.exists_pencil (A := X) (l' := ℓ * ν) (V := fun o => (seed ℓ o 0).val)
    (V' := fun o => (seed ℓ o 1).val) hν <| by
      convert (alwaysFull_pair (X := X) (ℓ := ℓ) (c := .some 0) (c' := .infty) isSupportedIn_flat isSupportedIn_flat (by simp)).full (log ν) using 1
      · exact funext fun k => by cases k <;> exact eq
      · exact funext₂ fun o k => by cases k <;> simp [form]
  simp only [Witt.pt, Witt.Absorbs, top, eq] at degree fibres tests
  have test {a f : DigitProfile} (t : ℝ≥0) (ha : a.IsSupportedIn 1 1 ℓ) (le : f ≤ t • a) (low : IsLow f) (c) :
      ν * logInner (flat ℓ) f ≤ ∑ _ : Unit, Witt.con c ((ν * t) • win X ℓ a ν c) Ω := by
    rw [Fintype.sum_unique, ← one.logInner_dilate (log ν), ← DigitProfile.logInner_smul_right]
    refine tests c _ _ (((OneDigit.of_le_smul ⟨1, one_pos, _, ha⟩ le).dilate _).isCompactlySupported.smul ν) ?_ fun i μ ne => ?_
    · rw [X.isConeEmbedding_reduce.map_smul, ← one_smul (𝓞 F) (form ℓ c)]
      exact (((alwaysFull_form (X := X) ha c).full _).absorbsTranslation.smul _).smul_of_le
        (fun _ j μ => (mul_le_mul_right (le j _) ν).trans_eq (mul_assoc ..).symm) 1
    · have := low i _ (one_pos.trans (isSupportedIn_flat ne).2.1)
      rw [le_div_iff₀' (Real.exp_pos _)] at this
      simpa [Real.exp_log hν] using this
  rw [← DigitProfile.logInner_eq_lebesgueWeight (b := ν • dilate (log ν) (steep ℓ)) fun j μ ne => by
      change (ν * steep ℓ j _ : ℝ) = μ
      rw [steep_apply, if_pos (isSupportedIn_flat ne), Real.exp_log hν, mul_div_cancel₀ _ hν.ne'],
    DigitProfile.logInner_smul_right, one.logInner_dilate, logInner_flat_steep] at degree
  obtain ⟨ξ, short, sees, meets⟩ := Witt.exists_sum (ι := Unit) (fun _ => degree) (x := win X ℓ (flat ℓ) ν) (ρ := √(log ℓ))
    (fun c => Real.le_sqrt_of_sq_le (by rw [← EuclideanCone.inner_self, inner_window_eq_logInner flat_le_steep, logInner_flat]))
    (fun u => by simp [fibres, path]) pos fun c => by
      simpa [logInner_flat, Real.log_natCast_nonneg] using test 1 isSupportedIn_flat (by simp) (isLow_flat (ℓ := ℓ)) c
  exact ⟨ξ, _, short, sees fun u => (inner_win_flat_info_eq_log ..).ge,
    sees fun u => by rw [(splits_info_opposite_win ..).inner_eq_neg, inner_win_flat_info_eq_log], meets.mono (by simp), test⟩

theorem red_win_flat_eq_red_info (ν : ℝ) (j : ℕ) :
    P.red (win X P.p (flat P.p) ν (.some j)) = P.red (info X fun o => seed P.p o 0 + j * seed P.p o 1) := by
  have sum := isWindowSum_window P.prime.out (Real.exp_pos (log ν)) 1 1
  rw [pow_one, pow_one] at sum
  have onto : IsBalanced fun (d : Fin 2 → ZMod P.p) (_ : Unit) => d 0 + j * d 1 :=
    .of_surjective_addMonoidHom (.mk' (fun (d : Fin 2 → ZMod P.p) (_ : Unit) => d 0 + j * d 1) fun _ _ => by ext; simp; ring)
      fun x => ⟨![x (), 0], by ext; simp⟩
  have uniform := Heights.uniformMod_of_isBalanced (q := P.p) (κ := Unit)
    (φ := fun (d : Fin 2 → ZMod P.p) _ => (d 0).val + j * (d 1).val)
    (by simpa using onto) (uniform_seed P.p)
  convert sum.reducedDigitPoint_digitPoint (X := X) (Φ := ⟨.intCoordinates F Unit, P, Pi.basisFun ℤ Unit⟩) uniform using 2
  · simp only [win, path, flat, dilate_window, one_mul]
    congr 1
    funext o k
    simp [form, SplittingHoms.intCoordinates]
  · apply info_congr <;> intro o o' <;> simp [funext_iff, LatticeBox.coordMod]

structure IsCurve (Ω : LimitBundleFiltration X) (w w' m : OnePoint (𝓞 F) → X) : Prop where
  fibre_eq : ∀ c, Ω.fibre (c.map (algebraMap _ F)) = w c
  le_con : ∀ c, ∀ z ∈ ({w, m} : Set _), ⟪w c, z c⟫ ≤ Witt.con c (z c) Ω
  degreeLE : Ω.DegreeLE ⟪w (.some 0), m (.some 0)⟫
  inner_nonpos : ⟪w .infty, m (.some 0)⟫ ≤ 0
  isOpposite : ∀ c, IsOpposite (P.redBundleFiltration Ω) (const (P.red (w' c)))

variable (X) in
theorem exists_isCurve (eq : P.p = ℓ) {ν : ℝ≥0} (pos : 0 < ν) : ∃ Ω, IsCurve P Ω (fun c => ν • win X ℓ (flat ℓ) ν c)
    (fun c => ν • (win X ℓ (flat ℓ) ν c ∔ opposite X ℓ)) fun c => ν • win X ℓ (steep ℓ) ν c := by
  subst eq
  obtain ⟨ξ, Test, short, up, down, meets, tests⟩ := exists_meets X P.p pos
  have hν : (0 : ℝ) < ν := pos
  have p1 : (1 : ℝ) < P.p := Nat.one_lt_cast.2 P.prime.out.one_lt
  have norm (c) : ‖win X P.p (flat P.p) ν c‖ ^ 2 = log P.p := by
    rw [← EuclideanCone.inner_self, inner_window_eq_logInner flat_le_steep, logInner_flat]
  replace short (c) : ‖ξ‖ ≤ ‖win X P.p (flat P.p) ν c‖ := by rwa [← norm c, Real.sqrt_sq (EuclideanCone.norm_nonneg _)] at short
  have t1 := tests 1 isSupportedIn_flat (by simp) (isLow_flat (ℓ := P.p))
  have t2 := tests 1 isSupportedIn_steep (by simp) (isLow_steep (ℓ := P.p))
  have t3 := tests _ isSupportedIn_flat steep_le isLow_steep
  simp only [mul_one, logInner_flat, logInner_flat_steep] at t1 t2 t3
  set x := win X P.p (flat P.p) ν
  set ω := P.redBundleFiltration ξ
  have short' (c) : ‖ω‖ ≤ ‖P.red (x c)‖ := by rw [P.norm_red, P.norm_redBundleFiltration]; exact short c
  have opp := P.isOpposite_red (isOppositeInfo_opposite X P.p)
  have cap (f g : (Fin 2 → ZMod P.p) → ZMod P.p) (inj : (fun d => (f d, g d)).Injective) (s) :
      ⟪ω.fibre s, P.red (info X (f ∘ seed P.p))⟫ + ⟪ω, const (P.red (info X (g ∘ seed P.p)))⟫ ≤ log P.p := by
    have sum := P.red_info_pair (X := X) (Z := f ∘ seed P.p) (Z' := g ∘ seed P.p)
      ((uniform_seed P.p).comp (.of_bijective (inj.bijective_of_nat_card_le (by simp [sq]))))
    grw [ω.inner_const_le_inner_fibre s, inner_add_inner_le, ← sum]
    rw [show info X (pair (f ∘ seed P.p) (g ∘ seed P.p)) = info X (seed P.p) from
      info_comp_of_injective (f := fun d => (f d, g d)) inj]
    linarith [opp.inner_add_inner_nonpos (ω.fibre s),
      (down.trans (P.inner_const_le_redBundleFiltration ..)).trans (ω.inner_const_le_inner_fibre s _)]
  have hub : ⟪ω, const (P.red (x .infty))⟫ ≤ 0 := by
    refine ge_of_tendsto (x := 𝓝[>] 1) (tendsto_nhdsWithin_of_tendsto_nhds (Real.log_one ▸ (Real.continuousAt_log one_ne_zero).tendsto)) ?_
    filter_upwards [Ioo_mem_nhdsGT p1] with t ⟨lt, le⟩
    obtain ⟨σ, rfl⟩ : ∃ σ : ℝ≥0, t = 1 + σ := ⟨⟨t - 1, by linarith⟩, (add_sub_cancel ..).symm⟩
    have value (j μ) : ((flat P.p + σ • DigitProfile.window 1 (1 + σ) P.p) j μ : ℝ) =
      flat P.p j μ + σ * DigitProfile.window 1 (1 + σ) P.p j μ := rfl
    have t4 := tests (f := flat P.p + σ • .window 1 (1 + σ) P.p) (1 + σ) isSupportedIn_flat
      (by rw [add_smul, one_smul]; gcongr; exact DigitProfile.window_mono lt.le le_rfl)
      fun j μ hμ => by rw [value, flat_apply, DigitProfile.window_apply]; split_ifs <;> simp_all <;> linarith
    have add := profileInner_add_right (κ := Unit) (b := fun _ => flat P.p) (v := fun _ => σ • .window 1 (1 + σ) P.p)
      fun _ => (isSupportedIn_flat (ℓ := P.p)).isCompactlySupported one_pos
    simp only [profileInner, Fintype.sum_unique, Pi.add_apply] at add
    rw [add, logInner_flat, DigitProfile.logInner_smul_right, DigitProfile.logInner_comm,
      DigitProfile.logInner_eq_logMass_of_eq_one_on_support (b := flat P.p) fun j μ ne => (DigitProfile.window_apply ..).trans
        (if_pos ((DigitProfile.isSupportedIn_window ..).mono le_rfl lt.le le_rfl ne)),
      DigitProfile.logMass_window (by positivity) le.le, Real.log_div (by positivity) (by positivity)] at t4
    have main := (meets.mono (add_zero _).ge).add_sum_le_of_condition_infty P (b := 0) (t := ν * P.p) (y := x .infty)
      (by rw [zero_add]; exact t3 _)
      (s := fun j : Fin P.p => j.1) (fun j => t4 _) fun i j h => Fin.ext <|
        CharP.natCast_injOn_Iio (AlgebraicClosure (ZMod P.p)) P.p i.2 j.2 (by simpa using h)
    have each (j : Fin P.p) (s) : localParabolicDegree s (P.red ((ν * (1 + σ)) • x (.some j.1))) ω ≤
        (ν * (1 + σ) : ℝ≥0) * (log P.p - ⟪ω, const (P.red (x .infty))⟫) := by
      grw [localParabolicDegree_le_inner_fibre, P.red_smul, EuclideanCone.inner_smul_left, EuclideanCone.inner_comm]
      gcongr
      rw [red_win_flat_eq_red_info, le_sub_iff_add_le, show x .infty = _ from path_infty _]
      exact cap (fun d => d 0 + j.1 * d 1) (· 1) (fun d d' h => by ext i; fin_cases i <;> grind) s
    replace main := (main.trans_eq (add_zero _)).trans (add_le_add_right (sum_le_sum fun j _ => each j _) _)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_natCast, Nat.cast_one] at main
    have hσ : (0 : ℝ) < σ := by linarith
    exact le_of_mul_le_mul_left (a := (P.p * ν * σ : ℝ)) (by linarith) (by positivity)
  have both {c c' z b} (hub : ⟪ω, const (P.red (x c'))⟫ ≤ 0) (ne : c'.map P.toResidue ≠ c.map P.toResidue) (test : Test c z b) :
      b ≤ Witt.con c z ξ ∧ b ≤ localParabolicDegree (c.map P.toResidue) (P.red z) ω := by
    have apart : (fun i => (![c', c] i).map P.toResidue).Injective := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [ne, ne.symm]
    have h := meets (s := ![c', c]) (z := ![_, z]) (c := ![_, b]) (Fin.forall_fin_two.2 ⟨t3 c', test⟩) apart.of_comp
    have h' := P.degreeLE_redBundleFiltration_of_injective h apart
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_assoc, P.red_smul] at h h'
    have := mul_nonpos_of_nonneg_of_nonpos (ν * P.p).coe_nonneg hub
    have := mul_nonpos_of_nonneg_of_nonpos (ν * P.p).coe_nonneg ((P.inner_const_le_redBundleFiltration ..).trans hub)
    constructor <;> linarith [nonneg_of_degreeLE_localParabolicDegree h, nonneg_of_degreeLE_localParabolicDegree h']
  have hub' : ⟪ω, const (P.red (x (.some 0)))⟫ ≤ 0 := by
    have := cap (fun d => d 0 + (1 : ℕ) * d 1) (· 0) (fun d d' h => by ext i; fin_cases i <;> grind)
      ((OnePoint.some ((1 : ℕ) : 𝓞 F)).map P.toResidue)
    rw [fibre_eq_of_full pos (short' (.some (1 : ℕ))) (by rw [P.norm_red, norm, ← P.red_smul]; exact (both hub (by simp) (t1 _)).2)] at this
    simp only [Function.comp_def, ← red_win_flat_eq_red_info P ν, ← path_zero (log ν)] at this
    rw [EuclideanCone.inner_self, P.norm_red, norm] at this
    linarith
  have all {c z b} (test : Test c z b) : b ≤ Witt.con c z ξ ∧ b ≤ localParabolicDegree (c.map P.toResidue) (P.red z) ω := by
    cases c
    exacts [both hub' (by simp) test, both hub (by simp) test]
  have full (c) : ν * ‖P.red (x c)‖ ^ 2 ≤ localParabolicDegree (c.map P.toResidue) (ν • P.red (x c)) ω := by
    rw [P.norm_red, norm, ← P.red_smul]; exact (all (t1 c)).2
  have obtuse (c) : ⟪ω, const (P.red (x c))⟫ ≤ 0 := by
    cases c with
    | infty => exact hub
    | coe c =>
      grw [ω.inner_const_le_inner_fibre (OnePoint.infty.map P.toResidue), fibre_eq_of_full pos (short' _) (full _)]
      refine inner_nonpos_of_inner_const_nonpos (s := .infty) (ρ := ν * P.p) (by simp) ?_ hub pos (short' _) (full _)
      simpa [P.red_smul] using P.degreeLE_redBundleFiltration_of_injective
        (meets (C := Unit) (fun _ => t3 .infty) fun _ _ _ => rfl) fun _ _ _ => rfl
  refine ⟨ν • ξ, fun c => ?_, ?_, ?_, ?_, fun c => ?_⟩
  · rw [LimitBundleFiltration.fibre_smul, fibre_eq_of_full pos (short c) (norm c ▸ (all (t1 c)).1)]
  · rintro c _ (rfl | rfl) <;> rw [Witt.con, localParabolicDegree_smul_right, inner_smul_smul, mul_assoc] <;> gcongr
    · rw [EuclideanCone.inner_self, norm]; exact (all (t1 c)).1
    · rw [inner_window_eq_logInner le_rfl, logInner_flat_steep]; exact (all (t2 c)).1
  · rw [inner_smul_smul, inner_window_eq_logInner le_rfl, logInner_flat_steep, mul_assoc]
    exact (Witt.degreeLE_of_meets meets).smul ν
  · rw [inner_smul_smul]
    exact (mul_eq_zero_of_right _ (Witt.inner_entries ((alwaysFull_pair (X := X) (ℓ := P.p) (c := .infty) (c' := .some 0)
      isSupportedIn_flat isSupportedIn_steep (by simp)).full (log ν)) (k := .inl ()) (k' := .inr ()) (by simp))).le
  rw [P.red_smul, LimitBundleFiltration.const_smul,
    show P.redBundleFiltration (ν • ξ) = ν • ω from MetricLatticeHom.mapUltralimit_smul ..]
  refine IsOpposite.smul (EuclideanCone.norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))) ν
  have pair := (isOppositeInfo_opposite X P.p).isOpposite
  have splits : Splits _ _ (x c) := splits_info_opposite_win ..
  have sum := (ResiduePoint.preservesInner_of_splits opp (splits.coneAdd pair pair.splits_right)).red_coneAdd
  rw [splits.symm.coneAdd_coneAdd_eq_self pair.symm] at sum
  have h := obtuse c
  grw [sum, LimitBundleFiltration.const_coneAdd, ← inner_add_inner_le, ← P.inner_const_le_redBundleFiltration ξ (info X _), ← up] at h
  rw [norm_coneAdd_sq, LimitBundleFiltration.norm_const, P.norm_red, norm_coneAdd_sq, norm, pair.norm_eq,
    (uniform_seed P.p).norm_info_sq, splits.inner_eq_neg, inner_win_flat_info_eq_log]
  have := pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) (short' c) 2
  rw [P.norm_red, norm] at this
  simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  linarith

end LineFamily

end FontaineMazurTheory.Transfer
