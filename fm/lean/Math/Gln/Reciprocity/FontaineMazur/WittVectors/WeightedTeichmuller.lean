import Gln.Reciprocity.FontaineMazur.WittVectors.Teichmuller
import Gln.Reciprocity.FontaineMazur.Windows.DigitProfiles

noncomputable section

open NumberField Function Discrete CatZeroCone EuclideanCone ModP DigitProfile Filter Topology
  Module LatticeBox FiltrationCone LocalFrame ResiduePoint
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Witt

open ParabolicBundle LimitBundleFiltration ModP.SpectralMeasure

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}

section Pencil
variable {V V' : SampleSpace → 𝓞 F} {l l' : ℝ} {w : DigitProfile} (hl : 0 < l)
  (full : A.HasFullNorm (fun _ => window 1 l l') (pairVec V V')) (inside : w.IsSupportedIn 1 l l')
include hl full inside

theorem exists_weighted_pencil : ∃ Ω : LimitBundleFiltration A, Ω.DegreeLE (lebesgueWeight w) ∧
    (∀ u : 𝓞 F, Ω.fibre (u : F) = pt A w (top V V' u)) ∧
    ∀ s y [IsCentered y] (f : DigitProfile), f.IsCompactlySupported → Absorbs f (top V V' s) y →
      (∀ i μ, w i μ ≠ 0 → (f i μ : ℝ) ≤ μ) → logInner w f ≤ con s y Ω := by
  have ha : IsPencilProfile 1 l l' (fun _ : Unit => w) 0 := ⟨hl, fun _ => inside, fun _ => ⟨zero_le,
    le_def.2 fun i μ => (not_not.1 fun ne : w (i + 1) μ ≠ 0 => by have := (inside ne).1; omega).le⟩⟩
  have ones := eqOneOnSupport_window ha.inside
  obtain ⟨r, ne, small⟩ := (linearPolynomialCoords Unit).exists_hasSmallGaps hl ha.isSupportedIn
  have exact := hasFullContact_pencil ha ones full ne small
  have meets := exact.degreeLE_solution
  have zero (f) : logInner 0 f = 0 := by simp [logInner]
  have degree : (pencil A ha full.isLocal).degree = lebesgueWeight w := by
    simpa [pencil, gapWeight, profileInner, zero] using
      logInner_eq_lebesgueWeight (b := onAllDigits (.ramp l'.toNNReal)) (inside.ramp_eq_self_of_ne_zero hl)
  have chart {U : SampleSpace → Unit ⊕ Unit → 𝓞 F} (h : A.HasFullNorm (fun _ => window 1 l l') U) (s) :
      A.HasFullNorm (fun _ => window 1 l l') (charted s U) := h.randomTaylorCoeffs (ϱ := 1) (by simp) s
  have fibres (u : 𝓞 F) : (pencil A ha full.isLocal).solution.fibre (u : F) = pt A w (top V V' u) := by
    have single : Sum.elim (fun _ : Unit => w) (0 : Unit → _) = Pi.single (.inl ()) w := funext fun k => by cases k <;> simp
    rw [exact.fibre_solution]
    show A.digitPoint _ _ = _
    rw [single, pt_single (chart full u).isLocal]
    simp only [charted_top]
  have cond (s y) [IsCentered y] (f : DigitProfile) (compact : f.IsCompactlySupported) (absorbs : Absorbs f (top V V' s) y)
      (low : ∀ i μ, w i μ ≠ 0 → (f i μ : ℝ) ≤ μ) : (pencil A ha full.isLocal).IsCondition s y (logInner w f) := by
    simpa [profileInner, zero] using isCondition_smul (t := 1) (ε := 0) (s := s) ha full.isLocal
      (fun _ : Unit => compact) (by simp [full.taylorNormLoss_eq (ha.exists_le_smul ones).choose_spec])
      (b := fun _ => f) absorbs (fun k _ o => charted_top s o k) fun _ i μ ne => ⟨by simp, low i μ ne⟩
  have mixed {U : SampleSpace → Unit ⊕ Unit → 𝓞 F} (h : A.HasFullNorm (fun _ => window 1 l l') U) {f : DigitProfile}
      (hf : f.IsSupportedIn 1 l l') : A.HasFullNorm (Sum.elim (fun _ => f) fun _ => Window.firstDigitRamp l l') U :=
    h.of_le_smul (EqOneOnSupport.le_smul (eqOneOnSupport_window (a := Sum.elim (fun _ : Unit => f) fun _ : Unit => Window.firstDigitRamp l l')
      (Sum.forall.2 ⟨fun _ => hf, fun _ => Window.isSupportedIn_firstDigitRamp l l'⟩)) (exists_le_smul_one _).choose_spec)
  have value (i μ) (ne : w i μ ≠ 0) : (Window.firstDigitRamp l l' i μ : ℝ) = μ := by
    rw [Window.firstDigitRamp_apply hl.le, if_pos ⟨Nat.lt_one_iff.1 (inside ne).1, (inside ne).2⟩]
  have tops (s) : (pencil A ha full.isLocal).IsCondition s (pt A (Window.firstDigitRamp l l') (top V V' s)) (pencil A ha full.isLocal).degree := by
    have h := full_entry (mixed (chart full s) (Window.isSupportedIn_firstDigitRamp l l')) (.inl ())
    simp only [charted_top] at h
    rw [degree, ← logInner_eq_lebesgueWeight value]
    exact cond _ _ _ (h.isCompactlySupported ()) h.absorbsTranslation fun i μ ne => (value i μ ne).le
  refine ⟨_, degree ▸ degreeLE_of_meets meets, fibres, fun s y _ f compact absorbs low => le_con meets ?_ (cond s y f compact absorbs low)⟩
  have two := meets (s := ![((0 : 𝓞 F) : OnePoint (𝓞 F)), .infty]) (fun _ => tops _)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp)
  simp only [Fin.sum_univ_two, add_sub_cancel_right] at two
  refine le_degree two (u := ((1 : 𝓞 F) : F)) (v := ((0 : 𝓞 F) : F)) (le_of_eq ?_) (le_of_eq ?_) <;> rw [fibres]
  · simpa [top, pairVec, add_comm] using inner_entries (mixed (chart (chart full .infty) (1 : 𝓞 F)) inside)
      (k := .inl ()) (k' := .inr ()) (by simp)
  · simpa [top, pairVec] using inner_entries (mixed full inside) (k := .inl ()) (k' := .inr ()) (by simp)

theorem exists_weighted_power (e : ℕ) [NeZero e] : ∃ Ω : LimitBundleFiltration A,
    Ω.DegreeLE (e * lebesgueWeight w) ∧
    (∀ u : 𝓞 F, Ω.fibre (u : F) = pt A w (top V V' ↑(u ^ e))) ∧
    ∀ (s : OnePoint (𝓞 F)) y [IsCentered y] (f : DigitProfile) (c : ℕ),
      c = 1 ∨ c = e ∧ (s = (0 : 𝓞 F) ∨ s = .infty) → f.IsCompactlySupported →
      Absorbs f (top V V' (s.map (· ^ e))) y → (∀ i μ, w i μ ≠ 0 → (f i μ : ℝ) ≤ c * μ) →
      logInner w f ≤ con s y Ω := by
  obtain ⟨Ω, degree, fibres, contacts⟩ := exists_weighted_pencil hl full inside
  refine ⟨Ω.pullback (.pow F e), degree.pullback (.pow F e), fun u => ?_,
    fun s y _ f c hc compact absorbs low => ?_⟩
  · rw [fibre_pullback, ← fibres]
    simp [RationalMap.pow_apply]
  have pos : 0 < c := by have := NeZero.pos e; omega
  have ramified : c ≤ (RationalMap.pow F e).multiplicity (s.map (algebraMap _ F))
      ((s.map (· ^ e)).map (algebraMap _ F)) := by
    obtain rfl | ⟨rfl, rfl | rfl⟩ := hc
    · exact RationalMap.apply_eq_iff_one_le_multiplicity.1
        (by cases s <;> simp [RationalMap.pow_apply])
    all_goals
      rw [RationalMap.le_multiplicity_iff]
      simp [localParameter, evalLocalParameter, RationalMap.pow, pos.ne']
  have up := mul_localParabolicDegree_le_pullback _ ((c : ℝ≥0)⁻¹ • y) Ω ramified
  have down := contacts _ _ _ (compact.smul _) (absorbs_smul absorbs (c : ℝ≥0)⁻¹) fun i μ ne => by
    simpa [inv_mul_le_iff₀ (Nat.cast_pos.2 pos : (0 : ℝ) < c)] using low i μ ne
  rw [smul_inv_smul₀ (by positivity)] at up
  rw [logInner_smul_right, NNReal.coe_inv, inv_mul_le_iff₀ (by positivity)] at down
  exact down.trans up

end Pencil

def slant (p : ℕ) (ν : ℝ≥0) (L : ℕ) : Profile := (p : ℝ≥0) ^ (L - 1) • .ramp (p * ν)

def periodWeightProfile (p : ℕ) (ν : ℝ≥0) (L : ℕ) (j : Fin L) : DigitProfile :=
  (p : ℝ≥0) ^ (L - 1 - j) • Window.firstDigitRamp (p ^ (j : ℕ) * ν) (p * (p ^ (j : ℕ) * ν))

variable (P : ResiduePoint (𝓞 F)) {ν : ℝ≥0} {p L : ℕ}

theorem periodWeightProfile_apply (j : Fin L) (i μ) : (periodWeightProfile p ν L j i μ : ℝ) = win p ν j i μ * (p ^ (L - 1 - j) * μ) := by
  show (p : ℝ) ^ (L - 1 - j) * (Window.firstDigitRamp _ _ i μ : ℝ) = _
  rw [Window.firstDigitRamp_apply (by positivity), win, window_apply]
  simp [apply_ite]
  grind

theorem win_eq_one_of_ne_zero {j i μ} (ne : win p ν j i μ ≠ 0) : win p ν j i μ = 1 := (isIndicator_window () i μ).resolve_left ne

theorem win_ne_zero_of_slants_ne_zero {j : Fin L} {i μ} (ne : periodWeightProfile p ν L j i μ ≠ 0) : win p ν j i μ ≠ 0 :=
  fun zero => ne (NNReal.eq (by simp [periodWeightProfile_apply, zero]))

theorem periodWeightProfile_le : periodWeightProfile p ν L ≤ (p ^ (L - 1) * (p * ν) : ℝ≥0) • fun j : Fin L => win p ν j := fun j i μ => by
  show (periodWeightProfile p ν L j i μ : ℝ) ≤ p ^ (L - 1) * (p * ν) * win p ν j i μ
  rw [periodWeightProfile_apply]
  by_cases zero : win p ν j i μ = 0
  · simp [zero]
  rw [win_eq_one_of_ne_zero zero, ← pow_sub_mul_pow (p : ℝ) (show (j : ℕ) ≤ L - 1 by omega), NNReal.coe_one]
  linear_combination (p : ℝ) ^ (L - 1 - j) * (isSupportedIn_window _ _ _ zero).2.2

theorem full_periodWeightProfile {X : SampleSpace → Fin L → 𝓞 F} (h : Full A p ν X) : A.HasFullNorm (periodWeightProfile p ν L) X := h.of_le_smul periodWeightProfile_le

variable (hν : 0 < ν)
include hν

theorem periodWeightProfile_compact (j) : (periodWeightProfile P.p ν L j).IsCompactlySupported :=
  ⟨1, _, mul_pos ((frob P Unit).pow_pos j) hν, _, fun _ _ ne => isSupportedIn_window _ _ _ (win_ne_zero_of_slants_ne_zero ne)⟩

theorem inner_periodWeightProfile_wins (j) : logInner (periodWeightProfile P.p ν L j) (wins P.p ν L) = logMass (periodWeightProfile P.p ν L j) :=
  logInner_eq_logMass_of_eq_one_on_support fun i μ ne => ((isWindowSum P L hν).isIndicator () i μ).resolve_left
    fun zero => win_ne_zero_of_slants_ne_zero ne (le_zero_iff.1 ((win_le_wins P.p j i μ).trans_eq zero))

theorem periodic_slant {j : Fin L} {i μ} (ne : win P.p ν j i μ ≠ 0) :
    (periodic P L hν (slant P.p ν L) i μ : ℝ) = P.p ^ (L - 1 - j) * μ := by
  have pos := (frob P Unit).pow_pos
  obtain ⟨first, lo, hi⟩ := isSupportedIn_window _ _ _ ne
  have ramp : (Profile.ramp (P.p * ν) (μ / P.p ^ (j : ℕ)) : ℝ) = μ / P.p ^ (j : ℕ) := by
    have nonneg : 0 ≤ μ / P.p ^ (j : ℕ) := (div_pos ((mul_pos (pos j) hν).trans lo) (pos j)).le
    show ((min (Real.toNNReal _) _ : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_min, Real.coe_toNNReal _ nonneg, min_eq_left_iff, div_le_iff₀ (pos j)]
    push_cast; linarith
  rw [periodic, Frobenius.weightedDigits_apply_of_mem (i := j) ⟨lo, hi⟩,
    if_pos (by rwa [Multiset.count_eq_one_of_mem (Multiset.nodup_range L) (by simp)])]
  show ((P.p : ℝ) ^ (L - 1)) * (Profile.ramp _ _ : ℝ) = _
  rw [ramp, ← pow_sub_mul_pow (P.p : ℝ) (show (j : ℕ) ≤ L - 1 by omega)]
  field_simp [(pos j).ne']

variable {P} {V V' : SampleSpace → ℤ}

variable (A) in
theorem full_periodic (γ) (hV : UniformMod one (P.p ^ L) V) : A.HasFullNorm (fun _ : Unit => periodic P L hν γ) fun o _ => V o :=
  HasWindowModulus.hasFullNorm_hom (C := integerSplittingHoms F) ⟨_, isWindowSum P L hν,
    fun _ => by simpa using (central A P L hν γ (.inl ())).eqOneOnSupport (.inl ())⟩ hV

theorem periodWeightProfile_diag (hV : UniformMod one (P.p ^ L) V) :
    A.digitPoint (periodWeightProfile P.p ν L) (diag F L V) = pt A (periodic P L hν (slant P.p ν L)) (V ·) := by
  have sum : (fun _ : Unit => periodic P L hν (slant P.p ν L)) = ∑ j, fun _ : Unit => periodWeightProfile P.p ν L j := by
    refine funext fun _ => Window.profile_ext fun i μ => ?_
    have each (j) : periodWeightProfile P.p ν L j i μ = win P.p ν j i μ * periodic P L hν (slant P.p ν L) i μ := NNReal.eq <| by
      by_cases zero : win P.p ν j i μ = 0
      · simp [periodWeightProfile_apply, zero]
      rw [periodWeightProfile_apply, NNReal.coe_mul, periodic_slant P hν zero]
    have one := (central A P L hν (slant P.p ν L) (.inl ())).eqOneOnSupport (.inl ()) i μ
    have apply (f : Fin L → DigitProfile) : (∑ j, f j) i μ = ∑ j, f j i μ :=
      map_sum (⟨⟨fun a => a i μ, rfl⟩, fun _ _ => rfl⟩ : DigitProfile →+ ℝ≥0) ..
    by_cases zero : periodic P L hν (slant P.p ν L) i μ = 0
    · simp [apply, each, zero]
    simp [zero, wins, apply] at one
    simp [apply, each, ← Finset.sum_mul, one]
  have full := full_periodic A hν (slant P.p ν L) hV
  rw [sum] at full
  rw [eq_sum_entries (full_periodWeightProfile (stack_diag A hν hV).1), pt, sum, full.digitPoint_sum]
  rfl

variable (joint : UniformMod (one.prod one) (P.p ^ L) (pair V V'))
include joint

theorem apart_periodic (γ) : ⟪P.red (pt A (periodic P L hν γ) (V ·)), P.red (pt A (periodic P L hν γ) (V' ·))⟫ ≤ 0 := by
  have h := central A P L hν γ (.inl ())
  have h' := central A P L hν γ (.inr ())
  have kept := h'.preservesInner joint h.eqOneOnSupport
  rwa [PreservesInner, HasWindowModulus.inner_digitPoint_eq_profileInner
    ⟨_, h.isWindowSum, h.eqOneOnSupport.add h'.eqOneOnSupport⟩ joint, inner_single (by simp),
    point_inl joint, point_inr joint] at kept

theorem cap_periodWeightProfile (γ) {w : A.LimitFibre P} (sees : ∀ {o c},
    (∀ b : Fin L → 𝓞 F, c ≤ ⟪A.digitPoint (periodWeightProfile P.p ν L) (diag F L V + b • diag F L V'), o⟫) → c ≤ ⟪w, P.red o⟫) :
    ⟪w, P.red (pt A (periodic P L hν γ) (V ·)) ∔ P.red (pt A (periodic P L hν γ) (V' ·))⟫ ≤
      ∑ j : Fin L, logInner (periodWeightProfile P.p ν L j) (periodic P L hν γ) := by
  have h := central A P L hν γ (.inl ())
  have h' := central A P L hν γ (.inr ())
  have both := h.add h'
  rw [← point_inl joint, ← point_inr joint, ← (h'.preservesInner joint h.eqOneOnSupport).red_coneAdd,
    ← HasWindowModulus.digitPoint_add ⟨_, h.isWindowSum, both.eqOneOnSupport⟩ joint]
  set Γ := periodic P L hν γ
  have eq : Pi.single (.inl ()) Γ + Pi.single (.inr ()) Γ = fun _ : Unit ⊕ Unit => Γ :=
    funext fun k => by cases k <;> simp
  rw [eq] at both ⊢
  obtain ⟨v, s, sum, kept⟩ := both.exists_add
  have covers : HasWindowModulus P.p (P.p ^ L) ((fun _ => Γ) + v) :=
    sum ▸ h.isWindowSum.hasWindowModulus.smul s
  have each (k) : Γ + v k = s • wins P.p ν L := congrFun sum k
  obtain ⟨o, ho⟩ := joint.uniform.exists_isOppositeInfo A
  have total := inner_add_inner_le w (P.red ((frame₂ A P).digitPoint A (fun _ => Γ) (pair V V')))
    (P.red ((frame₂ A P).digitPoint A v (pair V V')))
  rw [← (kept joint).red_coneAdd, ← covers.digitPoint_add joint, sum, SplittingHoms.digitPoint_smul,
    P.red_smul, EuclideanCone.inner_smul_right] at total
  have opposite := (P.isOpposite_red ho).inner_add_inner_nonpos w
  rw [← show P.red _ = P.red _ from h.isWindowSum.reducedDigitPoint_digitPoint (Φ := frame₂ A P) joint]
    at opposite
  have low := sees fun b => A.neg_profileMass_le_inner_digitPoint_of_isOppositeInfo
    (fun j : Fin L => periodWeightProfile_compact P hν j) (full_periodWeightProfile (full_form A hν joint b)).isLocal ho
  have rest : ∑ j : Fin L, logInner (periodWeightProfile P.p ν L j) (v (.inl ())) ≤
      ⟪w, P.red ((frame₂ A P).digitPoint A v (pair V V'))⟫ := sees fun b => by
    have full := full_periodWeightProfile (full_form A hν joint b)
    rw [← A.isConeEmbedding_reduce.map_inner, full.reduce_digitPoint]
    refine full.profileInner_le_inner (b := fun _ => v (.inl ())) ?_
      fun _ => covers.right.isCompactlySupported _
    exact ((covers.right.hasFullNorm_hom (C := (integerSplittingHoms F).prod) joint).absorbsTranslation.comp
      (d := fun _ : Fin L => v (.inl ())) (Matrix.toLin' (Matrix.of fun j => Sum.elim 1 fun _ => b j))
      fun _ k _ => (add_left_cancel ((each _).trans (each k).symm)).le).congr fun _ _ o => by
        simp [Matrix.mulVec, dotProduct, diag, pair]
  have adds : ∑ j : Fin L, logInner (periodWeightProfile P.p ν L j) Γ + ∑ j : Fin L, logInner (periodWeightProfile P.p ν L j) (v (.inl ())) =
      s * profileMass fun j : Fin L => periodWeightProfile P.p ν L j := by
    refine (profileInner_add_right (b := fun _ => Γ) (v := fun _ => v (.inl ()))
      fun j : Fin L => periodWeightProfile_compact P hν j).symm.trans ?_
    simp [profileInner, profileMass, each, logInner_smul_right, inner_periodWeightProfile_wins P hν, Finset.mul_sum]
  nlinarith [s.coe_nonneg]

theorem teichmuller_periodWeightProfile {δ : ℝ≥0} (hδ : δ ≠ 0) {s : 𝓞 F} (deep : (δ : ℝ) ≤ P.ideal.ord (s : F)) :
    (P.scaledPairing A hδ).SamePairing (A.digitPoint (periodWeightProfile P.p ν L) (diag F L V + teich P.p L s • diag F L V'))
      (pt A (periodic P L hν (slant P.p ν L)) (V ·)) := by
  have pos := (frob P Unit).pow_pos
  have ge := (frob P Unit).one_lt_cast.le
  let e (j : Fin L) := P.p ^ (L - 1 - j)
  let a := periodWeightProfile P.p ν L
  have mem {j i μ} (ne : a j i μ ≠ 0) := isSupportedIn_window _ _ _ (win_ne_zero_of_slants_ne_zero ne)
  choose Ω degree fibres contacts using fun j : Fin L => exists_weighted_power (w := a j) (mul_pos (pos j) hν)
    ((full_pair A hν joint).of_le fun _ => win_le_wins P.p j) (fun _ _ => mem) (e j)
  let X (u : OnePoint (𝓞 F)) (o) (j : Fin L) := top (V ·) (V' ·) (u.map (· ^ e j)) o
  have X_eq (u : 𝓞 F) : X u = diag F L V + teich P.p L u • diag F L V' := rfl
  have X_zero : X (0 : 𝓞 F) = diag F L V := by funext o j; simp [X, top, diag, e, P.prime.out.ne_zero]
  have X_one : X (1 : 𝓞 F) = diag F L (V + V') := by funext o j; simp [X, top, diag]
  have full (u) : A.HasFullNorm a (X u) := full_periodWeightProfile <| by
    cases u
    · exact (stack_diag A hν joint.snd).1
    · exact full_form A hν joint (teich P.p L _)
  let ρ := √(profileInner a a)
  have short (u) : ‖A.digitPoint a (X u)‖ ≤ ρ := A.norm_digitPoint_le (full u).isCompactlySupported
  have own (u : OnePoint (𝓞 F)) (t : ℝ≥0) (c : Fin L → ℕ) (hc : ∀ j, c j = 1 ∨ c j = e j ∧ (u = (0 : 𝓞 F) ∨ u = .infty))
      (le : ∀ j, (t : ℝ) * e j ≤ c j) : t * ρ ^ 2 ≤ ∑ j, con u (t • A.digitPoint a (X u)) (Ω j) := by
    rw [Real.sq_sqrt (profileInner_nonneg ..), ← profileInner_smul_right]
    refine Finset.sum_le_sum fun j _ => contacts j u _ _ _ (hc j) ((periodWeightProfile_compact P hν j).smul t)
      (absorbs_smul (absorbs_entry (full u).absorbsTranslation j) t) fun i μ ne => ?_
    simpa [a, e, periodWeightProfile_apply, win_eq_one_of_ne_zero (win_ne_zero_of_slants_ne_zero ne), mul_assoc] using
      mul_le_mul_of_nonneg_right (le j) ((mul_pos (pos j) hν).trans (mem ne).2.1).le
  have t0 : (0 : ℝ≥0) < ((P.p : ℝ≥0) ^ (L - 1))⁻¹ := inv_pos.2 (mod_cast pos _)
  have small (u) := own u ((P.p : ℝ≥0) ^ (L - 1))⁻¹ 1 (fun _ => .inl rfl) fun j => by
    simpa [e, inv_mul_le_iff₀ (pos _)] using pow_le_pow_right₀ ge (Nat.sub_le (L - 1) j)
  obtain ⟨ξ, norm, sees, meets⟩ := exists_sum degree short
    (fun u => (eq_sum_entries (full u)).trans (coneSum_congr fun j _ => (fibres j u).symm)) t0 small
  let γ := slant P.p ν L
  let Γ := periodic P L hν γ
  have value (j : Fin L) (i μ) (ne : a j i μ ≠ 0) : (Γ i μ : ℝ) = e j * μ := mod_cast periodic_slant P hν (win_ne_zero_of_slants_ne_zero ne)
  have weight (j : Fin L) : e j * lebesgueWeight (a j) = logInner (a j) Γ := by
    have ne : (e j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
    rw [← logInner_eq_lebesgueWeight (b := (e j : ℝ≥0)⁻¹ • Γ) fun i μ h => by simp [value j i μ h, ne], logInner_smul_right]
    simp [ne]
  replace meets := meets.mono (Finset.sum_congr rfl fun j _ => weight j).le
  have ends (u) (hu : u = ((0 : 𝓞 F) : OnePoint (𝓞 F)) ∨ u = .infty) {U} (hU : UniformMod one (P.p ^ L) U)
      (eq : X u = diag F L U) : ∑ j : Fin L, logInner (a j) Γ ≤ ∑ j, con u (pt A Γ (U ·)) (Ω j) :=
    Finset.sum_le_sum fun j _ => contacts j u _ Γ (e j) (.inr ⟨rfl, hu⟩) ((full_periodic A hν γ hU).isCompactlySupported ())
      ((full_periodic A hν γ hU).absorbsTranslation.congr fun _ _ o => congrFun₂ eq o j) fun i μ ne => (value j i μ ne).le
  have orth {U} (h : UniformMod (one.prod one) (P.p ^ L) (pair (V + V') U)) :
      ⟪P.red (A.digitPoint a (X (1 : 𝓞 F))), P.red (pt A Γ (U ·))⟫ ≤ 0 := by
    rw [X_one, periodWeightProfile_diag hν h.fst]
    exact apart_periodic hν h γ
  obtain ⟨good, exact⟩ := good_reduction meets P norm (short (1 : 𝓞 F)) t0
    (ends _ (.inl rfl) joint.fst X_zero) (ends _ (.inr rfl) joint.snd rfl) (small _)
    (fun u => cap_periodWeightProfile hν joint γ fun le => (sees fun u => le (teich P.p L u)).trans
      ((P.inner_const_le_redBundleFiltration ..).trans (inner_const_le_inner_fibre ..)))
    (orth (by simpa [add_comm] using joint.swap.pair_add_smul 1)) (orth (by simpa using joint.pair_add_smul 1))
  rw [← periodWeightProfile_diag hν joint.fst, ← X_eq, ← X_zero]
  exact schwarz_order P good t0.ne' (τ := 1) (inv_le_one_of_one_le₀ (one_le_pow₀ (mod_cast ge))) hδ
    (fun _ => by simpa using deep) norm (short _) (short _)
    (le_con meets exact (own _ _ e (fun _ => .inr ⟨rfl, .inl rfl⟩) fun j => by simp)) (le_con meets exact (small _))

theorem le_pair_stack {δ : ℝ≥0} (hδ : δ ≠ 0) {s : 𝓞 F} (deep : (δ : ℝ) ≤ P.ideal.ord (s : F)) :
    ∑ j : Fin L, P.p ^ (L - 1 - j) * lebesgueWeight (win P.p ν j) ≤
      (P.scaledPairing A hδ).pair (stack A P.p ν (diag F L V + teich P.p L s • diag F L V'))
        ((P.p ^ (L - 1) * (P.p * ν) : ℝ≥0) • stack A P.p ν (diag F L V)) := by
  set T : ℝ≥0 := P.p ^ (L - 1) * (P.p * ν)
  obtain ⟨γ, sum⟩ : ∃ γ, slant P.p ν L + γ = T • 1 := ⟨T • 1 - slant P.p ν L, DFunLike.ext _ _ fun μ =>
    add_tsub_cancel_of_le (α := ℝ≥0) ((mul_le_mul_right (min_le_right ..) _).trans (mul_one T).ge)⟩
  have split : (fun _ : Unit => periodic P L hν (slant P.p ν L)) + (fun _ => periodic P L hν γ) = T • fun _ => wins P.p ν L :=
    periodDigits_range P L hν Unit ▸ (frob P Unit).weightedDigits_add _ (γ := fun _ => _) (δ := fun _ => γ) (funext fun _ => sum)
  have whole := (full_periodic A hν 1 joint.fst).of_le_smul (c := T) (split.le.trans_eq (by rw [periodic_one]; rfl))
  have kept := (central A P L hν γ (.inl ())).preservesInner joint (central A P L hν (slant P.p ν L) (.inl ())).eqOneOnSupport
  rw [point_inl joint, point_inl joint] at kept
  have full := full_form A hν joint (teich P.p L s)
  rw [(stack_diag A hν joint.fst).2, ← A.digitPoint_smul, ← split, whole.digitPoint_add]
  refine le_trans (le_add_of_le_of_nonneg ?_ ((full_periodic A hν γ joint.fst).inner_digitPoint_nonneg
    (FiltrationCone.dependsOnVar_digitPoint.isFinitelySupported full.isLocal))) (LocalPairing.le_pairing_coneAdd_right _ _ kept)
  rw [← teichmuller_periodWeightProfile hν joint hδ deep]
  refine le_trans ?_ (LocalPairing.inner_le_pairing ..)
  rw [← A.isConeEmbedding_reduce.map_inner, full.reduce_digitPoint]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_)
    (full.profileInner_le_inner (full_periodWeightProfile full).absorbsTranslation (periodWeightProfile_compact P hν))
  rw [periodWeightProfile, logInner_smul_right, logInner_eq_lebesgueWeight fun i μ ne => ?_]
  · simp
  have mem := isSupportedIn_window _ _ _ ne
  rw [Window.firstDigitRamp_apply (by positivity), if_pos ⟨Nat.lt_one_iff.1 mem.1, mem.2⟩]

end FontaineMazurTheory.Witt
