import Gln.Reciprocity.FontaineMazur.Windows.SummandRemoval
import Gln.ForMathlib.Compatibility.MemLp

open Filter Topology NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Window

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ α β : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P F}

open LatticeBox Module FontaineMazurTheory.Primes

variable {a : κ → DigitProfile} {ε : ℝ}

open scoped House in
theorem exists_house_le {R : Type} [CommRing R] (C : SplittingHoms F R κ) (ω : Basis κ ℤ R) {Y : SampleSpace → R} (hY : IsLocal Y) :
    ∃ c : ℝ, ∀ (q Q : ℕ) (e : κ → ZMod q) (e' : κ → ZMod Q) o k, 0 < q → q ≤ Q →
      house (C.hom (boxRep ω e + boxRep ω e' + Q • Y o) k : F) ≤ exp (log Q + c) := by
  obtain ⟨B, hB⟩ := (hY.comp fun y => ‖C.hom y‖).finite_range.bddAbove
  have box {q} (pos : 0 < q) (e : κ → ZMod q) : ‖C.hom (boxRep ω e)‖ ≤ q * ∑ i, ‖C.hom (ω i)‖ := by
    have : NeZero q := ⟨pos.ne'⟩
    rw [boxRep, Basis.equivFun_symm_apply, map_sum, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun i _ => ?_
    grw [map_zsmul, norm_zsmul_le, ZMod.cast_eq_val, Int.norm_natCast, (e i).val_le]
  refine ⟨2 * ∑ i, ‖C.hom (ω i)‖ + B, fun q Q e e' o k pos le => (norm_le_pi_norm (C.hom _) k).trans ?_⟩
  have hQ := pos.trans_le le
  grw [map_add, map_add, norm_add₃_le, box pos, box hQ, map_nsmul, norm_nsmul_le, show ‖C.hom (Y o)‖ ≤ B from hB ⟨o, rfl⟩, le,
    Real.exp_add, Real.exp_log (by positivity), ← Real.add_one_le_exp]
  linarith [Q.cast_nonneg (α := ℝ)]

theorem log_residueChar_le (𝔭 : HeightOneSpectrum (𝓞 F)) : log 𝔭.residueChar ≤ finrank ℚ F * 𝔭.normalizedLogNorm := by
  have pos := 𝔭.logNorm_pos
  rw [HeightOneSpectrum.normalizedLogNorm, mul_div_cancel₀ _ (mod_cast finrank_pos.ne')]
  rw [HeightOneSpectrum.logNorm_eq_inertiaDeg_mul] at pos ⊢
  exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => by simp [h] at pos))

theorem eventually_defect_twist_le {R : Type} [CommRing R] {C : SplittingHoms F R κ} (ω : Basis κ ℤ R)
    (sep : ∀ᶠ Q in atTop, ∀ 𝔮 : HeightOneSpectrum (𝓞 F), 𝔮.residueChar = Q → ∃ φ, (Windows.frame X C ω 𝔮).IsFrobenius φ)
    {Y : SampleSpace → R} (hY : IsLocal Y) (low : ∀ k, IsLow (a k)) (full : AlwaysFull X a (C.hom ∘ Y)) (hε : 0 < ε) :
    ∀ᶠ p in atTop, ∀ {Λ} {G : Ground Λ} [Registers G] {P} {V : FieldDepths P F} (W : ReceivesPaths X G V)
      (𝔭 : HeightOneSpectrum (𝓞 F)), 𝔭.residueChar = p → ∀ φ, (Windows.frame X C ω 𝔭).IsFrobenius φ → ∀ j u a',
      twist φ j (fun k => dilate u (a k)) = a' → AlwaysFull X a' (C.hom ∘ Y) →
      defect (exp u • V 𝔭) (W.window (fun k => dilate u (a k)) (C.hom ∘ Y)) (W.window a' (C.hom ∘ Y)) +
        defect (exp u • V 𝔭) (W.window a' (C.hom ∘ Y)) (W.window (fun k => dilate u (a k)) (C.hom ∘ Y)) ≤ ε * size (exp u • V 𝔭) := by
  obtain ⟨lo, pos, n, inside⟩ := exists_isSupportedIn full.oneDigit
  obtain ⟨ϱ, bounded⟩ := exists_le_smul_one a
  obtain ⟨c, house⟩ := exists_house_le C ω hY
  obtain ⟨I, f, eq⟩ := hY.exists_eq_comp_pattern
  let γ (_ : κ) := firstDigitRamp lo (2 ^ n * lo)
  have value (k j μ) (ne : a k j μ ≠ 0) : (γ k j μ : ℝ) = μ := (firstDigitRamp_apply pos.le ..).trans (if_pos (by simpa using inside k ne))
  have le : a ≤ γ := fun k j μ => (eq_or_ne (a k j μ) 0).elim (·.trans_le zero_le) fun ne =>
    (low k j μ (pos.trans (inside k ne).2.1)).trans (value k j μ ne).ge
  have weight : ∑ k, lebesgueWeight (a k) = profileInner a γ :=
    Finset.sum_congr rfl fun k _ => (DigitProfile.logInner_eq_lebesgueWeight (value k)).symm
  obtain ⟨B, hB, hB'⟩ := exists_ge_ge √(profileInner γ γ) (ϱ * √(entropy (pattern I)))
  have B0 := (Real.sqrt_nonneg _).trans hB
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt hε (4 * B)
  obtain ⟨t, t0, t1, ht⟩ : ∃ t : ℝ≥0, 0 < t ∧ t ≤ 1 ∧ B ^ 2 * t ≤ η ^ 2 / 2 := by
    obtain ⟨t, t0, lt⟩ := exists_pos_mul_lt (show 0 < η ^ 2 / 2 by positivity) (B ^ 2)
    lift t to ℝ≥0 using t0.le
    exact ⟨min t 1, lt_min t0 one_pos, min_le_right .., by grw [min_le_left, lt]⟩
  obtain ⟨r, r0, hr⟩ := exists_pos_mul_lt (show 0 < t * η ^ 2 / 4 by positivity) (2 * B + 6 * finrank ℚ F * (1 + B))
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (2 ^ n), eventually_forall_ge_atTop.2 (sep.and <|
    (Nat.cofinite_eq_atTop ▸ (ramified F).eventually_cofinite_notMem).and <|
    ((lim.const_mul_atTop r0).eventually_ge_atTop ((profileInner a γ + r) * c)).and <|
    (tendsto_atTop_add_const_right _ c lim).eventually (eventually_height X full.oneDigit r0))] with p wide large
  rintro Λ G _ P V W 𝔭 rfl φ h j u _ rfl full'
  have two := 𝔭.residueChar_prime.two_le
  obtain ⟨Q, hQ, above, below⟩ := Nat.exists_prime_lt_and_le_two_mul (𝔭.residueChar ^ 2) (by positivity)
  have lt : 𝔭.residueChar < Q := by nlinarith
  obtain ⟨sep, good, tiny, height⟩ := large Q lt.le
  refine (W.removal (γ := fun k => dilate u (γ k)) (ϱ := ϱ) h hQ good lt sep (uniform_pattern I) (eq ▸ fun _ _ e => congrArg f e)
    (mul_pos pos (Real.exp_pos u)) (Real.exp_pos u).le
    (fun k => (isSupportedIn_dilate u (isSupportedIn_firstDigitRamp _ _)).mono le_rfl le_rfl (by rw [mul_assoc]; gcongr; exact_mod_cast wide))
    (fun k => dilate_mono u (le k)) (fun k μ h => (le_div_iff₀' (Real.exp_pos u)).1 (isLow_firstDigitRamp pos.le _ 0 _ (by positivity)))
    (dilate_le_smul bounded u) (full.dilate u) full' (by rwa [profileInner_dilate fun _ => ⟨_, pos, _, isSupportedIn_firstDigitRamp _ _⟩]) hB'
    (fun Y' shape full => height W _ (by simpa using full.dilate (-u)) (fun o k => ?_) u) t0 t1 hη.le ?_).trans
    (mul_le_mul_of_nonneg_right small.le (size_nonneg (smul_nonneg (Real.exp_pos u).le (V.nonneg 𝔭))))
  · obtain ⟨e, e', eq⟩ := shape o
    rw [Function.comp_apply, eq]
    exact house _ _ e e' o k (NeZero.pos _) above.le
  have N0 := 𝔭.normalizedLogNorm_pos
  have size : log Q ≤ 3 * (finrank ℚ F * 𝔭.normalizedLogNorm) := by
    grw [← log_residueChar_le, Real.log_le_log (x := Q) (y := (𝔭.residueChar : ℝ) ^ (3 : ℕ)) (mod_cast hQ.pos)
      (by norm_cast; nlinarith), Real.log_pow, Nat.cast_ofNat]
  simp only [size_smul, V.size_eq, P.size_eq hQ, profileInner_dilate full.oneDigit, weight, Function.comp_apply] at tiny ⊢
  linear_combination exp u * (tiny + 2 * r * (1 + B) * size + 𝔭.normalizedLogNorm * (hr.le + t / 2 * ht))

variable [IsGalois ℚ F] {U : SampleSpace → κ → 𝓞 F} (low : ∀ k, IsLow (a k)) (full : ∀ g : Gal(F/ℚ), AlwaysFull X a fun o k => g • U o k)
  (hε : 0 < ε)
include low full hε

theorem eventually_frobenius : ∀ᶠ p : ℕ in atTop,
    ∀ {Λ} {G : Ground Λ} [Registers G] {P} {V : FieldDepths P F} (W : ReceivesPaths X G V) g, ∀ 𝔭 ∈ places F p g, ∀ (j : ℕ) u (τ : Gal(F/ℚ)),
    letI x := W.window (fun k => dilate u (a k)) fun o k => τ • U o k
    letI x' := W.window (fun k => dilate (u + j * log p) (a k)) fun o k => (g ^ j * τ) • U o k
    defect (exp u • V 𝔭) x x' + defect (exp u • V 𝔭) x' x ≤ ε * size (exp u • V 𝔭) := by
  classical
  obtain ⟨ω⟩ : Nonempty (Basis Gal(F/ℚ) ℤ (𝓞 F)) := ⟨(finBasis ℤ (𝓞 F)).reindex (Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, RingOfIntegers.rank, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]))⟩
  let C := (SplittingHoms.galois (L := F)).pi κ
  let A (τ : Gal(F/ℚ)) (k : κ × Gal(F/ℚ)) := if k.2 = τ then a k.1 else 0
  have hU : IsLocal U := by simpa using (full 1).isLocal
  have eq (τ) : path X (A τ) (C.hom ∘ U) = path X a fun o k => τ • U o k := funext fun u => by
    rw [path, ← X.digitPoint_comp (.sectL κ τ) (hU.comp _) (by simp +contextual [A, eq_comm])]
    exact congrArg₂ _ (funext fun k => by simp [A]) rfl
  have one (τ k) : OneDigit (A τ k) := ((full 1).oneDigit k.1).of_le_smul (t := 1) (by simp only [A]; split_ifs <;> simp)
  have fullA (τ) : AlwaysFull X (A τ) (C.hom ∘ U) := ⟨one τ, fun u =>
    (hasFullNorm_and_reduce_eq (fun k => ((one τ k).dilate u).isCompactlySupported) (hU.comp _) (by
      rw [← path, eq, path, ((full τ).full u).norm_sq_eq, profileInner, Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun k _ => by rw [Finset.sum_eq_single τ] <;> simp +contextual [A, logInner])).1⟩
  have sep := eventually_isFrobenius (A := X) ω
  filter_upwards [sep, eventually_all.2 fun τ => eventually_defect_twist_le (C := C) (ω.power κ)
    (sep.mono (by rintro _ h 𝔮 rfl; exact ⟨_, h κ rfl (exists_actsAsPow_residueChar 𝔮).choose_spec⟩)) hU
    (fun k j μ h => by simp only [A]; split_ifs; exacts [low _ j μ h, h.le]) (fullA τ) hε] with p sep main Λ G _ P V W g 𝔭 mem j u τ
  obtain ⟨rfl, acts⟩ := mem_places.1 mem
  have pow (k) : ((Frobenius.ofMul 𝔭.point.p κ g⁻¹).c ^ j) k = (k.1, (g ^ j)⁻¹ * k.2) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [Frobenius.ofMul, pow_succ, mul_assoc]
  simpa only [ReceivesPaths.window, path_dilate, eq] using main τ W 𝔭 rfl _ (sep κ rfl acts) j u _
    (funext fun k => by simp only [twist, pow, dilate_dilate, A, inv_mul_eq_iff_eq_mul, add_comm])
    ((fullA (g ^ j * τ)).dilate (u + j * log 𝔭.residueChar))

theorem ReceivesPaths.eventually_frobenius (W : ReceivesPaths X G V) : ∀ᶠ p : ℕ in atTop, ∀ g (j : ℕ) u (τ : Gal(F/ℚ)),
    letI x := W.window (fun k => dilate u (a k)) fun o k => τ • U o k
    letI x' := W.window (fun k => dilate (u + j * log p) (a k)) fun o k => (g ^ j * τ) • U o k
    defect (exp u • V.galois p g) x x' + defect (exp u • V.galois p g) x' x ≤ ε * size (exp u • V.galois p g) := by
  filter_upwards [Window.eventually_frobenius low full hε, Nat.cofinite_eq_atTop ▸ (ramified F).eventually_cofinite_notMem]
    with p h good g j u τ
  have := Finset.sum_le_sum fun 𝔭 mem => h W g 𝔭 mem j u τ
  simpa only [V.galois_apply good, defect, pairing_smul_sum (Real.exp_pos u).le, size_smul, size_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] using this

omit [IsGalois ℚ F] full in
theorem ReceivesPaths.eventually_frobenius_rat {X : FiltrationCone ℚ} {V : FieldDepths P ℚ} (W : ReceivesPaths X G V)
    {U : SampleSpace → κ → 𝓞 ℚ} (full : AlwaysFull X a U) : ∀ᶠ p : ℕ in atTop, ∀ u,
    letI x := W.window (fun k => dilate u (a k)) U
    letI x' := W.window (fun k => dilate (u + log p) (a k)) U
    defect (exp u • P p) x x' + defect (exp u • P p) x' x ≤ ε * size (exp u • P p) := by
  let _ : Algebra ℚ ℚ := DivisionRing.toRatAlgebra
  have : IsGalois ℚ ℚ := by convert IsGalois.self ℚ; skip
  have one (g : Gal(ℚ/ℚ)) : g = 1 := AlgEquiv.ext fun x => by simp
  filter_upwards [W.eventually_frobenius (U := U) low (fun g => by simpa [one g] using full) hε] with p h u
  rw [← V.galois.sum_eq notMem_ramified_rat, Fintype.sum_eq_single 1 fun g ne => (ne (one g)).elim]
  simpa using h 1 1 u 1

end FontaineMazurTheory.Window
