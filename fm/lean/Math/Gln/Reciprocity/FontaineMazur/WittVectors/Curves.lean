import Gln.Reciprocity.FontaineMazur.WittVectors.SchwarzLemma

noncomputable section

open NumberField Function Discrete CatZeroCone EuclideanCone ModP DigitProfile Filter Topology
  Module LatticeBox FiltrationCone LocalFrame ResiduePoint ParabolicBundle LimitBundleFiltration
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Witt

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}

section Entries

variable {κ : Type} [Fintype κ] [DecidableEq κ] {a : κ → DigitProfile} {b : DigitProfile}
  {X T : SampleSpace → κ → 𝓞 F} {y : A}

variable (A) in
abbrev pt (b : DigitProfile) (U : SampleSpace → 𝓞 F) : A :=
  A.digitPoint (fun _ : Unit => b) fun o _ => U o

abbrev Absorbs (b : DigitProfile) (U : SampleSpace → 𝓞 F) (y : A) : Prop :=
  A.AbsorbsTranslation (fun _ : Unit => b) (fun o _ => U o) (A.reduce y)

theorem absorbs_form (h : A.AbsorbsTranslation a X (A.reduce y)) (c : κ → 𝓞 F)
    (le : ∀ k, c k ≠ 0 → b ≤ a k) {U} (eq : ∀ o, U o = ∑ k, c k * X o k) : Absorbs b U y :=
  (h.comp (d := fun _ : Unit => b) (Matrix.toLin' (Matrix.of fun _ k => c k))
    (fun _ k ne => le k (by rwa [LinearMap.toMatrix'_toLin'] at ne))).congr fun _ _ o => by simp [eq, Matrix.mulVec, dotProduct]

theorem absorbs_entry (h : A.AbsorbsTranslation a X (A.reduce y)) (k : κ) :
    Absorbs (a k) (X · k) y :=
  absorbs_form h (Pi.single k 1) (by simp [Pi.single_apply]) (by simp [Pi.single_apply])

theorem absorbs_smul {U} (h : Absorbs b U y) (t : ℝ≥0) : Absorbs (t • b) U (t • y) := by
  rw [Absorbs, A.isConeEmbedding_reduce.map_smul]
  exact AbsorbsTranslation.smul h t

theorem pt_single (hX : IsLocal X) (k : κ) : A.digitPoint (Pi.single k b) X = pt A b (X · k) := by
  rw [← A.digitPoint_comp ⟨fun _ : Unit => k, injective_of_subsingleton _⟩ hX
    (by simp +contextual [Pi.single_apply, eq_comm])]
  simp [Function.comp_def, pt]

theorem full_entry (h : A.HasFullNorm a X) (k : κ) :
    A.HasFullNorm (fun _ : Unit => a k) fun o _ => X o k :=
  h.comp_of_injective (e := fun _ : Unit => k) (injective_of_subsingleton _)

theorem eq_sum_entries (h : A.HasFullNorm a X) :
    A.digitPoint a X = coneSum .univ fun k => pt A (a k) (X · k) := by
  have sum := Finset.univ_sum_single a
  have h' : A.HasFullNorm (∑ k, Pi.single k (a k)) X := by rwa [sum]
  simpa only [sum, pt_single h.isLocal] using h'.digitPoint_sum

theorem inner_single {k k' : κ} (ne : k ≠ k') (b c : DigitProfile) :
    profileInner (Pi.single k b) (Pi.single k' c) = 0 :=
  FontaineMazurTheory.Gaussian.inner_eq_zero_of_disjoint fun i j μ h => by
    by_cases eq : i = k <;> simp_all

theorem inner_entries (h : A.HasFullNorm a X) {k k' : κ} (ne : k ≠ k') :
    ⟪pt A (a k) (X · k), pt A (a k') (X · k')⟫ = 0 := by
  have le (k) : Pi.single k (a k) ≤ a := fun i => by by_cases eq : i = k <;> simp [eq]
  rw [← pt_single h.isLocal, ← pt_single h.isLocal, h.inner_digitPoint_of_le (le k) (le k'),
    inner_single ne]

theorem translate (h : A.HasFullNorm a X) (h' : A.HasFullNorm a T) (c : κ → 𝓞 F)
    (obtuse : ⟪A.digitPoint a X, A.digitPoint a T⟫ ≤ 0) :
    A.HasFullNorm a (X + c • T) ∧
      A.digitPoint a (X + c • T) ∔ A.digitPoint a T = A.digitPoint a X ∔ A.digitPoint a T := by
  have loc : IsLocal (c • T) := h'.isLocal.comp (c • ·)
  have absorbs : A.AbsorbsTranslation a (c • T) (A.reduce (A.digitPoint a T)) :=
    (h'.absorbsTranslation.comp (d := a) (Matrix.toLin' (Matrix.diagonal c))
      (by simp +contextual [Pi.single_apply])).congr fun _ _ o => by
        simp [Matrix.mulVec_diagonal]
  have eq := h.digitPoint_add_coneAdd_of_absorbsTranslation absorbs loc obtuse
  refine ⟨(hasFullNorm_and_reduce_eq h.isCompactlySupported (h.isLocal.add loc) ?_).1, eq⟩
  rw [← dist_coneAdd_self _ (A.digitPoint a T), eq, dist_coneAdd_self, h.norm_sq_eq]

end Entries

theorem le_degree {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
    [WeightCone K M X] {ξ : LimitBundleFiltration X} {s t} {x y : X} {d : ℝ}
    (h : ξ.DegreeLE (localParabolicDegree s x ξ + localParabolicDegree t y ξ - d)) {u v}
    (hx : ⟪ξ.fibre u, x⟫ ≤ 0) (hy : ⟪ξ.fibre v, y⟫ ≤ 0) : d ≤ ξ.degree := by
  have finite : ξ.HasFiniteDegree := ⟨_, h⟩
  linarith [h.degree_le, finite.degreeLE.localParabolicDegree_le s x,
    finite.degreeLE.localParabolicDegree_le t y, inner_const_le_inner_fibre ξ u x,
    inner_const_le_inner_fibre ξ v y]

abbrev con (s : OnePoint (𝓞 F)) (y : A) (ξ : LimitBundleFiltration A) : ℝ :=
  localParabolicDegree (s.map (algebraMap _ F)) y ξ

section Meets

variable {ξ : LimitBundleFiltration A} {Test : OnePoint (𝓞 F) → A → ℝ → Prop} {Δ : ℝ}
  (meets : ξ.MeetsConditions Test Δ)
include meets

theorem degreeLE_of_meets : ξ.DegreeLE Δ := by
  simpa using meets (C := Empty) (s := Empty.elim) (z := Empty.elim) (c := Empty.elim) nofun nofun

theorem le_con (le : Δ ≤ ξ.degree) {s y b} (test : Test s y b) : b ≤ con s y ξ := by
  have := (meets (C := Unit) (fun _ => test) (injective_of_subsingleton _)).degree_le
  simp only [Finset.univ_unique, Finset.sum_singleton] at this
  linarith

theorem good_reduction (P : ResiduePoint (𝓞 F)) {ρ : ℝ} {t : ℝ≥0} {x z z' : A} (short : ‖ξ‖ ≤ ρ)
    (hx : ‖x‖ ≤ ρ) (ht : 0 < t) (zero : Test (0 : 𝓞 F) z Δ) (infty : Test .infty z' Δ)
    (one : Test (1 : 𝓞 F) (t • x) (t * ρ ^ 2))
    (cap : ∀ u, ⟪(P.redBundleFiltration ξ).fibre u, P.red z ∔ P.red z'⟫ ≤ Δ)
    (apart : ⟪P.red x, P.red z⟫ ≤ 0) (apart' : ⟪P.red x, P.red z'⟫ ≤ 0) :
    GoodCurve P ξ ∧ Δ ≤ ξ.degree := by
  set ω := P.redBundleFiltration ξ
  let K := AlgebraicClosure (ZMod P.p)
  let s : Fin 3 → OnePoint (𝓞 F) := ![(0 : 𝓞 F), .infty, (1 : 𝓞 F)]
  have inj : Injective fun w => (s w).map P.toResidue := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [s]
  have three : ω.DegreeLE (localParabolicDegree (0 : K) (P.red z) ω +
      localParabolicDegree .infty (P.red z') ω + localParabolicDegree (1 : K) (P.red (t • x)) ω -
      (Δ + Δ + t * ρ ^ 2 - Δ)) := by
    simpa [Fin.sum_univ_three, s] using P.degreeLE_redBundleFiltration_of_injective
      (meets (s := s) (z := ![z, z', t • x]) (c := ![Δ, Δ, t * ρ ^ 2])
        (fun w => by fin_cases w <;> assumption) (.of_comp inj)) inj
  have two := add_localParabolicDegree_sub_degree_le (s := ((0 : K) : OnePoint K)) (t := .infty)
    (by simp) ⟨_, three⟩ (P.red z) (P.red z')
  have at_one := localParabolicDegree_le_inner_fibre ((1 : K) : OnePoint K) (P.red (t • x)) ω
  conv_rhs at at_one => rw [P.red_smul, EuclideanCone.inner_smul_left]
  have norm_x : ‖P.red x‖ ^ 2 ≤ ρ ^ 2 :=
    pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) (by rwa [P.norm_red]) 2
  have norm_ω : ‖ω.fibre (1 : K)‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (EuclideanCone.norm_nonneg _)
    ((norm_fibre_le ..).trans (by rwa [P.norm_redBundleFiltration])) 2
  have sees : ρ ^ 2 ≤ ⟪P.red x, ω.fibre (1 : K)⟫ := le_of_mul_le_mul_left (a := (t : ℝ)) (by
    linarith [three.degree_le, cap .infty,
      inner_const_le_inner_fibre ω .infty (P.red z ∔ P.red z')]) ht
  have eq : P.red x = ω.fibre (1 : K) := eq_of_norm_sq_add_norm_sq_le_two_mul_inner (by linarith)
  rw [← eq, inner_self] at at_one
  have good : Δ ≤ ω.degree := le_degree (s := ((0 : K) : OnePoint K)) (t := .infty)
    (three.mono (by nlinarith [t.coe_nonneg])) (eq ▸ apart) (eq ▸ apart')
  refine ⟨(degreeLE_of_meets meets).mono good, good.trans (DegreeLE.degree_le ?_)⟩
  simpa using P.degreeLE_redBundleFiltration_of_injective (ω := ξ) (s := Empty.elim)
    (z := Empty.elim) (b := -ξ.degree)
    (by simpa using HasFiniteDegree.degreeLE ⟨_, degreeLE_of_meets meets⟩) nofun

end Meets

section Pencil

variable {V V' : SampleSpace → 𝓞 F} {l l' : ℝ}

variable (V V') in
abbrev pairVec := concat (fun o (_ : Unit) => V o) fun o (_ : Unit) => V' o

variable (V V') in
def top (s : OnePoint (𝓞 F)) : SampleSpace → 𝓞 F := s.elim V' fun u o => V o + u * V' o

theorem charted_top (s o k) : charted s (pairVec V V') o (.inl k) = top V V' s o := by
  cases s <;> simp [top, pairVec]

variable (hl : 0 < l) (full : A.HasFullNorm (fun _ => window 1 l l') (pairVec V V'))
include hl full

theorem exists_pencil : ∃ Ω : LimitBundleFiltration A, Ω.DegreeLE (lebesgueWeight (window 1 l l')) ∧
    (∀ u : 𝓞 F, Ω.fibre (u : F) = pt A (window 1 l l') (top V V' u)) ∧
    ∀ s y [IsCentered y] (f : DigitProfile), f.IsCompactlySupported → Absorbs f (top V V' s) y →
      (∀ i μ, window 1 l l' i μ ≠ 0 → (f i μ : ℝ) ≤ μ) → logInner (window 1 l l') f ≤ con s y Ω := by
  have inside := isSupportedIn_window 1 l l'
  have ha : IsPencilProfile 1 l l' (fun _ : Unit => window 1 l l') 0 :=
    ⟨hl, fun _ => inside, fun _ => ⟨zero_le, le_def.2 fun i μ => by simp [window_apply]⟩⟩
  have ones := eqOneOnSupport_window ha.inside
  set w := window 1 l l'
  obtain ⟨r, ne, small⟩ := (linearPolynomialCoords Unit).exists_hasSmallGaps hl ha.isSupportedIn
  have exact := hasFullContact_pencil ha ones full ne small
  have meets := exact.degreeLE_solution
  have zero (f) : logInner 0 f = 0 := by simp [logInner]
  have degree : (pencil A ha full.isLocal).degree = lebesgueWeight w := by
    simpa [pencil, gapWeight, profileInner, zero] using
      logInner_eq_lebesgueWeight (b := onAllDigits (.ramp l'.toNNReal)) (inside.ramp_eq_self_of_ne_zero hl)
  have chart {U : SampleSpace → Unit ⊕ Unit → 𝓞 F} (h : A.HasFullNorm (fun _ => w) U) (s) :
      A.HasFullNorm (fun _ => w) (charted s U) := h.randomTaylorCoeffs (ϱ := 1) (by simp) s
  have fibres (u : 𝓞 F) :
      (pencil A ha full.isLocal).solution.fibre (u : F) = pt A w (top V V' u) := by
    have single : Sum.elim (fun _ : Unit => w) (0 : Unit → _) = Pi.single (.inl ()) w :=
      funext fun k => by cases k <;> simp
    rw [exact.fibre_solution]
    show A.digitPoint _ _ = _
    rw [single, pt_single (chart full u).isLocal]
    simp only [charted_top]
  have tops (s) : (pencil A ha full.isLocal).IsCondition s (l'.toNNReal • pt A w (top V V' s))
      (pencil A ha full.isLocal).degree := by
    have h := (full_entry (chart full s) (.inl ())).absorbsTranslation
    simp only [charted_top] at h
    refine (pencil ..).isCondition_mono (isCondition_smul_of_hasFullNorm ha ones full
      (h.congr fun k _ o => charted_top s o k) _) ?_
    simp only [pencil, gapWeight, Real.toNNReal_coe]
    simp [profileMass, logMass]
  have le : (pencil A ha full.isLocal).degree ≤ (pencil A ha full.isLocal).solution.degree := by
    have two := meets (s := ![((0 : 𝓞 F) : OnePoint (𝓞 F)), .infty]) (fun _ => tops _)
      (by intro i j; fin_cases i <;> fin_cases j <;> simp)
    simp only [Fin.sum_univ_two, add_sub_cancel_right] at two
    refine le_degree two (u := ((1 : 𝓞 F) : F)) (v := ((0 : 𝓞 F) : F)) ?_ ?_ <;>
      rw [fibres, EuclideanCone.inner_smul_right] <;> refine (mul_eq_zero_of_right _ ?_).le
    · simpa [top, pairVec, add_comm] using inner_entries (chart (chart full .infty) (1 : 𝓞 F))
        (k := .inl ()) (k' := .inr ()) (by simp)
    · simpa [top, pairVec] using inner_entries full (k := .inl ()) (k' := .inr ()) (by simp)
  refine ⟨_, degree ▸ degreeLE_of_meets meets, fibres, fun s y _ f compact absorbs low => ?_⟩
  refine le_con meets le ?_
  simpa [profileInner, zero] using isCondition_smul (t := 1) (ε := 0) (s := s) ha full.isLocal
    (fun _ : Unit => compact) (by simp [full.taylorNormLoss_eq (ha.exists_le_smul ones).choose_spec])
    (b := fun _ => f) absorbs (fun k _ o => charted_top s o k) fun _ i μ ne => ⟨by simp, low i μ ne⟩

theorem exists_power (e : ℕ) [NeZero e] : ∃ Ω : LimitBundleFiltration A,
    Ω.DegreeLE (e * lebesgueWeight (window 1 l l')) ∧
    (∀ u : 𝓞 F, Ω.fibre (u : F) = pt A (window 1 l l') (top V V' ↑(u ^ e))) ∧
    ∀ (s : OnePoint (𝓞 F)) y [IsCentered y] (f : DigitProfile) (c : ℕ),
      c = 1 ∨ c = e ∧ (s = (0 : 𝓞 F) ∨ s = .infty) → f.IsCompactlySupported →
      Absorbs f (top V V' (s.map (· ^ e))) y → (∀ i μ, window 1 l l' i μ ≠ 0 → (f i μ : ℝ) ≤ c * μ) →
      logInner (window 1 l l') f ≤ con s y Ω := by
  obtain ⟨Ω, degree, fibres, contacts⟩ := exists_pencil hl full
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

theorem exists_sum {ι : Type} [Fintype ι] {Ω : ι → LimitBundleFiltration A} {d : ι → ℝ}
    (hd : ∀ j, (Ω j).DegreeLE (d j)) {x : OnePoint (𝓞 F) → A} {ρ : ℝ} (hρ : ∀ s, ‖x s‖ ≤ ρ)
    (fibres : ∀ u : 𝓞 F, x u = coneSum .univ fun j => (Ω j).fibre (u : F)) {t : ℝ≥0} (ht : 0 < t)
    (contact : ∀ s, t * ρ ^ 2 ≤ ∑ j, con s (t • x s) (Ω j)) :
    ∃ ξ : LimitBundleFiltration A, ‖ξ‖ ≤ ρ ∧
      (∀ {o b}, (∀ u : 𝓞 F, b ≤ ⟪x u, o⟫) → b ≤ ⟪ξ, LimitBundleFiltration.const o⟫) ∧
      ξ.MeetsConditions (fun s y b => b ≤ ∑ j, con s y (Ω j)) (∑ j, d j) := by
  let 𝒞 : InterpolationProblem A :=
    { fibre := x, norm := ρ, degree := ∑ j, d j
      IsCondition s y b := b ≤ ∑ j, con s y (Ω j)
      isCondition_mono h le := le.trans h
      norm_fibre_le := hρ
      sum_sub_le_inner {C _ s z c u} tests apart _ := by
        grw [Finset.sum_le_sum fun w _ => tests w, Finset.sum_comm, ← Finset.sum_sub_distrib,
          fibres, inner_comm, ← sum_inner_le_inner_coneSum]
        refine Finset.sum_le_sum fun j _ => ?_
        grw [← (hd j).degree_le, inner_comm]
        exact (parabolicDegree_le_inner_harderNarasimhanFiltration₂ (markedPointEmbedding apart) z
          ⟨_, hd j⟩).trans (inner_le_inner_fibre _ (fibre_eq_limitFibre ..).symm) }
  have exact : 𝒞.HasFullContact t := ⟨ht, contact⟩
  exact ⟨𝒞.solution, exact.isMean_solution.norm_le, exact.le_inner_solution, exact.degreeLE_solution⟩

theorem schwarz_order (P : ResiduePoint (𝓞 F)) {Ω : LimitBundleFiltration A} (good : GoodCurve P Ω)
    {σ τ δ : ℝ≥0} (hσ : σ ≠ 0) (le : σ ≤ τ) (hδ : δ ≠ 0) {s : 𝓞 F}
    (congr : s ≠ 0 → (δ : ℝ) ≤ τ * P.ideal.ord (s : F)) {ρ : ℝ} {x y : A}
    (hΩ : ‖Ω‖ ≤ ρ) (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) (at_zero : τ * ρ ^ 2 ≤ con (0 : 𝓞 F) (τ • x) Ω)
    (at_s : σ * ρ ^ 2 ≤ con s (σ • y) Ω) : (P.scaledPairing A hδ).SamePairing y x := by
  have hτ : 0 < τ := (pos_of_ne_zero hσ).trans_le le
  have hε : δ / σ ≠ 0 := div_ne_zero hδ hσ
  let B := P.smallDisc (G := A) (δ / σ) s
  have full {w : A} (hw : ‖w‖ ≤ ρ) (big : σ * ρ ^ 2 ≤ B.pair Ω (.const (σ • w))) (η : A) :
      (limitLatticePairing P.ideal).pair η (δ • w) = (δ / σ : ℝ≥0) * B.pair (.const η) (σ • Ω) := by
    have same : B.defect (σ • Ω) (.const (σ • w)) ≤ 0 := by
      rw [BusemannPairing.defect, norm_const, B.smul_left, EuclideanCone.norm_smul,
        EuclideanCone.norm_smul, mul_pow, mul_pow]
      grw [← big, pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) hΩ,
        pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) hw]
      linarith
    rw [B.pair_eq_of_defect_nonpos _ same, P.smallDisc_const hε, P.scaledPairing_pair, smul_smul,
      div_mul_cancel₀ _ hσ, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 hε)]
  have far := (schwarz_degreeLE P (s := s) (t := 0) hε (div_ne_zero hσ hτ.ne')
    ((div_le_one hτ).2 le) (fun ne => by
      rw [sub_zero] at ne ⊢
      rw [mul_comm, div_mul_div_cancel₀ hσ, NNReal.coe_div, div_le_iff₀' (by positivity)]
      exact congr ne) good (τ • x)).degree_le
  have near := (schwarz_degreeLE P (s := s) (t := s) hε one_ne_zero le_rfl (by simp) good
    (σ • y)).degree_le
  rw [one_smul, NNReal.coe_one] at near
  rw [smul_smul, div_mul_cancel₀ _ hτ.ne'] at far
  have scaled := mul_le_mul_of_nonneg_left at_zero (σ / τ).coe_nonneg
  rw [← mul_assoc, ← NNReal.coe_mul, div_mul_cancel₀ _ hτ.ne'] at scaled
  simp only [con, OnePoint.map_some] at scaled at_s
  intro η
  rw [P.scaledPairing_pair, P.scaledPairing_pair, full hy (by linarith), full hx (by linarith)]

end FontaineMazurTheory.Witt
