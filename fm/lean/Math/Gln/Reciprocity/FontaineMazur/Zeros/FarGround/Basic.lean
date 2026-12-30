import Gln.Reciprocity.FontaineMazur.Zeros.FarGround.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Square.LeadingTerms
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Approximation
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.ThinBumps
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor
import Gln.Reciprocity.FontaineMazur.Ground.Product.Reduction
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Chart
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Degree

noncomputable section

open MeasureTheory Real Set Topology MetricLattice
open Filter hiding map_sup map_inf

namespace FontaineMazurTheory.Zeros.Far

open Cover Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {E E' : Bundle Λ} {Q : Form K}
  {c : Chart Λ (volume : Measure (Pt K))} {S old far : (Pt K → ℝ) → E.Sub} {P D D' F L f ψ : Pt K → ℝ} {ε η : ℝ}

theorem eventually_thinAt (pos : 0 < η) : ∀ᶠ ψ in thin K, ThinAt η 1 ψ := by
  filter_upwards [thin_le pos, thin_dist_lt pos] with ψ le near y hy using ⟨(near y hy).le, le y⟩

theorem thinAt_of_le {x : Pt K} (h : ThinAt η x ψ) (nonneg : 0 ≤ f) (le : f ≤ ψ) : ThinAt η x f := fun y hy =>
  (h y (((nonneg y).lt_of_ne' hy).trans_le (le y)).ne').imp_right (le y).trans

theorem admissible_one (h : IsSlight D) : Admissible 1 D := h.admissible.mono_degree (by norm_num)

theorem exists_fits (hF : IsBump F) (pos : 0 < ε) : ∃ F', IsTestDivisor F' ∧ F' ≤ F ∧ deg F - ε ≤ deg F' ∧
    ∃ η > 0, ∀ x ψ, ThinAt η x ψ → Fits F ψ (left x F') := by
  obtain ⟨F₁, h₁, le₁, deg₁, η, hη, fits⟩ := hF.exists_fits (half_pos pos)
  obtain ⟨F₂, h₂, le₂, -, deg₂, -⟩ := h₁.exists_test_below (half_pos pos)
  refine ⟨F₂, h₂, le₂.trans le₁, by linarith, η, hη, fun x ψ h =>
    (fits x ψ (fun y => ?_) fun y hy => (h y hy).1).mono le_rfl le_rfl (left_mono x le₂)⟩
  by_cases hy : ψ y = 0
  exacts [hy ▸ hη.le, (h y hy).2]

theorem eventually_apart (hF : IsBump F) (hψ : IsBump ψ) : ∀ᶠ u in atBot, F ⊓ left (.central u) ψ ≤ 0 := by
  obtain ⟨R, -, near⟩ := hF.exists_livesNear
  obtain ⟨R', -, near'⟩ := hψ.exists_livesNear
  filter_upwards [eventually_lt_atBot (-R - R')] with u lt x
  by_contra! h
  obtain ⟨h₁, h₂⟩ := lt_min_iff.1 h
  have a := abs_le.1 (near _ h₁.ne')
  have b := abs_le.1 (near' _ h₂.ne')
  simp only [Pt.mul_u, Pt.inv_u, Pt.central_u] at b
  linarith [a.1, b.2]

theorem deg_sup_of_apart (hD : IsBump D) (hF : IsBump F) (h : D ⊓ F ≤ 0) : deg (D ⊔ F) = deg D + deg F := by
  rw [← deg_sup_add_deg_inf hD.integrable hF.integrable, le_antisymm h (hD.inf hF).nonneg, deg_zero, add_zero]

variable (Q) in
theorem form_zero (x : Pt K) : Q 0 x = 0 := by simpa using Q.map_smul IsTest.zero 0 x

variable (Q) in
theorem exists_bound (h : IsTest D) : ∃ C, ∀ x, 0 < D x → x.freq ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, -(t * Q D x) ≤ C := by
  obtain ⟨C, le⟩ := h.hasCompactSupport.isCompact.bddAbove_image (Pt.continuous_frequency.max (Q.continuous h).abs).continuousOn
  refine ⟨C, fun x hx => (max_le_iff.1 (le ⟨x, subset_tsupport _ hx.ne', rfl⟩)).imp_right fun le t ht => ?_⟩
  nlinarith [neg_abs_le (Q D x), abs_nonneg (Q D x), ht.1, ht.2]

variable (Q) in
theorem exists_slope_bound (h : IsTest D) :
    ∃ M, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < D x → x.freq - (Q 0 x + t * Q D x) ≤ M :=
  let ⟨C, le⟩ := exists_bound Q h
  ⟨C + C, fun t ht x hx => by linarith [form_zero Q x, (le x hx).1, (le x hx).2 t ht]⟩

variable (c) in
theorem depth_nonneg (h : IsBump f) : 0 ≤ c f := c.nonneg h.integrable h.nonneg

variable (c) in
theorem size_depth (h : IsBump f) : size (c f) = deg f := c.size_eq h.integrable

structure Roch (S : (Pt K → ℝ) → E.Sub) : Prop where
  sup : ∀ {D D'}, IsDivisor D → IsDivisor D' → S (D ⊔ D') = S D ⊓ S D'
  val_eq : ∀ {D}, IsDivisor D → val (S D) = max (1 - deg D) 0

theorem Roch.map (h : Roch S) (e : Embedding E E') : Roch fun D => e.sub (S D) :=
  ⟨fun a b => by rw [h.sup a b, map_inf], fun a => by rw [e.val_sub, h.val_eq a]⟩

theorem Roch.anti (h : Roch S) (hD : IsDivisor D) (hD' : IsDivisor D') (le : D ≤ D') : S D' ≤ S D := by
  rw [← sup_eq_right.2 le, h.sup hD hD']; exact inf_le_left

theorem Roch.val_le (h : Roch S) {T : (Pt K → ℝ) → E.Sub} (h' : Roch T) (hD : IsDivisor D) (hD' : IsDivisor D')
    (nonneg : 0 ≤ ε) (le : deg D' ≤ deg D + ε) : val (S D) ≤ val (T D') + ε := by
  rw [h.val_eq hD, h'.val_eq hD', ← max_add_add_right]
  exact max_le_max (by linarith) (by linarith)

structure IsFar (c : Chart Λ (volume : Measure (Pt K))) (Q : Form K) (old far : (Pt K → ℝ) → E.Sub) : Prop where
  riemannRoch_copy : Roch old
  roch_far : Roch far
  degGE : ∀ P, (old P).DegGE 0
  val_inf : ∀ {P D}, IsDivisor P → IsDivisor D → val (old P ⊓ far D) = max (1 - deg P - deg D) 0
  down : ∀ {L D F f}, IsBump L → IsBump D → IsBump F → IsBump f → Fits F f D →
    (old L ⊓ far F).red (c f) ≤ (old (L + D)).red (c f)
  up : ∀ {D L F f}, IsBump D → IsBump L → IsBump F → Admissible 1 (L + F) → IsBump f →
    (∀ y u, 0 < f y → 0 < F u → F u + f y / u.freq ≤ D (y * u)) → (old D ⊓ far L).red (c f) ≤ (far (L + F)).red (c f)
  slopesLE : ∀ {L D a}, IsTestDivisor L → IsTestDivisor D → Admissible 1 (L + D) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < D x → x.freq - (Q L x + t * Q D x) ≤ a) → SlopesLE Sub.deg (far (L + D)) (far L) a

theorem IsFar.map (h : IsFar c Q old far) (e : Embedding E E') :
    IsFar c Q (fun D => e.sub (old D)) fun D => e.sub (far D) where
  riemannRoch_copy := h.riemannRoch_copy.map e
  roch_far := h.roch_far.map e
  degGE P := e.degGE_sub (h.degGE P)
  val_inf a b := by rw [← map_inf, e.val_sub, h.val_inf a b]
  down a b d f fits := by rw [← map_inf, e.red_sub_le]; exact h.down a b d f fits
  up a b d adm f le := by rw [← map_inf, e.red_sub_le]; exact h.up a b d adm f le
  slopesLE a b adm le := e.slopesLE (h.slopesLE a b adm le)

theorem IsFar.exists_up (h : IsFar c Q old far) (hP : IsBump P) (x : Pt K) (pos : 0 < ε) :
    ∃ f, IsBump f ∧ f ≤ right x P ∧ x.freq * deg P ≤ deg f + ε ∧ ∃ η > 0, ∀ {L ψ}, IsBump L → IsBump ψ →
      Admissible 1 (L + ψ) → ThinAt η x ψ → (old P ⊓ far L).red (c f) ≤ (far (L + ψ)).red (c f) := by
  obtain ⟨P', hP', le, -, close, θ, hθ, below⟩ := hP.exists_test_below (div_pos (half_pos pos) x.frequency_pos₂)
  have close := mul_le_mul_of_nonneg_left close x.frequency_pos₂.le
  rw [mul_add, mul_div_cancel₀ _ x.frequency_pos₂.ne'] at close
  have : ∀ᶠ η in 𝓝 (0 : ℝ), x.freq * deg P < exp (-η) * (x.freq * deg P') + ε :=
    continuousAt_const.eventually_lt (by fun_prop) (by simp; linarith)
  obtain ⟨η, hη, lt, small⟩ := (this.and (eventually_le_nhds hθ)).exists_gt
  have hf := (hP'.isBump.right x).smul (exp_pos (-η)).le
  refine ⟨_, hf, fun y => ?_, by simpa using lt.le, η, hη, fun hL hψ adm thin => h.up hP hL hψ adm hf fun y u hy hu => ?_⟩
  · exact (mul_le_of_le_one_left ((hP'.right x).apply_nonneg y) (exp_le_one_iff.2 (by linarith))).trans (right_mono x le y)
  obtain ⟨near, low⟩ := thin u hu.ne'
  have := below (y * x) (y * u) (fun e => by simp [e] at hy) (by simpa using near.trans small)
  have : (exp (-η) • right x P') y / u.freq ≤ P' (y * x) := by
    have := Pt.frequency_le_of_dist_le (dist_comm u x ▸ near)
    rw [div_le_iff₀ u.frequency_pos₂, Pi.smul_apply, smul_eq_mul, right_apply, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    nlinarith [hP'.apply_nonneg (y * x)]
  linarith

theorem IsFar.slopesLE_inf (h : IsFar c Q old far) (hP : IsBump P) (x : Pt K) (pos : 0 < ε) :
    ∃ η > 0, ∀ {L ψ a}, IsTestDivisor L → IsTestDivisor ψ → IsSlight (L + ψ) → ThinAt η x ψ →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z, 0 < ψ z → z.freq - (Q L z + t * Q ψ z) ≤ a) →
      SlopesLE Sub.deg (old P ⊓ far (L + ψ)) (old P ⊓ far L) (a - x.freq * deg P + ε) := by
  obtain ⟨f, hf, -, close, η, hη, up⟩ := h.exists_up hP x pos
  refine ⟨η, hη, fun hL hψ slight thin le => ?_⟩
  have s := h.slopesLE hL hψ (admissible_one slight) le
  have := (Morphism.of_red_le (depth_nonneg c hf) (up hL.isBump hψ.isBump (admissible_one slight) thin)).slopesLE s
    ((h.degGE P).1.inf s.finDeg_right) inf_le_right
  rw [inf_assoc, inf_eq_right.2 s.le, size_depth c hf] at this
  exact this.mono (by linarith)

variable [IsSpace E]

theorem Roch.zero (h : Roch S) : S 0 = ⊤ := eq_of_le_of_val_le le_top (by simp [h.val_eq .zero, IsSpace.dim_eq])

theorem Roch.eq_bot (h : Roch S) (hψ : IsBump ψ) (pos : 0 < deg ψ) {U : E.Sub}
    (le : ∀ᶠ u in atBot, U ≤ S (left (.central u) ψ)) : U = ⊥ := by
  have key (n : ℕ) : ∃ F, IsBump F ∧ deg F = n * deg ψ ∧ U ≤ S F := by
    induction n with
    | zero => exact ⟨0, .zero, by simp, h.zero ▸ le_top⟩
    | succ n ih =>
      obtain ⟨F, hF, e, le'⟩ := ih
      obtain ⟨u, le, apart⟩ := (le.and (eventually_apart hF hψ)).exists
      have hu := hψ.left (.central u)
      exact ⟨_, hF.sup hu, by simp [deg_sup_of_apart hF hu apart, e, add_mul],
        h.sup hF.isDivisor hu.isDivisor ▸ le_inf le' le⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / deg ψ)
  obtain ⟨F, hF, e, le⟩ := key n
  refine CompleteMetricLattice.eq_bot_of_val_nonpos ((val_mono le).trans ?_)
  simpa [h.val_eq hF.isDivisor, e] using (div_le_iff₀ pos).1 hn

namespace IsFar

variable (h : IsFar c Q old far)
include h

theorem red_far_le (hD : IsBump D) (hF : IsBump F) (hf : IsBump f) (fits : Fits F f D) :
    (far F).red (c f) ≤ (old D).red (c f) := by
  simpa [h.riemannRoch_copy.zero] using h.down .zero hD hF hf fits

theorem exists_slopesLE_top (hD : IsSlight D) : ∃ M, SlopesLE Sub.deg (far D) ⊤ M :=
  (exists_slope_bound Q hD.toIsTest).imp fun _ le => by
    simpa [h.roch_far.zero] using h.slopesLE .zero hD.1 (by simpa using admissible_one hD) le

theorem finDeg (hD : IsSlight D) : (far D).FinDeg := (h.exists_slopesLE_top hD).choose_spec.finDeg_left

theorem eventually_slopesLE (pos : 0 < ε) : ∀ᶠ ψ in thin K, IsTest ψ → SlopesLE Sub.deg (far ψ) ⊤ (1 + ε) := by
  have : ∀ᶠ ψ in thin K, IsTest ψ → ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < ψ x → -(t * Q ψ x) ≤ ε / 2 := by
    refine eventually_thin.2 ⟨1, one_pos, fun χ _ _ _ => ?_⟩
    by_cases test : IsTest χ
    · obtain ⟨C, le⟩ := exists_bound Q test
      have : ∀ᶠ s in 𝓝 (0 : ℝ), s * C < ε / 2 := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
      filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with s (lt : _ < _) (hs : 0 < s) _ t ht x hx
      rw [Q.map_smul test]
      nlinarith [(le x (pos_of_mul_pos_right hx hs.le)).2 t ht]
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) k
      exact (test (by simpa [hs.ne'] using k.smul s⁻¹)).elim
  filter_upwards [this, thin_isBump, thin_admissible one_pos, thin_livesNear (log_pos (by linarith : 1 < 1 + ε / 2))]
    with ψ le hψ adm near test
  have := h.slopesLE (a := 1 + ε) .zero ⟨test, hψ.1⟩ (by simpa) fun t ht x hx => by
    have := near.frequency_le_of_livesNear hx.ne'
    rw [zero_add, exp_log (by positivity)] at this
    linarith [le test t ht x hx, form_zero Q x]
  simpa [h.roch_far.zero] using this

theorem slopesLE_bot (hD : IsSlight D) (null : NearlyNull Q ε D) : SlopesLE Sub.deg ⊥ (far D) (ε - wt D) := by
  refine .of_forall_gt fun b lt => ?_
  obtain ⟨ψ, hψ, pos, adm⟩ := ((frequently_thin_isTestDivisor (K := K)).and_eventually
    (thin_deg_pos.and (thin_admissible (by norm_num : (0 : ℝ) < 2⁻¹)))).exists
  obtain ⟨C, bound⟩ := exists_bound Q hψ.1
  have low : ∀ᶠ u in atBot, SlopesLE Sub.deg (far (D + left (.central u) ψ)) (far D) b := by
    have := (tendsto_exp_atBot.mul_const (C * |1 - deg D + ε| + C)).eventually_le_const (u := b - (ε - wt D)) (by simpa)
    filter_upwards [this] with u small
    refine h.slopesLE hD.1 (hψ.left _) ((hD.admissible.add (adm.left _)).mono_degree (by norm_num)) fun t ht x hx => ?_
    obtain ⟨x, rfl⟩ := mul_left_surjective (Pt.central u) x
    obtain ⟨b₁, b₂⟩ := bound x (by simpa using hx)
    have n := (abs_le.1 (null (.central u * x))).2
    have : x.freq * (1 - deg D + ε) - t * Q ψ x ≤ C * |1 - deg D + ε| + C := by
      nlinarith [b₂ t ht, x.frequency_pos₂, le_abs_self (1 - deg D + ε), abs_nonneg (1 - deg D + ε)]
    rw [Q.map_left hψ.1]
    simp only [Pt.frequency_mul, Pt.frequency_central] at n ⊢
    nlinarith [mul_le_mul_of_nonneg_left this (exp_pos u).le]
  have := SlopesLE.iInf (f := Sub.deg) (a := b) (X := fun X : {X // SlopesLE Sub.deg X (far D) b} => X.1) (h.finDeg hD)
    fun X => by rw [inf_eq_right.2 X.2.le]; exact X.2
  convert this
  refine (h.roch_far.eq_bot hψ.isBump pos (low.mono fun u s => inf_le_right.trans (iInf_le_of_le ⟨_, s⟩ ?_))).symm
  exact h.roch_far.anti (hψ.left _).isDivisor (hD.1.add (hψ.left _)).isDivisor (le_add_of_nonneg_left hD.nonneg)

end IsFar

variable (c) in
structure Specialises (Y Z : E.Sub) : Prop where
  degGE : Z.DegGE 0
  le : ∀ ε > 0, ∀ᶠ f in thin K, lengthMod (c f) Y Z ≤ ε * deg f

variable {Y Y' Z Z' : E.Sub}

omit [IsSpace E] in
theorem Specialises.refl (h : Z.DegGE 0) : Specialises c Z Z :=
  ⟨h, fun _ pos => thin_deg_pos.mono fun _ h => by simpa using (mul_pos pos h).le⟩

theorem Specialises.inf (h : Specialises c Y Z) (h' : Specialises c Y' Z') : Specialises c (Y ⊓ Y') (Z ⊓ Z') := by
  refine ⟨h.1.inf_zero h'.1, fun ε pos => ?_⟩
  filter_upwards [h.2 _ (half_pos pos), h'.2 _ (half_pos pos), thin_isBump] with f a b hf
  have : lengthMod (c f) (Y ⊓ Y') Z ≤ lengthMod (c f) Y Z := lengthMod_mono le_rfl inf_le_left le_rfl
  have : lengthMod (c f) (Y ⊓ Y') Z' ≤ lengthMod (c f) Y' Z' := lengthMod_mono le_rfl inf_le_right le_rfl
  linarith [lengthMod_inf_le (depth_nonneg c hf) (Y ⊓ Y') Z Z', contact_eq_zero_of_degGE (depth_nonneg c hf) h.1 h'.1]

omit [IsSpace E] in
theorem Specialises.val_le (h : Specialises c Y Z) : val Y ≤ val Z := le_of_forall_pos_le_add fun ε pos => by
  obtain ⟨f, hf, pos, le⟩ := (frequently_thin_isTestDivisor.and_eventually (thin_deg_pos.and (h.2 ε pos))).exists
  have := le_lengthMod (depth_nonneg c hf.isBump) Y Z
  rw [size_depth c hf.isBump] at this
  nlinarith

omit [IsSpace E] in
theorem IsFar.specialises (h : IsFar c Q old far) (hP : IsBump P) (hD : IsBump D) :
    Specialises c (old P ⊓ far D) (old (P + D)) := by
  refine ⟨h.degGE _, fun ε pos => ?_⟩
  obtain ⟨D', hD', le, close, η, hη, fits⟩ := exists_fits hD pos
  filter_upwards [eventually_thinAt hη, thin_isBump] with f thin hf
  have zero := lengthMod_eq_zero_iff.2 (h.down hP hD'.isBump hD hf (by simpa using fits 1 f thin))
  have h₁ := (hP.add hD'.isBump).isDivisor
  have h₂ := (hP.add hD).isDivisor
  have := lengthMod_triangle (c f) (old P ⊓ far D) (old (P + D')) (old (P + D))
  rw [zero, lengthMod_of_ge (depth_nonneg c hf) (h.riemannRoch_copy.anti h₁ h₂ (by gcongr)), size_depth c hf] at this
  nlinarith [hf.isDivisor.deg_nonneg,
    h.riemannRoch_copy.val_le h.riemannRoch_copy h₁ h₂ pos.le (by rw [hP.deg_add hD, hP.deg_add hD'.isBump]; linarith)]

end FontaineMazurTheory.Zeros.Far
