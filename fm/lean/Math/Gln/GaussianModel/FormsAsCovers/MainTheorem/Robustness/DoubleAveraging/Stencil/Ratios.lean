import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Stencil.DeterminedConstants

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second.Stencils

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od late norm_hom)
open scoped ENNReal NNReal

set_option maxHeartbeats 800000

section
variable {R ι : Type} [Sections R] {δ ε : ℝ} {D : ℚ}

def IsFrac (P : ℚ → ℝ → R → Prop) (D : ℚ) (f : R) : Prop := ∀ ε > 0, ∃ T ≥ 0, ∃ σ ∈ (sections R).sec T, IsUnit σ ∧
  ∃ q ∈ (sections R).sec (D + T), P (D + T) ε q ∧ ‖ev f * od σ - q‖ ≤ ε

def HaveCommonDenominator (P : R → Prop) (δ : ℝ) (D T : ℚ) (f : ι → R) : Prop := 0 ≤ T ∧ ∃ σ ∈ (sections R).sec T, IsUnit σ ∧
  ∃ Q : ι → R, (∀ i, Q i ∈ (sections R).sec (D + T) ∧ P (Q i)) ∧ Faint δ fun i => ev (f i) * od σ - Q i

structure IsLoose (P : ℚ → ℝ → R → Prop) : Prop where
  mono {D δ ε q} : δ ≤ ε → P D δ q → P D ε q
  mul {D T ε q σ} : q ∈ (sections R).sec D → σ ∈ (sections R).sec T → P D ε q → P (D + T) ε (q * od σ) ∧ P (T + D) ε (od σ * q)

theorem isLoose_top : IsLoose (R := R) ⊤ := ⟨fun _ => id, fun _ _ h => ⟨h, h⟩⟩

theorem IsLoose.fracs [Fintype ι] {P} (loose : IsLoose P) {f : ι → R} (h : ∀ i, IsFrac P D (f i)) (pδ : 0 < δ) (pε : 0 < ε) : ∃ T, HaveCommonDenominator (P (D + T) ε) δ D T f := by
  classical
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt pδ (Fintype.card ι)
  have (s : Finset ι) : ∃ T ≥ 0, ∃ σ ∈ (sections R).sec T, IsUnit σ ∧ ∀ i ∈ s, ∃ q, (q ∈ (sections R).sec (D + T) ∧ P (D + T) ε q) ∧ ‖ev (f i) * od σ - q‖ ≤ η := by
    induction s using Finset.induction with
    | empty => exact ⟨0, le_rfl, 1, Graded.one_mem _, isUnit_one, nofun⟩
    | insert i s _ k =>
      obtain ⟨T, p, σ, m, u, k⟩ := k
      obtain ⟨T', p', σ', m', u', q, mq, good, near⟩ := h i _ (lt_min pη pε)
      refine ⟨_, add_nonneg p p', _, Graded.mul_mem _ m m', u.mul u', (s.forall_mem_insert ..).2 ⟨⟨od σ * q, ?_, ?_⟩, fun j n => ?_⟩⟩
      · rw [add_left_comm]; exact ⟨Graded.mul_mem _ (Image.move_mem _ m) mq, (loose.mul mq m (loose.mono inf_le_right good)).2⟩
      · rw [map_mul, (Grand.Variety.commute_evenEmbedding_oddEmbedding ..).left_comm, ← mul_sub]; exact (rank_mul_le_right ..).trans (near.trans inf_le_left)
      obtain ⟨q, ⟨mq, good⟩, near⟩ := k j n
      refine ⟨q * od σ', ?_, ?_⟩
      · rw [← add_assoc]; exact ⟨Graded.mul_mem _ mq (Image.move_mem _ m'), (loose.mul mq m' good).1⟩
      rw [map_mul, ← mul_assoc, ← sub_mul]; exact (rank_mul_le_left ..).trans near
  obtain ⟨T, p, σ, m, u, k⟩ := this .univ
  choose Q good near using fun i => k i (by simp)
  exact ⟨T, p, σ, m, u, Q, good, (Faint.of_norm near).mono small.le fun _ => dvd_rfl⟩

theorem lift_ev {R : Type} [OpField R] (J) (a : R) : moveHom (Layer.lift J) (ev a) = ev (moveHom J a) := by
  simp only [ev, move_move]; congr 2; ext; simp

theorem moveHom_lift_oddEmbedding {R : Type} [OpField R] (J) (a : R) : moveHom (Layer.lift J) (od a) = od a := by
  simp only [od, move_move]; congr 2; ext; simp

theorem off_of {R : Type} [OpField R] {ζ J : Site ↪ Site} (h : ∀ a b, ζ a ≠ J b) (s : R) : Lies (range ζ)ᶜ (moveHom J s) :=
  (QuaternionForms.lies_move J (Nominal.lies s)).mono (by rintro _ ⟨a, -, rfl⟩ ⟨b, e⟩; exact h _ _ e)

theorem off_lift {R : Type} [OpField R] (s : R) : Lies (range (even.trans even))ᶜ (moveHom (Layer.lift odd) s) :=
  off_of (fun a b => by obtain ⟨b, rfl⟩ | ⟨b, rfl⟩ := TestsBoundedBy.even_or_odd b <;> simp) s

end

variable {K ι κ : Type} [OpField K] [Fintype ι] [Fintype κ] {d : ℕ} [NeZero d] {X : Polarised K Unit d} {δ ε : ℝ} {D D' e w w₁ w₂ : ℚ} {s q q' σ f g : X.Lim}

def IsKnown (D : ℚ) (ε : ℝ) (q : X.Lim) : Prop := ∀ᶠ μ in scaledLengthModels X, ∀ a b, b - a = D → Decided ((even.trans even).trans even) (μ.π a b q) ε

variable (X) in
def roomy : Filter (ScaledLengthModel X) := (sections X.Lim).large.comap ScaledLengthModel.𝓡

omit [NeZero d] in
theorem roomy_mem (m : q ∈ (sections X.Lim).sec D) : ∀ᶠ μ in roomy X, ∀ {a b}, b - a = D → q ∈ μ.𝓡.sec (b - a) := ((Graded.eventually_mem m).comap _).mono fun _ m _ _ e => e ▸ m

omit [NeZero d] in
theorem scaledLengthModels_mem (m : q ∈ (sections X.Lim).sec D) : ∀ᶠ μ in scaledLengthModels X, ∀ {a b}, b - a = D → q ∈ μ.𝓡.sec (b - a) := (roomy_mem m).filter_mono inf_le_left

theorem IsKnown.mono (l : δ ≤ ε) (h : IsKnown D δ q) : IsKnown D ε q := Eventually.mono h fun _ h a b e => (h a b e).mono l

theorem isKnown_off (m : q ∈ (sections X.Lim).sec D) (l : Lies (range (even.trans even))ᶜ q) : IsKnown D 0 q := (scaledLengthModels_mem m).mono fun μ m _ _ e => .off (model_off μ (m e) l)

theorem IsKnown.mul (h : IsKnown D δ q) (k : IsKnown D' ε q') (m : q ∈ (sections X.Lim).sec D) (m' : q' ∈ (sections X.Lim).sec D') : IsKnown (D + D') (δ + ε) (q * q') := by
  filter_upwards [h, k, scaledLengthModels_mem m, scaledLengthModels_mem m'] with μ h k m m' a b e
  have x : b - (a + D') = D := by linarith only [e]
  have y := add_sub_cancel_left a D'
  rw [μ.is.isRep.mul (m x) (m' y)]; exact ((h _ _ x).both (k _ _ y)).2

theorem isLoose_known : IsLoose (IsKnown (X := X)) := ⟨.mono, fun m k h =>
  have o := isKnown_off (Image.move_mem odd k) (off_of (by simp) _)
  ⟨(h.mul o m (Image.move_mem odd k)).mono (by simp), (o.mul h (Image.move_mem odd k) m).mono (by simp)⟩⟩

abbrev IsNice (D : ℚ) (f : X.Lim) : Prop := IsFrac IsKnown D f

theorem nice_zero : IsNice D (0 : X.Lim) := fun _ p => ⟨0, le_rfl, 1, Graded.one_mem _, isUnit_one, 0, zero_mem _,
  (isKnown_off (zero_mem _) (.of_fixed smul_zero)).mono p.le, by simpa using p.le⟩

theorem nice_add (h : IsNice D f) (k : IsNice D g) : IsNice D (f + g) ∧ IsNice D (f - g) := by
  have add {f g : X.Lim} (h : IsNice D f) (k : IsNice D g) : IsNice D (f + g) := fun ε p => by
    obtain ⟨T, pT, σ, m, u, Q, good, near⟩ := isLoose_known.fracs (f := (cond · f g)) (Bool.forall_bool.2 ⟨k, h⟩) (half_pos p) (half_pos p)
    refine ⟨T, pT, σ, m, u, _, add_mem (good true).1 (good false).1, ?_, ?_⟩
    · filter_upwards [(good true).2, (good false).2, scaledLengthModels_mem (good true).1, scaledLengthModels_mem (good false).1] with μ h k m m' a b e
      rw [μ.is.isRep.add (m e) (m' e), ← add_halves ε]; exact ((h a b e).both (k a b e)).1
    rw [map_add, add_mul, add_sub_add_comm, ← add_halves ε]; exact norm_add_le_of_le (near.norm_le true) (near.norm_le false)
  refine ⟨add h k, sub_eq_add_neg f g ▸ add h fun ε p => ?_⟩
  obtain ⟨T, pT, σ, m, u, q, mq, good, near⟩ := k ε p
  have one := neg_mem (sections X.Lim).one_mem
  exact ⟨T, pT, σ, m, u, -q, neg_mem mq, by simpa using good.mul (isKnown_off one (.of_fixed (by simp))) mq one, by rwa [map_neg, neg_mul, neg_sub_neg, norm_sub_rev]⟩

theorem nice_mul (h : IsNice D f) (k : IsNice D' g) : IsNice (D + D') (f * g) := fun ε p => by
  obtain ⟨T, pT, σ, m, u, q, mq, good, near⟩ := h _ (half_pos p)
  obtain ⟨T', pT', σ', m', u', q', mq', good', near'⟩ := k _ (half_pos p)
  refine ⟨_, add_nonneg pT pT', _, Graded.mul_mem _ m m', u.mul u', q * q', ?_⟩
  rw [add_add_add_comm, ← add_halves ε]
  refine ⟨Graded.mul_mem _ mq mq', good.mul good' mq mq', le_trans (le_of_eq (congrArg _ ?_))
    (norm_add_le_of_le ((rank_mul_le_left _ (ev g * od σ')).trans near) ((rank_mul_le_right q _).trans near'))⟩
  rw [map_mul, map_mul, (Grand.Variety.commute_evenEmbedding_oddEmbedding g σ).mul_mul_mul_comm, sub_mul, mul_sub, sub_add_sub_cancel]

theorem isNice_oddEmbedding (h : IsFrac ⊤ D f) : IsNice D (od f) := fun ε p => by
  obtain ⟨T, pT, σ, m, u, q, mq, -, near⟩ := h ε p
  rw [← norm_hom (moveHom (Layer.lift odd)), map_sub, map_mul, lift_ev, moveHom_lift_oddEmbedding] at near
  exact ⟨T, pT, σ, m, u, _, Image.move_mem _ mq, (isKnown_off (Image.move_mem _ mq) (off_lift q)).mono p.le, near⟩

theorem IsKnot.eventually {a b : ι → X.Lim} {E : κ → ι → consts X.Lim} {P P'} (h : IsKnot (consts X.Lim).subtype δ s (od <| a ·) (od <| b ·) E) (pε : 0 ≤ ε)
    (letters : ∀ k i, Decided even (E k i) ε) (mσ : σ ∈ (sections _).sec e) (mq : q ∈ (sections _).sec (D + e)) (near : ‖ev s * od σ - q‖ ≤ δ) (pw : 0 ≤ w)
    (x : HaveCommonDenominator P δ w w₁ a) (y : HaveCommonDenominator P' δ (D + w) w₂ b) : ∀ᶠ μ in roomy X, ∀ u t, t - u = D + e → u ≤ μ.τ → t ≤ μ.τ →
      Decided ((even.trans even).trans even) (μ.π u t q) (bulk μ u - (1 - 4 * δ) * bulk μ (u - (w + w₁ + w₂)) + 4 * δ * bulk μ t + cost ι κ * ε) := by
  obtain ⟨p₁, σ₁, m₁, u₁, A, mA, x⟩ := x
  obtain ⟨p₂, σ₂, m₂, u₂, B, mB, y⟩ := y
  replace x := x.map (moveHom (Layer.lift odd)); replace y := y.map (moveHom (Layer.lift odd))
  simp only [map_sub, map_mul, lift_ev, moveHom_lift_oddEmbedding] at x y
  replace h := h.ratio (moveConsts even) (fun _ => rfl) u₁ u₂ near x y
  rw [show δ + (δ + δ + δ) = 4 * δ by ring] at h
  filter_upwards [roomy_mem mq, eventually_all.2 fun i => roomy_mem ((sections _).mul_mem (a := w + w₁) (Image.move_mem (Layer.lift odd) (mA i).1) (Image.move_mem odd m₂)),
    eventually_all.2 fun i => roomy_mem ((sections _).mul_mem (a := e + w₁) (b := D + w + w₂) (Image.move_mem odd (Graded.mul_mem _ mσ m₁)) (Image.move_mem (Layer.lift odd) (mB i).1))]
    with μ mq mA mB u t eq lu lt
  exact h.decided μ pε (fun k i => (letters k i).move even rfl) (mq eq) (mA · (sub_sub_cancel ..)) (mB · (by linarith only [eq]))
    (fun i => ⟨lies_both (off_lift _) (off_of (by simp) _), lies_both (off_of (by simp) _) (off_lift _)⟩) (by linarith only [pw, p₁, p₂]) lu lt

theorem bulk_sub_le (μ : ScaledLengthModel X) {u τ : ℚ} (pw : 0 ≤ w) (pτ : 0 ≤ τ) (l : u ≤ τ) : bulk μ u - bulk μ (u - w) ≤ μ.ν * (w * d * τ ^ (d - 1)) := by
  rw [← Rat.cast_le (K := ℝ)] at pτ l pw; rw [Rat.cast_zero] at pτ pw
  rw [bulk, bulk, ← mul_sub, Rat.cast_sub]
  refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((abs_pow_sub_pow_le ..).trans ?_)) μ.pos.le
  gcongr
  · exact (abs_max_sub_max_le_abs ..).trans (by rw [sub_sub_cancel, abs_of_nonneg pw])
  rw [abs_of_nonneg le_sup_right, abs_of_nonneg le_sup_right]; exact max_le (max_le l pτ) (max_le (by linarith only [l, pw]) pτ)

theorem eventually_bulk (pw : 0 ≤ w) (pε : 0 < ε) : ∀ᶠ μ in scaledLengthModels X, ∀ u ≤ μ.τ, bulk μ u - bulk μ (u - w) ≤ ε := by
  obtain ⟨τ, large⟩ := exists_rat_gt (w * d / ε)
  filter_upwards [scaledLengthModels_top τ, scaledLengthModels_top 0] with μ top pτ u l
  have pν := μ.pos
  have one := bulk_le_one μ le_rfl
  rw [bulk, max_eq_left (mod_cast pτ), ← mul_pow_sub_one (NeZero.ne d)] at one
  grw [bulk_sub_le μ pw pτ l, (div_le_iff₀ pε).1 (large.le.trans (Rat.cast_le.2 top))]
  linear_combination ε * one

theorem nice_of_knots (h : IsFrac ⊤ 0 f) (knots : ∀ δ > 0, ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (a b : ι → X.Lim) (E : κ → ι → consts X.Lim),
    IsKnot (consts X.Lim).subtype δ f (od <| a ·) (od <| b ·) E ∧ (∀ k i, Decided even (E k i) 0) ∧ ∀ i, IsFrac ⊤ 0 (a i) ∧ IsFrac ⊤ 0 (b i)) : IsNice 0 f := fun ε p => by
  have pδ : 0 < ε / 9 := by positivity
  obtain ⟨ι, κ, _, _, a, b, E, knot, letters, fracs⟩ := knots _ pδ
  obtain ⟨T, pT, σ, m, u, q, mq, -, near⟩ := h _ pδ
  obtain ⟨w₁, x⟩ := isLoose_top.fracs (fracs · |>.1) pδ p
  obtain ⟨w₂, y⟩ := isLoose_top.fracs (D := 0 + 0) (f := b) (by simpa only [add_zero] using (fracs · |>.2)) pδ p
  refine ⟨T, pT, σ, m, u, q, mq, ?_, by linarith only [near, p]⟩
  filter_upwards [(knot.eventually le_rfl letters m mq near le_rfl x y).filter_mono (f₁ := scaledLengthModels X) inf_le_left, eventually_bulk (add_nonneg (add_nonneg le_rfl x.1) y.1) pδ, scaledLengthModels_mem mq] with μ h slow mq u t e
  by_cases! l : μ.τ < u ∨ μ.τ < t
  · rw [μ.is.zero (mq e) l]; exact .zero p.le
  exact (h u t e l.1 l.2).mono (by nlinarith only [slow u l.1, bulk_le_one μ l.2, bulk_le_one μ (show u - (0 + w₁ + w₂) ≤ _ by linarith only [x.1, y.1, l.1]), p])

end FormsAsCovers.Summit.Robustness.Second.Stencils
