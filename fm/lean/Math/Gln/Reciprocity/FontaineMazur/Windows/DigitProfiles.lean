import Gln.GaussianModel.AbcAndZeta.Zeta.ApproximateHeightBound
import Gln.GaussianModel.AbcAndZeta.Lift.FullNorm.Rules

open Filter Topology NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Window

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ α β : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

def dilate (u : ℝ) (a : DigitProfile) : DigitProfile :=
  ⟨fun j => ⟨fun μ => a j (μ / exp u), by fun_prop, (a j).2.2.mono (Set.range_comp_subset_range _ _)⟩,
    fun _ _ le _ => a.antitone le _⟩

@[simp] theorem dilate_apply (u : ℝ) (a : DigitProfile) (j μ) : dilate u a j μ = a j (μ / exp u) := rfl

def OneDigit (a : DigitProfile) : Prop := ∃ lo > 0, ∃ hi, a.IsSupportedIn 1 lo hi

def IsLow (a : DigitProfile) : Prop := ∀ j, ∀ μ > (0 : ℝ), (a j μ : ℝ) ≤ μ

variable (X) in
structure AlwaysFull (a : κ → DigitProfile) (U : SampleSpace → κ → 𝓞 F) : Prop where
  oneDigit : ∀ k, OneDigit (a k)
  full : ∀ u, X.HasFullNorm (fun k => dilate u (a k)) U

variable (X) in
def path (a : κ → DigitProfile) (U : SampleSpace → κ → 𝓞 F) (u : ℝ) : X := X.digitPoint (fun k => dilate u (a k)) U

instance (a : κ → DigitProfile) (U u) : IsCentered (path X a U u) := inferInstanceAs (IsCentered (X.digitPoint ..))

structure IsTame (x : ℝ → X) : Prop where
  centered : ∀ u, IsCentered (x u)
  tails : ∀ ε > (0 : ℝ), ∃ R : ℝ≥0, ∀ u, dist (x u) ((x u).truncate R) ≤ ε
  height : ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ u, NearHeightLE ε (x u) (C * exp u)

def conePairing (𝔭 : HeightOneSpectrum (𝓞 F)) (s : ℝ) (y x : X) : ℝ :=
  𝔭.normalizedLogNorm * (limitLatticePairing 𝔭).pair y (s.toNNReal • x)

section Dilate
variable (u v : ℝ) (a b : DigitProfile)

theorem profile_ext {a b : DigitProfile} (h : ∀ j μ, a j μ = b j μ) : a = b := DigitProfile.ext fun j => Profile.ext (h j)

@[simp] theorem dilate_zero_left : dilate 0 a = a := profile_ext (by simp)
@[simp] theorem dilate_zero : dilate u 0 = 0 := rfl
@[simp] theorem dilate_one : dilate u 1 = 1 := rfl
@[simp] theorem dilate_add : dilate u (a + b) = dilate u a + dilate u b := rfl
@[simp] theorem dilate_smul (t : ℝ≥0) : dilate u (t • a) = t • dilate u a := rfl

@[simp] theorem dilate_dilate : dilate u (dilate v a) = dilate (u + v) a := profile_ext (by simp [Real.exp_add, div_div])

theorem dilate_mono {a b : DigitProfile} (le : a ≤ b) : dilate u a ≤ dilate u b := fun j _ => le j _

theorem dilate_window (n : ℕ) (lo hi : ℝ) : dilate u (.window n lo hi) = .window n (lo * exp u) (hi * exp u) :=
  profile_ext (by simp [DigitProfile.window_apply, lt_div_iff₀, div_le_iff₀, Real.exp_pos])

variable {a b}

theorem isSupportedIn_dilate {n : ℕ} {lo hi : ℝ} (h : a.IsSupportedIn n lo hi) :
    (dilate u a).IsSupportedIn n (lo * exp u) (hi * exp u) := fun j μ ne => by
  simpa [lt_div_iff₀, div_le_iff₀, Real.exp_pos] using h (i := j) (μ := μ / exp u) ne

theorem OneDigit.dilate (h : OneDigit a) (u : ℝ) : OneDigit (dilate u a) :=
  let ⟨_, pos, _, h⟩ := h
  ⟨_, by positivity, _, isSupportedIn_dilate u h⟩

theorem OneDigit.isCompactlySupported (h : OneDigit a) : a.IsCompactlySupported := ⟨1, h⟩

theorem OneDigit.of_le_smul (h : OneDigit a) {t : ℝ≥0} (le : b ≤ t • a) : OneDigit b :=
  let ⟨_, pos, _, h⟩ := h
  ⟨_, pos, _, (h.smul t).of_le le⟩

theorem oneDigit_window {lo : ℝ} (pos : 0 < lo) (hi : ℝ) : OneDigit (.window 1 lo hi) :=
  ⟨_, pos, _, DigitProfile.isSupportedIn_window ..⟩

omit [DecidableEq κ] in
theorem exists_isSupportedIn {a : κ → DigitProfile} (h : ∀ k, OneDigit (a k)) :
    ∃ lo > 0, ∃ n : ℕ, ∀ k, (a k).IsSupportedIn 1 lo (2 ^ n * lo) := by
  obtain ⟨_, lo, pos, hi, inside⟩ :=
    DigitProfile.IsCompactlySupported.exists_forall_isSupportedIn fun k => (h k).isCompactlySupported
  obtain ⟨n, lt⟩ := pow_unbounded_of_one_lt (hi / lo) one_lt_two
  refine ⟨lo, pos, n, fun k j μ ne => ?_⟩
  obtain ⟨_, -, _, one⟩ := h k
  exact ⟨(one ne).1, (inside k ne).2.1, (inside k ne).2.2.trans ((div_le_iff₀ pos).1 lt.le)⟩

theorem OneDigit.logInner_eq (h : OneDigit a) (b : DigitProfile) :
    logInner a b = ∫ μ in Set.Ioi (0 : ℝ), (a 0 μ * b 0 μ : ℝ) / μ := by
  obtain ⟨_, pos, _, h⟩ := h
  simpa using h.logInner_eq pos b

theorem OneDigit.logInner_dilate (h : OneDigit a) (u : ℝ) (b : DigitProfile) :
    logInner (Window.dilate u a) (Window.dilate u b) = logInner a b := by
  have := MeasureTheory.integral_comp_mul_right_Ioi (fun μ => (a 0 μ * b 0 μ : ℝ) / μ / exp u) 0 (inv_pos.2 (Real.exp_pos u))
  rw [MeasureTheory.integral_div _ fun μ => (a 0 μ * b 0 μ : ℝ) / μ, zero_mul, inv_inv, smul_eq_mul,
    mul_div_cancel₀ _ (Real.exp_ne_zero u)] at this
  rw [h.logInner_eq, (h.dilate u).logInner_eq, ← this]
  simp [← div_eq_mul_inv, div_div]

theorem OneDigit.logMass_dilate (h : OneDigit a) (u : ℝ) : logMass (Window.dilate u a) = logMass a := by
  simpa [logInner, logMass] using h.logInner_dilate u 1

end Dilate

omit [DecidableEq κ] in
theorem profileInner_dilate {a : κ → DigitProfile} (h : ∀ k, OneDigit (a k)) (u : ℝ) (b : κ → DigitProfile) :
    profileInner (fun k => dilate u (a k)) (fun k => dilate u (b k)) = profileInner a b :=
  Finset.sum_congr rfl fun k _ => (h k).logInner_dilate u _

omit [DecidableEq κ] in
theorem path_dilate (a : κ → DigitProfile) (U) (v : ℝ) : path X (fun k => dilate v (a k)) U = fun u => path X a U (u + v) := by
  funext u; simp [path]

def firstDigitRamp (lo hi : ℝ) : DigitProfile := DigitProfile.column (fun _ : Unit => 1) lo hi (.ramp hi.toNNReal) ()

theorem firstDigitRamp_apply {lo hi : ℝ} (pos : 0 ≤ lo) (j μ) : (firstDigitRamp lo hi j μ : ℝ) = if j = 0 ∧ lo < μ ∧ μ ≤ hi then μ else 0 := by
  simp only [firstDigitRamp, DigitProfile.column_apply, Nat.lt_one_iff, Set.mem_Ioc]
  split_ifs with h
  · simp [Profile.ramp, pos.trans h.2.1.le, h.2.2]
  · rfl

theorem isSupportedIn_firstDigitRamp (lo hi : ℝ) : (firstDigitRamp lo hi).IsSupportedIn 1 lo hi := DigitProfile.isSupportedIn_column (fun _ => le_rfl) _

theorem isLow_firstDigitRamp {lo : ℝ} (pos : 0 ≤ lo) (hi : ℝ) : IsLow (firstDigitRamp lo hi) := fun j μ h => by
  rw [firstDigitRamp_apply pos]; split_ifs <;> linarith

end FontaineMazurTheory.Window
