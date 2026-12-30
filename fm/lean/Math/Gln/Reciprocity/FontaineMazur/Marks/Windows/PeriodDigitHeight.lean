import Gln.Reciprocity.FontaineMazur.Marks.Windows.OneDigitStep
import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.ProjectionsAndTails
import Gln.GaussianModel.AbcAndZeta.Lift.FullNorm.ShearSwap
import Gln.GaussianModel.AbcAndZeta.Zeta.ApproximateHeightBound

later_mathlib

open NumberField Discrete CatZeroCone EuclideanCone Finset ParabolicBundle FiltrationCone ModP
  InterpolationProblem LatticeBox DigitProfile LocalFrame Function
open scoped NNReal RealInnerProductSpace
set_option maxRecDepth 8000
set_option maxHeartbeats 400000
noncomputable section
namespace FontaineMazurTheory.Windows

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F} {Λ κ : ℝ≥0}

local notation "H" => lipschitzHeight Λ 0

section ProximalPointSmallInteger
variable {x : A}

variable (Λ κ x) in
theorem exists_proximal : ∃ y, IsGradientOn .univ (fun w : A => ⟪x, w⟫ - κ * H w) y := by
  have bound (w : A) : ⟪x, w⟫ - κ * H w ≤ ‖x‖ * ‖w‖ := by
    grw [← lipschitzHeight_nonneg, mul_zero, sub_zero, inner_le_norm_mul_norm]
  refine exists_isGradientOn (by fun_prop) bound (fun t w => ?_) fun w w' => ?_
  · simp only [EuclideanCone.inner_smul_right, lipschitzHeight_smul]
    ring
  · grw [lipschitzHeight_coneAdd_le, ← inner_add_inner_le]
    exact le_of_eq (by ring)

variable (Λ κ x) in
def proximalPoint₂ : A := (exists_proximal Λ κ x).choose

variable (Λ κ x) in
theorem isGradientOn_proximal : IsGradientOn .univ (fun w : A => ⟪x, w⟫ - κ * H w) (proximalPoint₂ Λ κ x) :=
  Exists.choose_spec _

local notation "y" => proximalPoint₂ Λ κ x

theorem dist_proximal_sq_add_le : dist x y ^ 2 + 2 * (κ * H y) ≤ ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
  linarith [dist_sq_eq x y, (isGradientOn_proximal Λ κ x).norm_sq_le]

theorem norm_proximal_le : ‖y‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (EuclideanCone.norm_nonneg _)
  linarith [dist_proximal_sq_add_le (Λ := Λ) (κ := κ) (x := x), sq_nonneg (dist x y),
    mul_nonneg κ.coe_nonneg (lipschitzHeight_nonneg (Λ := Λ) (x := y))]

theorem two_mul_height_le : 2 * (κ * H x) ≤ ‖x‖ ^ 2 - ‖y‖ ^ 2 + (κ * Λ) ^ 2 := by
  grw [← dist_proximal_sq_add_le, show H x ≤ H y + Λ * dist x y from lipschitzHeight_le_add_dist]
  linarith [two_mul_le_add_sq (κ * Λ : ℝ) (dist x y)]

theorem proximal_smul_inequality {ρ : ℝ} (x_le : ‖x‖ ≤ ρ) (short : ρ ≤ 2) {l : ℝ≥0} (hl : 0 < l) (ε : ℝ≥0) :
    ε * ‖y‖ ^ 2 - 2 * ε ^ 2 / l + ρ * dist (ε • y) (l • x) + κ * H (ε • y) ≤ l * ρ ^ 2 := by
  have hy : ‖y‖ ^ 2 ≤ 2 ^ 2 :=
    pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) (norm_proximal_le.trans (x_le.trans short)) 2
  have hx : ‖x‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) x_le 2
  have d := dist_sq_eq (ε • y) (l • x)
  simp only [EuclideanCone.norm_smul, EuclideanCone.inner_smul_left,
    EuclideanCone.inner_smul_right, inner_comm y x] at d
  have value : ‖y‖ ^ 2 ≤ ⟪x, y⟫ - κ * H y := (isGradientOn_proximal Λ κ x).norm_sq_le
  have pos : (0 : ℝ) < l := hl
  have eq : (l : ℝ) * (2 * ε ^ 2 / l) = 2 * ε ^ 2 := by field_simp
  rw [lipschitzHeight_smul]
  refine le_of_mul_le_mul_left ?_ pos
  nlinarith [sq_nonneg (l * ρ - dist (ε • y) (l • x)), mul_le_mul_of_nonneg_left hy (sq_nonneg (ε : ℝ)),
    mul_le_mul_of_nonneg_left hx (sq_nonneg (l : ℝ)),
    mul_le_mul_of_nonneg_left value (mul_nonneg ε.coe_nonneg l.coe_nonneg)]

end ProximalPointSmallInteger

variable {𝒞 : InterpolationProblem A}

open Classical in
variable (Λ 𝒞) in
def heightPenalizedProblem {𝒩 : Finset (OnePoint (𝓞 F))} {N : ℝ≥0} (one_le : 1 ≤ N)
    (small : ∀ s ∈ 𝒩, house ((s.elim 0 id : 𝓞 F) : F) ≤ N) {r : OnePoint (𝓞 F) → ℝ≥0} {E : ℝ}
    (hE : κ * (4 * ((#𝒩 + 1) ^ 2 + 3) * Real.log (2 * N) * (∑ s ∈ 𝒩, (r s : ℝ)) ^ 2) ≤ E) :
    InterpolationProblem A where
  fibre s := proximalPoint₂ Λ (if s ∈ 𝒩 then κ else 0) (𝒞.fibre s)
  norm := 𝒞.norm
  degree := 𝒞.degree + E
  IsCondition s y b := s ∈ 𝒩 ∧ ‖y‖ ≤ r s ∧
    ∃ y' b', 𝒞.IsCondition s y' b' ∧ b + 𝒞.norm * dist y y' + κ * H y ≤ b'
  isCondition_mono := fun ⟨mem, short, y', b', test, near⟩ le =>
    ⟨mem, short, y', b', test, by grw [le, near]⟩
  norm_fibre_le s := norm_proximal_le.trans (𝒞.norm_fibre_le s)
  sum_sub_le_inner {C _ s y c u} tests apart off := by
    choose mem short y' c' tests near using tests
    have notMem : ↑(u : F) ∉ Set.range (markedPointEmbedding apart) :=
      fun ⟨i, eq⟩ => off i (Option.map_injective RingOfIntegers.coe_injective eq)
    have seen := 𝒞.sum_sub_le_inner tests apart off
    grw [inner_comm, inner_le_inner_add_of_dist_le (dist_harderNarasimhanFibre_le _ y ..), ← near,
      inner_comm, 𝒞.norm_fibre_le u, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at seen
    set w := harderNarasimhanFibre (markedPointEmbedding apart) y (u : F)
    have log_nonneg : 0 ≤ Real.log (2 * N) :=
      Real.log_nonneg (by linarith [show (1 : ℝ) ≤ N from one_le])
    have law : (if ↑u ∈ 𝒩 then κ else 0 :) * H w ≤ κ * ∑ i, H (y i) + E := by
      grw [← hE]
      split_ifs with inside
      · have card_le : Fintype.card C ≤ #𝒩 := card_le_card_of_injOn s (fun i _ => mem i) apart.injOn
        have norms : ∑ i, ‖y i‖ ≤ ∑ s ∈ 𝒩, (r s : ℝ) := sum_le_sum_of_injOn s apart.injOn
          (image_subset_iff.2 fun i _ => mem i) (fun i _ => short i) (by simp)
        have nonneg := sum_nonneg fun i (_ : i ∈ univ) => EuclideanCone.norm_nonneg (y i)
        grw [lipschitzHeight_harderNarasimhanFibre_le (N := N) (fun _ => rfl) notMem one_le
          (Option.rec (small u inside) fun i => small _ (mem i)), mul_add, norms, card_le]
      · have := sum_nonneg fun i (_ : i ∈ univ) => lipschitzHeight_nonneg (Λ := Λ) (x := y i)
        rw [NNReal.coe_zero, zero_mul]
        positivity
    refine le_trans ?_ ((isGradientOn_proximal ..).le_inner w trivial)
    linear_combination seen + law

theorem exists_points (m : ℕ) {𝒱 : Finset (OnePoint (𝓞 F))} (few : #𝒱 ≤ 7) :
    ∃ T : Finset (𝓞 F), #T = m + 1 ∧ (∀ s ∈ T, ↑s ∉ 𝒱) ∧ ∀ s ∈ T, house (s : F) ≤ m + 8 := by
  classical
  obtain ⟨T, subset, card_eq⟩ := ((range (m + 8)).image Nat.cast \ 𝒱.image (·.elim 0 id) :
    Finset (𝓞 F)).exists_subset_card_eq (n := m + 1) <| by
      grw [← le_card_sdiff, card_image_of_injective _ Nat.cast_injective, card_image_le, few]
      simp
  refine ⟨T, card_eq, fun _ hs mem => (mem_sdiff.1 (subset hs)).2 (mem_image.2 ⟨_, mem, rfl⟩),
    fun s hs => ?_⟩
  obtain ⟨k, lt, rfl⟩ := mem_image.1 (mem_sdiff.1 (subset hs)).1
  calc house ((k : 𝓞 F) : F) = k := by simp [house]
    _ ≤ m + 8 := mod_cast (mem_range.1 lt).le

open Classical in
theorem exists_mean {l τ N : ℝ≥0} {h d : ℝ} {k n : ℕ} (exact : 𝒞.HasFullContact l)
    (short : 𝒞.norm ≤ 2) (light : h ≤ k ^ 2) (hτ : (τ : ℝ) ≤ 3 * l) (hk : k ≤ n)
    (hn : (10 : ℝ) ^ 6 ≤ n) (hκ : (κ : ℝ) ≤ 1 / (l * n ^ 11)) {𝒱 : Finset (OnePoint (𝓞 F))}
    (few : #𝒱 ≤ 7) (small : ∀ s ∈ 𝒱, house ((s.elim 0 id : 𝓞 F) : F) ≤ N)
    (hN : (n : ℝ) ^ 3 + 8 ≤ N) (log_le : Real.log (2 * N) ≤ n)
    (hd : l * ((3 + 441 * k ^ 2) / n) ≤ d) :
    ∃ ζ : LimitBundleFiltration A,
      (∃ s : 𝓞 F, 2 * (κ * H (𝒞.fibre s)) ≤ 𝒞.norm ^ 2 - ‖ζ‖ ^ 2 + (κ * Λ) ^ 2) ∧
      (∀ (o : A) b, (∀ s : 𝓞 F, b ≤ ⟪𝒞.fibre s, o⟫) → b - κ * H o ≤ ⟪ζ, .const o⟫) ∧
      ζ.MeetsConditions (𝒞.IsInfoCondition h 𝒱 τ) (𝒞.degree + d) := by
  have hl := exact.pos
  have n_one : (1 : ℝ) ≤ n := by linarith
  have n_pos : 0 < n := by exact_mod_cast n_one
  have cube : (1 : ℝ) ≤ n ^ 3 := one_le_pow₀ n_one
  have one_le : (1 : ℝ) ≤ N := by linarith
  obtain ⟨T, card_eq, off, T_le⟩ := exists_points (n ^ 3) few
  let 𝒩 := T.image (↑) ∪ 𝒱
  have card_le : (#𝒩 : ℝ) ≤ 9 * n ^ 3 := by
    have : (#𝒩 : ℝ) ≤ n ^ 3 + 8 := mod_cast by grw [card_union_le, card_image_le, card_eq, few]
    linarith
  let ε : ℝ≥0 := l / n ^ 2
  let r (s) : ℝ≥0 := ε * 2 + if s ∈ 𝒱 then 3 * l * k else 0
  have sum_le := calc ∑ s ∈ 𝒩, (r s : ℝ)
    _ = #𝒩 * (l / n ^ 2 * 2) + #𝒱 * (3 * l * k) := by
        simp [r, ε, 𝒩, sum_add_distrib, apply_ite NNReal.toReal]
    _ ≤ 39 * l * n := by
        grw [card_le, few, hk]
        exact le_of_eq (by push_cast; field)
  have hE : κ * (4 * ((#𝒩 + 1) ^ 2 + 3) * Real.log (2 * N) * (∑ s ∈ 𝒩, (r s : ℝ)) ^ 2) ≤ l / n := by
    have : ((#𝒩 : ℝ) + 1) ^ 2 + 3 ≤ 103 * (n ^ 3) ^ 2 := by
      grw [card_le]
      nlinarith only [cube]
    grw [log_le, this, sum_le, hκ]
    calc _ = (l / n : ℝ) * (626652 / n) := by field
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  replace T_le (s) (hs : s ∈ T) : house (s : F) ≤ N := (T_le s hs).trans (by push_cast; exact hN)
  have houses : ∀ s ∈ 𝒩, house ((s.elim 0 id : 𝓞 F) : F) ≤ N :=
    forall_mem_union.2 ⟨forall_mem_image.2 T_le, small⟩
  let 𝒟 := heightPenalizedProblem Λ 𝒞 (κ := κ) (𝒩 := 𝒩) (r := r) (N := N) one_le houses hE
  have mem {s} (hs : s ∈ T) : ↑s ∈ 𝒩 := mem_union_left _ (mem_image_of_mem _ hs)
  have fibre_eq {s} (hs : s ∈ T) : 𝒟.fibre s = proximalPoint₂ Λ κ (𝒞.fibre s) :=
    congrArg (proximalPoint₂ Λ · _) (if_pos (mem hs))
  have tests (s) (hs : s ∈ T) :
      𝒟.IsCondition s (ε • 𝒟.fibre s) (ε * ‖𝒟.fibre s‖ ^ 2 - 2 * ε ^ 2 / l) := by
    refine ⟨mem hs, ?_, _, _, exact.isCondition s,
      fibre_eq hs ▸ proximal_smul_inequality (𝒞.norm_fibre_le s) short hl ε⟩
    grw [EuclideanCone.norm_smul, (𝒟.norm_fibre_le s).trans short]
    simp [r, off s hs]
  have views {s z b} (test : 𝒞.IsInfoCondition h 𝒱 τ s z b) :
      𝒟.IsCondition s z b ∧ s ∈ 𝒱 ∧ ‖z‖ ^ 2 ≤ (3 * l * k) ^ 2 := by
    have bound : ‖z‖ ^ 2 ≤ (3 * l * k) ^ 2 := by
      grw [test.norm_sq_le, light, hτ, ← mul_pow]
    have norm_le : ‖z‖ ≤ 3 * l * k := le_of_sq_le_sq bound (by positivity)
    obtain ⟨test, node, -⟩ := test
    refine ⟨⟨mem_union_right _ node, norm_le.trans ?_, _, _, test, ?_⟩, node, bound⟩
    · simp [r, mem_coe.1 node]
    · simp [lipschitzHeight_smul_info]
  have error : 𝒟.degree + (n ^ 3 : ℕ) * (2 * ε ^ 2 / l : ℝ) +
      #𝒱 ^ 2 * (3 * l * k : ℝ) ^ 2 / ((n ^ 3 : ℕ) * ε) ≤ 𝒞.degree + d := by
    grw [few, ← hd]
    push_cast [show 𝒟.degree = 𝒞.degree + l / n from rfl, ε]
    exact le_of_eq (by field)
  obtain ⟨ζ, hζ, meets, s, hs, long⟩ := exists_isMean_meetsConditions (by positivity) (by positivity)
    off card_eq tests views (by positivity) error
  refine ⟨ζ, ⟨s, ?cheap⟩, fun o b le => hζ.le_inner fun s => ?sees, meets⟩
  case cheap =>
    grw [two_mul_height_le, long, fibre_eq hs, ← 𝒞.norm_fibre_le s]
    all_goals exact EuclideanCone.norm_nonneg _
  case sees =>
    refine le_trans ?_ ((isGradientOn_proximal ..).le_inner o trivial)
    grw [le s, ite_le_sup, sup_of_le_left zero_le]
    exact lipschitzHeight_nonneg

variable {l : ℝ≥0} {X Y : SampleSpace → Unit → ℤ} {k q : ℕ}

local notation "ω" => Pi.basisFun ℤ Unit
local notation "ι" => SplittingHoms.hom (SplittingHoms.intCoordinates F Unit)
local notation "ϑ" i:max => fun _ : Unit => window i l (3 * l)
local notation "𝐚" => Sum.elim (ϑ 1) (ϑ 0)

theorem pair_le (x) : 𝐚 x ≤ (1 : ℝ≥0) • window 1 l (3 * l) := by
  rw [one_smul]
  exact x.rec (fun _ => le_rfl) fun _ => onLowDigits_le_onLowDigits (Nat.le_succ 0) _

theorem log_three_le : Real.log 3 ≤ 2 := by
  linarith [Real.log_le_sub_one_of_pos (x := 3) (by norm_num)]

theorem pow_le_side (hq : q = 3 ^ (k * 29)) : (k : ℝ) ^ 29 ≤ q := by
  rw [hq, pow_mul]
  exact_mod_cast Nat.pow_le_pow_left (Nat.lt_pow_self (by norm_num)).le _

variable (hl : 0 < l)
include hl

theorem isWindowSum_three (i) : IsWindowSum 3 (3 ^ i) (window i l (3 * l)) := by
  simpa using isWindowSum_window Nat.prime_three (NNReal.coe_pos.2 hl) i 1

theorem full_boxPair {B c} (dvd : 3 ^ 1 ∣ q) (box : IsBoxPair ω q B c X Y) :
    A.HasFullNorm (fun _ => window 1 l (3 * l)) (concat (ι ∘ X) (ι ∘ Y)) :=
  have uniform : UniformMod ((ω).prod ω) (3 ^ 1) (pair X Y) :=
    (box.uniformMod_left.unconditional.mono (dvd.pow four_ne_zero) .rfl).prodMk
      (box.uniformMod_right.mono (dvd.pow three_ne_zero) .rfl) .rfl
  (isWindowSum_three hl _).hasFullNorm_hom (C := (SplittingHoms.intCoordinates F Unit).prod) uniform

theorem oneDigit (π : 𝓞 F →+* AlgebraicClosure (ZMod 3)) :
    (LocalFrame.mk (G := A) (.intCoordinates F Unit) (ResiduePoint.mk 3 π) ω).IsOneDigitExtension
      (ϑ 1) (ϑ 0) 1 l (3 * l) l (Unit → ZMod (3 ^ (0 + 1))) (coordMod ω (3 ^ 0)) := by
  have profile : IsPencilProfile 1 l (3 * l) (ϑ 1) (ϑ 0) :=
    { pos := hl, inside _ := isSupportedIn_window .., interlaced _ := interlaced_onLowDigits .. }
  have mass_eq (i) : profileMass (ϑ i) = Real.log (Fintype.card (Unit → ZMod (3 ^ i))) := by
    simp [profileMass, (isWindowSum_three hl i).logMass_eq]
  exact
    { profile with
      isIndicator := Sum.rec isIndicator_window isIndicator_window
      lo_pos := hl
      gap x _ _ ne := (profile.mem_of_ne (x := x) ne).2
      profileMass_left := mass_eq 1
      profileMass_right := mass_eq 0
      reducedDigitPoint_eq {V} hV flat := by
        have uniform : UniformMod ω (3 ^ 0) V fun _ => () := ⟨hV, flat, flat.isLocal.independent_unit⟩
        exact (isWindowSum_three hl 0).reducedDigitPoint_digitPoint uniform }

theorem exists_fibre_digitPoint_height_le [NeZero q] (hk : 1000 ≤ k) (hq : q = 3 ^ (k * 29))
    (box : IsBoxPair ω q 3 (k ^ 7) X Y) :
    ∃ s : 𝓞 F, H (A.digitPoint 𝐚 (charted s (concat (ι ∘ X) (ι ∘ Y)))) ≤ l * k ^ 97 + Λ * (1 / k) := by
  obtain ⟨⟨_, π⟩, rfl⟩ := ResiduePoint.exists_p_eq F Nat.prime_three
  let Φ : LocalFrame A (Unit → ℤ) Unit Unit := ⟨.intCoordinates F Unit, ⟨3, π⟩, ω⟩
  have dvd : 3 ^ 1 ∣ q := hq ▸ pow_dvd_pow 3 (by omega)
  have full := full_boxPair (A := A) hl dvd box
  have step := oneDigit (A := A) hl π
  let 𝒞 := pencil A step.toIsPencilProfile full.isLocal
  have hk' : (1000 : ℝ) ≤ k := mod_cast hk
  have k_one : (1 : ℝ) ≤ k := by linarith
  have q_pos : (0 : ℝ) < q := mod_cast NeZero.pos q
  obtain ⟨κ, κ_eq⟩ : ∃ κ : ℝ≥0, κ = 1 / (l * k ^ 99 + Λ * k : ℝ) := ⟨.mk _ (by positivity), rfl⟩
  have exact : 𝒞.HasFullContact l :=
    hasFullContact_pencil _ (eqOneOnSupport_window step.inside) full hl.ne' (step.hasSmallGaps le_rfl)
  have short : 𝒞.norm ≤ 2 := by
    refine Real.sqrt_le_iff.2 ⟨zero_le_two, ?_⟩
    grw [(isWindowSum_three hl 1).profileInner_self_le (pair_le (l := l))]
    norm_num
    linarith [log_three_le]
  have log_q : Real.log q ≤ 58 * k := by
    rw [hq]
    push_cast [Real.log_pow]
    nlinarith only [log_three_le, k_one]
  have three_le : 3 ≤ q ^ 2 := Nat.le_of_dvd (pow_pos (NeZero.pos q) 2) (dvd.pow two_ne_zero)
  have houses : ∀ s ∈ viewPoints 3 3 q, house ((s.elim 0 id : 𝓞 F) : F) ≤ ((q : ℝ≥0) ^ 2 : ℝ≥0) := by
    have small (j : ℕ) (le : j ≤ q ^ 2) := calc house ((j : 𝓞 F) : F)
      _ = j := by simp [house]
      _ ≤ ((q : ℝ≥0) ^ 2 : ℝ≥0) := mod_cast le
    simp only [viewPoints, forall_mem_insert, forall_mem_image, forall_mem_union, mem_singleton,
      forall_eq]
    exact ⟨by simpa using small 0, fun u _ => small u (u.2.le.trans three_le), small 3 three_le,
      by simpa using small _ le_rfl⟩
  obtain ⟨θ, θ_eq⟩ : ∃ θ : ℝ≥0, θ = 1 / (k : ℝ) ^ 3 := ⟨.mk _ (by positivity), rfl⟩
  have sq_le : (k : ℝ) ^ 2 ≤ k ^ 9 := pow_le_pow_right₀ k_one (by norm_num)
  obtain ⟨ζ, ⟨s, cheap⟩, sees, meets⟩ := exists_mean (Λ := Λ) (κ := κ) (k := k) (n := k ^ 9)
    (h := Fintype.card Unit * (5 * Real.log q)) (τ := Φ.p * l) (d := l * θ ^ 2) exact short
    (by simp; nlinarith only [log_q, hk']) (by simp [Φ]) (Nat.le_self_pow (by norm_num) _) (by push_cast; exact le_trans (by nlinarith only [hk']) sq_le)
    (by
      rw [κ_eq, Nat.cast_pow, ← pow_mul]
      exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right (by positivity)))
    ((card_viewPoints_le 3 q).trans (by norm_num)) houses
    (by
      push_cast
      have one : (1 : ℝ) ≤ k ^ 27 := one_le_pow₀ k_one
      calc ((k : ℝ) ^ 9) ^ 3 + 8 ≤ (k : ℝ) ^ 27 * 1000 ^ 31 := by linarith only [one]
        _ ≤ (k : ℝ) ^ 27 * (k : ℝ) ^ 31 := by gcongr
        _ = ((k : ℝ) ^ 29) ^ 2 := by ring
        _ ≤ (q : ℝ) ^ 2 := by grw [pow_le_side hq])
    (by
      push_cast
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      exact le_trans (by nlinarith only [Real.log_two_lt_d9, log_q, hk']) sq_le)
    (by
      gcongr
      calc (3 + 441 * (k : ℝ) ^ 2) / (k ^ 9 : ℕ) ≤ (k : ℝ) ^ 3 / (k ^ 9 : ℕ) := by gcongr; nlinarith only [hk', sq_nonneg (k : ℝ)]
        _ = _ := by rw [θ_eq]; push_cast; field)
  have long : 𝒞.norm ^ 2 - ‖ζ‖ ^ 2 ≤ 1 / k ^ 2 := by
    have hθ : (θ : ℝ) ∈ Set.Ioc 0 1 :=
      θ_eq ▸ ⟨by positivity, div_le_one_of_le₀ (one_le_pow₀ k_one) (by positivity)⟩
    have lossless := full.taylorNormLoss_eq (P := linearPolynomialCoords _) pair_le
    have carry : 𝒞.norm * (2 / k ^ 7) ≤ θ ^ 2 := by
      grw [short, θ_eq]
      field_simp
      linarith
    have free {β} {Z : SampleSpace → β} {o : A} (ho : IsOppositeInfo Z o) : κ * H o = 0 := by
      simp [ho.lipschitzHeight_eq_zero]
    have scaled : CoordLE ω (((3 : ℕ) : Unit → ℤ) • Y) (3 * q ^ 3) :=
      Nat.cast_smul_eq_nsmul (Unit → ℤ) 3 Y ▸ box.nearBox_right.coordLE.nsmul 3
    have uniformizer := Φ.isResidueStep_coordMod (r := 0) (i := k * 29) (by omega)
    rw [show Φ.p ^ (k * 29) = q from hq.symm] at uniformizer
    have zero : (ϑ 0) = 0 := by ext; simp [window_apply]
    refine ((le_add_of_nonneg_left (sq_nonneg _)).trans <| step.dist_sq_add_le_scaled box
      full.isLocal hθ (by simpa using! add_le_add (mul_eq_zero_of_left lossless _).le carry) le_rfl
      uniformizer scaled sees free meets).trans ?_
    simp only [zero, SplittingHoms.digitPoint_zero, lipschitzHeight_zero, θ_eq]
    norm_num
    field_simp
    linarith
  have κ_pos : (0 : ℝ) < κ := κ_eq ▸ by positivity
  have price : (κ * Λ : ℝ) ≤ 1 / k := by
    rw [κ_eq, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact le_add_of_nonneg_left (by positivity)
  have eq : κ * (l * k ^ 97 + Λ * (1 / k) : ℝ) = 1 / k ^ 2 := by rw [κ_eq]; field
  grw [long, price, div_pow, one_pow] at cheap
  exact ⟨s, le_of_mul_le_mul_left (b := H (𝒞.fibre s)) (by linarith only [cheap, eq]) κ_pos⟩

theorem period_height (hk : 1000 ≤ k) {V} (small : CoordLE ω V k)
    (full : A.HasFullNorm (ϑ 1) (ι ∘ V)) :
    NearHeightLE (1 / k) (A.digitPoint (ϑ 1) (ι ∘ V)) (l * k ^ 97) := by
  intro Λ
  obtain ⟨q, hq⟩ : ∃ q, q = 3 ^ (k * 29) := ⟨_, rfl⟩
  have : NeZero q := ⟨by simp [hq]⟩
  have hk' : (1000 : ℝ) ≤ k := mod_cast hk
  have hV : IsLocal V := full.isLocal.of_factorsThrough fun o o' eq =>
    funext fun i => Int.cast_injective (congrFun eq i)
  have trivial : Uniform ((0 : _ →+ Unit) ∘ V) :=
    ⟨∅, _, ⟨_, id, (Equiv.punitProd _).symm.bijective⟩, rfl⟩
  have k_le : k ≤ q := (Nat.le_self_pow (n := 29) (by norm_num) k).trans (mod_cast pow_le_side hq)
  have short : CoordLE ω V (3 * q ^ 3) := small.mono (by linarith [Nat.le_self_pow three_ne_zero q])
  have large := calc ((k : ℝ) ^ 7) ^ 4 * (2 * 3 + 1)
    _ ≤ (k ^ 7) ^ 4 * k := by gcongr; linarith
    _ = k ^ 29 := by ring
    _ ≤ q := pow_le_side hq
  obtain ⟨T, Y, _, P, box : IsBoxPair ω q 3 (k ^ 7) (V + T) Y, -, -,
      fresh : Independent P V, known : (pair T Y).FactorsThrough P⟩ :=
    exists_isBoxPair (by simp) trivial hV .rfl short (one_le := one_le_pow₀ (by linarith)) large
  have both := full_boxPair (A := A) hl (hq ▸ pow_dvd_pow 3 (by omega)) box
  let W (s : 𝓞 F) := charted s (concat (ι ∘ (V + T)) (ι ∘ Y))
  obtain ⟨s, cheap⟩ := exists_fibre_digitPoint_height_le (A := A) (Λ := Λ) hl hk hq box
  let Z := concat (ι ∘ T + s • ι ∘ Y) (ι ∘ Y)
  have whole : A.HasFullNorm 𝐚 (W s) := both.randomTaylorCoeffs pair_le s
  have noise : Independent (ι ∘ V) Z := (fresh.mono known .rfl).symm.mono (.comp_left .rfl _)
    (by simp +contextual [FactorsThrough, concat, Z])
  have split (o) : W s o = Z o + extend Embedding.inl (ι (V o)) 0 := by
    ext (_ | _) <;> simp [W, Z, extend_def, add_comm (ι (V o) _), add_right_comm _ (ι (V o) _)]
  refine le_trans (b := lipschitzHeight Λ 0 (A.digitPoint 𝐚 (W s))) ?_ cheap
  have fixed : DependsOnVar (0 : A) (ι ∘ V) := .zero _
  simpa [BusemannPairing.zero_right] using!
    full.lipschitzHeight_sub_le_of_eq_add (e := .inl) (a := 𝐚) (f := id) (v := 1) (G := 0) (Λ := Λ)
      whole .rfl noise split fixed (by simp)

end FontaineMazurTheory.Windows
