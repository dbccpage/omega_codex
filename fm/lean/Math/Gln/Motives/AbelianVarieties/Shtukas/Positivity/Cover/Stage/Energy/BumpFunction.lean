import Gln.Motives.AbelianVarieties.Covers.Curve.PolynomialEnergy

noncomputable section
namespace AbelianMotives.Cloth
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Crossings GaussianFoundations.Graphs GaussianFoundations.Places MeasureTheory Set Filter
open GaussianFoundations.Motives (Onto constIndicatorProfile GalQ Qbar)
open GaussianFoundations.Flag (extendedHeight)
open ShtukaTheory.Positive.Cover (CompositumGroupData URep Embeds HasCoords)
variable {L : Lin} [World L] [Sheaves L] [Places L] {𝒵 𝒵' : Flow} {c : Curve L 𝒵} [MovingDivisors c] [Graphs c] [GraphBoxes c]
  {G₀ : QGroup} {Γ : Type} [Group Γ]

namespace BumpFunctionEnergy

section
open Matrix
variable {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ)

def hs : ℝ := ∑ j, ∑ i, ‖A i j‖ ^ 2

theorem hs_nonneg : 0 ≤ hs A := by unfold hs; positivity

theorem trace_eq_hs : (Aᴴ * A).trace = hs A := by simp [hs, Matrix.trace, mul_apply, Complex.conj_mul']

theorem entry_le_hs (i j : ι) : ‖A i j‖ ^ 2 ≤ hs A :=
  (Finset.single_le_sum (f := fun i => ‖A i j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)).trans <|
    Finset.single_le_sum (f := fun j => ∑ i, ‖A i j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)

end

section
variable (ρ : URep G₀)

def away (g : G₀) : ℝ := hs (ρ.σ g - 1)

theorem continuous_away : Continuous (away ρ) :=
  continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ =>
    ((ρ.continuous.sub continuous_const).matrix_elem i j).norm.pow 2

theorem away_eq (a b : G₀) : away ρ (a⁻¹ * b) = hs (ρ.σ b - ρ.σ a) := by
  have e : ρ.σ b - ρ.σ a = ρ.σ a * (ρ.σ (a⁻¹ * b) - 1) := by rw [mul_sub, ← map_mul, mul_inv_cancel_left, mul_one]
  rw [away, ← Complex.ofReal_inj, ← trace_eq_hs, ← trace_eq_hs, e, Matrix.conjTranspose_mul, ← ρ.inv, mul_assoc,
    ← mul_assoc (ρ.σ a⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem away_mul (a b : G₀) : away ρ (a * b) ≤ 2 * away ρ a + 2 * away ρ b := by
  have e := away_eq ρ a (a * b)
  rw [inv_mul_cancel_left] at e
  rw [e]
  simp only [away, hs, Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.sub_apply]
  gcongr with j _ i _
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub _ (ρ.σ a i j) _) 2).trans ?_
  linarith [sq_nonneg (‖ρ.σ (a * b) i j - ρ.σ a i j‖ - ‖ρ.σ a i j - (1 : Matrix _ _ ℂ) i j‖)]

def pull {π₀ : Onto 𝒵 (Z.flow G₀)} (real : ∀ t, π₀ (𝒵.real t) = Z.tau t) : Zeros.URep 𝒵 where
  ι := ρ.ι
  hom := ρ.σ.comp ((MonoidHom.mk' Z.g Z.g_mul : Z G₀ →* G₀).comp π₀.hom.toMonoidHom)
  continuous := ρ.continuous.comp (Z.continuous_g.comp π₀.hom.continuous)
  unitary z := by
    rw [MonoidHom.comp_apply, map_inv, ρ.inv]; rfl
  real t := by
    change ρ.σ (Z.g (π₀ (𝒵.real t))) = 1
    rw [real, Z.tau_g, map_one]

theorem away_mem {π₀ : Onto 𝒵 (Z.flow G₀)} (real : ∀ t, π₀ (𝒵.real t) = Z.tau t) :
    (fun z => (away ρ (Z.g (π₀ z)) : ℂ)) ∈ Zeros.polys 𝒵 := by
  have m (i j : ρ.ι) := sub_mem ((pull ρ real).entry_mem i j) (algebraMap_mem (Zeros.polys 𝒵) ((1 : Matrix _ _ ℂ) i j))
  convert sum_mem (S := Zeros.polys 𝒵) (t := .univ) fun j _ => sum_mem (t := .univ) fun i _ =>
    mul_mem (m i j) (star_mem (m i j)) using 1
  ext z
  simp only [away, hs, Complex.ofReal_sum, Complex.ofReal_pow, Finset.sum_apply, ← Complex.mul_conj']
  rfl

theorem exists_cells {x : ℝ} (hx : 2 ≤ x) : ∃ (ι : Type) (_ : Fintype ι) (cell : G₀ → ι),
    Fintype.card ι ≤ x ^ (2 * Fintype.card ρ.ι * Fintype.card ρ.ι) ∧
    ∀ a b, cell a = cell b → x ^ 2 * away ρ (a⁻¹ * b) ≤ Fintype.card ρ.ι * (Fintype.card ρ.ι * 32) := by
  let f (t : ℝ) (h : |t| ≤ 1) : Fin ⌊x⌋₊ := ⟨⌊x * (t + 1) / 4⌋₊, (Nat.floor_lt (by nlinarith [abs_le.1 h])).2
    (by nlinarith [abs_le.1 h, Nat.lt_floor_add_one x])⟩
  have close {s t} (hs ht) (e : f s hs = f t ht) : x ^ 2 * (t - s) ^ 2 ≤ 16 := by
    have k {t : ℝ} (h : |t| ≤ 1) := (Nat.floor_eq_iff (a := x * (t + 1) / 4) (by nlinarith [abs_le.1 h])).1 rfl
    have a := k hs
    have b := k ht
    rw [show ⌊x * (s + 1) / 4⌋₊ = ⌊x * (t + 1) / 4⌋₊ from congrArg Fin.val e] at a
    linarith [sq_le_sq' (a := x * (t - s)) (b := 4) (by linarith) (by linarith)]
  have le (g i j) : ‖ρ.σ g i j‖ ≤ 1 := entry_norm_bound_of_unitary (Matrix.mem_unitaryGroup_iff.2
    (by rw [Matrix.star_eq_conjTranspose, ← ρ.inv, ← map_mul, mul_inv_cancel, map_one])) i j
  have re (g i j) := (Complex.abs_re_le_norm _).trans (le g i j)
  have im (g i j) := (Complex.abs_im_le_norm _).trans (le g i j)
  refine ⟨_, inferInstance, fun g i j => (f _ (re g i j), f _ (im g i j)), ?_, fun a b e => ?_⟩
  · rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← sq, ← pow_mul, ← pow_mul, ← mul_assoc,
      Nat.cast_pow]
    gcongr
    exact Nat.floor_le (by linarith)
  · rw [away_eq, hs, Finset.mul_sum, ← nsmul_eq_mul, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun j _ => (Finset.mul_sum ..).trans_le (Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_)
    have k := Prod.ext_iff.1 (congrFun₂ e i j)
    rw [Complex.sq_norm, Complex.normSq_apply, Matrix.sub_apply, Complex.sub_re, Complex.sub_im]
    linarith [close (re a i j) (re b i j) k.1, close (im a i j) (im b i j) k.2]

variable {ρ} in
theorem dist_le_away {K : NNReal} (anti : AntilipschitzWith K fun g i j => ρ.σ g i j) (g : G₀) :
    dist g 1 ^ 2 ≤ K ^ 2 * away ρ g := by
  rw [← Real.sq_sqrt (show 0 ≤ away ρ g from hs_nonneg _), ← mul_pow]
  gcongr
  refine (anti.le_mul_dist g 1).trans (mul_le_mul_of_nonneg_left ?_ K.2)
  refine (dist_pi_le_iff (Real.sqrt_nonneg _)).2 fun i => (dist_pi_le_iff (Real.sqrt_nonneg _)).2 fun j => ?_
  rw [dist_eq_norm, map_one]
  exact Real.le_sqrt_of_sq_le (entry_le_hs (ρ.σ g - 1) i j)

end

variable {A B W a : 𝒵 → ℝ}

theorem energy_of_add [Arith c] (o : IsOpenProfile A) (b : c.square.Fin B) (s : c.square.Fin (A + B)) :
    c.square.Fin A ∧ c.square.E A ≤ 2 * (c.square.E (A + B) + c.square.E B) := by
  obtain ⟨S, solved⟩ := Arith.solved (c := c)
  have G := solved.gives
  have o' : Zeros.IsOpenProfile A := ⟨o.1, o.2, o.3, o.4⟩
  have sum := ((G.hasSum s).add (G.hasSum b)).mul_left 2
  have le (π : (𝒵 → ℂ) × ℝ) : ‖S.m π.1 π.2 * Zeros.normSq π.1 π.2 A‖ ≤
      2 * (S.m π.1 π.2 * Zeros.normSq π.1 π.2 (A + B) + S.m π.1 π.2 * Zeros.normSq π.1 π.2 B) :=
    (S.norm_terms_le (f := (Zeros.normSq · · A)) (g := fun χ t => 2 * (Zeros.normSq χ t (A + B) + Zeros.normSq χ t B)) (fun χ i t => by
      have b := (c.square.energy.profile b).isBdd; have s := (c.square.energy.profile s).isBdd
      have n := Zeros.Irr.normSq_nonneg i t o'.isBdd
      have := (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Zeros.Irr.sqrt_normSq_add_le i t s b.neg) 2).trans add_sq_le
      simpa [abs_of_nonneg n, n, Zeros.Irr.normSq_nonneg i t s, Zeros.Irr.normSq_nonneg i t b] using this) π).trans_eq
      (by rw [Zeros.Spectrum.terms]; ring)
  have f := G.fin o' (sum.summable.of_norm_bounded le)
  have k : 2 * c.square.E A ≤ 2 * (2 * c.square.E (A + B) + 2 * c.square.E B) :=
    hasSum_le (fun π => (le_abs_self _).trans (le π)) (G.hasSum f) sum
  exact ⟨f, by linarith⟩

theorem energy_lattice (a : c.square.Fin A) (b : c.square.Fin B) (w : IsProfile W) (top : A ⊔ B ≤ W) :
    c.square.E (A ⊔ B) + c.square.E (A ⊓ B) ≤ c.square.E A + c.square.E B + 2 * (mass W * comass W) := by
  obtain ⟨sup, inf, sub⟩ := a.lattice b
  have mono {φ} (f : c.square.Fin φ) (l : φ ≤ W) := have a := f.profile
    And.intro (mul_nonneg (mass_nonneg a) (comass_nonneg a)) (mul_le_mul (mass_mono a w l) (comass_mono a w l) (comass_nonneg a) (mass_nonneg w))
  linarith [mono sup top, mono inf (inf_le_sup.trans top), mono a (le_sup_left.trans top), mono b (le_sup_right.trans top)]

def rampFunction₂ (a : 𝒵 → ℝ) (M : ℝ) : 𝒵 → ℝ := intervalSlab 𝒵 1 0 1 ⊓ fun z => max (2 - M * a z) 0

theorem rampFunction_apply (M z) : rampFunction₂ a M z = if 𝒵.pos z ∈ Ioo 0 1 then min 1 (max (2 - M * a z) 0) else 0 := by
  rw [rampFunction₂, Pi.inf_apply, intervalSlab_apply]
  by_cases h : 𝒵.pos z ∈ Ioo 0 1
  · rw [if_pos h, if_pos (mem_Ioo.1 h)]
  · rw [if_neg h, if_neg (mem_Ioo.not.1 h)]; exact min_eq_left (le_max_right ..)

theorem isOpenProfile_ramp (ca : Continuous a) (M) : IsOpenProfile (rampFunction₂ a M) := by
  have b := isOpenProfile_band (Z := 𝒵) (a := 0) (b := 1) zero_le_one
  have n : 0 ≤ rampFunction₂ a M := le_inf b.nonneg fun _ => le_max_right ..
  have l : rampFunction₂ a M ≤ intervalSlab 𝒵 1 0 1 := inf_le_left
  refine ⟨n, b.lsc.inf (Continuous.lowerSemicontinuous (by fun_prop)),
    ⟨1, forall_mem_range.2 fun z => (l z).trans (intervalSlab_le zero_le_one)⟩, b.compact.mono fun z m => ?_⟩
  exact (((n z).lt_of_ne' m).trans_le (l z)).ne'

theorem ramp_quadratic_bound_in_slope [Arith c] (m : (fun z => (a z : ℂ)) ∈ Zeros.polys 𝒵) (n : 0 ≤ a) :
    ∃ s : ℝ, ∀ M ≥ 1, c.square.Fin (rampFunction₂ a M) ∧ c.square.E (rampFunction₂ a M) ≤ s * M ^ 2 := by
  obtain ⟨S, solved⟩ := Arith.solved (c := c)
  have ca : Continuous a := Complex.continuous_re.comp (Zeros.polys.continuous m)
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨T, t, e⟩ : ∃ T, c.square.Fin T ∧ ∀ z, 𝒵.pos z ∈ Ioo 0 1 → T z = a z :=
    ⟨_, (solved.gives.of_test (Zeros.flowTestFunctions.mem β.contDiff β.hasCompactSupport m) fun z => mul_nonneg β.nonneg (n z)).1, fun z i => by
      simp [β.one_of_mem_closedBall (x := 𝒵.pos z) (by simpa [abs_of_pos i.1] using i.2.le)]⟩
  have b₁ := square_finite_band c (a := 0) (b := 1) zero_le_one
  have b₂ := square_finite_band c (a := 0) (b := 1) zero_le_two
  have w := t.profile.add b₂.profile
  have l₁ : intervalSlab 𝒵 1 0 1 ≤ intervalSlab 𝒵 2 0 1 := fun z => by simp only [intervalSlab_apply]; split_ifs <;> norm_num
  refine ⟨2 * (c.square.E T + 2 * (mass (T + intervalSlab 𝒵 2 0 1) * comass (T + intervalSlab 𝒵 2 0 1)) + (2 * c.square.E (intervalSlab 𝒵 2 0 1) +
    c.square.E (intervalSlab 𝒵 1 0 1) + 2 * (mass (intervalSlab 𝒵 2 0 1) * comass (intervalSlab 𝒵 2 0 1)))), fun M l => ?_⟩
  have M0 : 0 ≤ M := zero_le_one.trans l
  obtain ⟨f, ef⟩ := t.smul M0
  obtain ⟨sup, inf, -⟩ := f.lattice b₂
  obtain ⟨sup', inf', -⟩ := inf.lattice b₁
  have k := energy_lattice f b₂ ((t.isOpen.add b₂.isOpen).smul M0).profile fun z => by
    have p : 0 ≤ T z := t.profile.nonneg z
    have q : 0 ≤ intervalSlab 𝒵 2 0 1 z := b₂.profile.nonneg z
    simp only [Pi.sup_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact sup_le (by nlinarith) (by nlinarith)
  have k' := energy_lattice inf b₁ b₂.profile (sup_le inf_le_right l₁)
  have eq : rampFunction₂ a M + (M • T ⊓ intervalSlab 𝒵 2 0 1 ⊔ intervalSlab 𝒵 1 0 1) = intervalSlab 𝒵 2 0 1 := by
    ext z
    simp only [Pi.add_apply, Pi.sup_apply, Pi.inf_apply, Pi.smul_apply, smul_eq_mul, rampFunction_apply, intervalSlab_apply, mem_Ioo]
    split_ifs with h
    · rw [e z h]; generalize M * a z = y; grind
    · simp
  obtain ⟨fin, le⟩ := energy_of_add (isOpenProfile_ramp ca M) sup' (eq.symm ▸ b₂)
  rw [eq] at le
  rw [mass_smul, comass_smul, ef] at k
  have M1 : 1 ≤ M ^ 2 := one_le_pow₀ l
  have pos : 0 ≤ 2 * c.square.E (intervalSlab 𝒵 2 0 1) + c.square.E (intervalSlab 𝒵 1 0 1) + 2 * (mass (intervalSlab 𝒵 2 0 1) * comass (intervalSlab 𝒵 2 0 1)) := by
    linarith [b₁.nonneg, b₂.nonneg, mul_nonneg (mass_nonneg b₂.profile) (comass_nonneg b₂.profile)]
  exact ⟨fin, by linarith [le_mul_of_one_le_right pos M1, sup.nonneg, inf'.nonneg]⟩

end BumpFunctionEnergy
open BumpFunctionEnergy

theorem exists_bump [Arith c] {ρ : URep G₀} (emb : Embeds ρ) {π₀ : Onto 𝒵 (Z.flow G₀)} (real : ∀ t, π₀ (𝒵.real t) = Z.tau t) :
    ∃ n : ℕ, ∀ᶠ E in atTop, ∀ r ∈ Ioc (0 : ℝ) 1, Nonempty (Bump c π₀ r ((E / r) ^ n)) := by
  obtain ⟨K, -, anti⟩ := emb
  obtain ⟨s, size⟩ := ramp_quadratic_bound_in_slope (c := c) (away_mem ρ real) fun _ => hs_nonneg _
  refine ⟨2 * Fintype.card ρ.ι * Fintype.card ρ.ι + 5, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop s, eventually_ge_atTop (2 * (K : ℝ) ^ 2 + 1),
    eventually_ge_atTop (128 * (Fintype.card ρ.ι : ℝ) ^ 2)] with E e₁ e₂ e₃ e₄ r ⟨r0, r1⟩
  have le : E ≤ E / r := le_div_self (by linarith) r0 r1
  have eq : E / r * r = E := by field_simp
  generalize E / r = x at *
  have x1 : 1 ≤ x := by linarith
  have x0 : 0 < x := by linarith
  obtain ⟨ι, _, cell, card, close⟩ := exists_cells ρ (e₁.trans le)
  obtain ⟨fin, en⟩ := size (x / r) ((one_le_div r0).2 (by linarith))
  obtain ⟨P, o, comp, val⟩ : ∃ P : Z G₀ → ℝ, IsOpenProfile (Z := Z.flow G₀) P ∧
      P ∘ π₀ = rampFunction₂ (fun z => away ρ (Z.g (π₀ z))) (x / r) ∧
      ∀ z, P z = if z.t ∈ Ioo 0 1 then min 1 (max (2 - x / r * away ρ z.g) 0) else 0 :=
    ⟨rampFunction₂ (𝒵 := Z.flow G₀) (fun z => away ρ (Z.g z)) (x / r), isOpenProfile_ramp ((continuous_away ρ).comp Z.continuous_g) _,
      funext fun z => (rampFunction_apply (𝒵 := Z.flow G₀) ..).trans (by rw [π₀.pos_hom, rampFunction_apply]), rampFunction_apply (𝒵 := Z.flow G₀) _⟩
  rw [← comp] at fin en
  refine ⟨ι, cell, card.trans (pow_le_pow_right₀ x1 (by omega)), P, ⟨o, fin, en.trans ?_⟩,
    fun z => by rw [val]; split_ifs <;> simp, fun {z} pos => not_not.1 fun h => by simp only [val, h, ↓reduceIte, lt_irrefl] at pos,
    fun {z} pos => ?_,
    fun {t a a' b b'} ht ha hb => ?_⟩
  · have : x / r ≤ x ^ 2 := by rw [div_le_iff₀ r0]; nlinarith
    calc _ ≤ x * (x ^ 2) ^ 2 := by gcongr; linarith
      _ = x ^ 5 := by ring
      _ ≤ _ := pow_le_pow_right₀ x1 (by omega)
  · have lt : x / r * away ρ z.g < 2 := not_le.1 fun h => by simp [val, max_eq_right (sub_nonpos.2 h)] at pos
    rw [div_mul_eq_mul_div, div_lt_iff₀ r0] at lt
    refine lt_of_pow_lt_pow_left₀ 2 r0.le ((dist_le_away anti _).trans_lt ?_)
    have : 0 ≤ away ρ z.g := hs_nonneg _
    subst eq
    nlinarith [mul_lt_mul_of_pos_right lt r0]
  · have : x / r * away ρ (a⁻¹ * a' * (b⁻¹ * b')) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one r0]
      refine le_of_mul_le_mul_left ?_ x0
      linarith [mul_le_mul_of_nonneg_left (away_mul ρ (a⁻¹ * a') (b⁻¹ * b')) (sq_nonneg x), close _ _ ha, close _ _ hb]
    simp only [val, ht, ↓reduceIte, min_eq_left_iff]
    exact le_max_of_le_left (by linarith)

end AbelianMotives.Cloth
