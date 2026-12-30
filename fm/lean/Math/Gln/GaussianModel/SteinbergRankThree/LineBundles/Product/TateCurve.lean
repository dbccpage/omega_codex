import Gln.GaussianModel.SteinbergRankThree.Lamination.Defs

noncomputable section
namespace SteinbergRankThree.Bundles
open Half Lam Filter MeasureTheory Set
open scoped NNReal

variable [Datum]

class TatePeriod where
  q : ℚ_[ℓ]
  norm_q : ‖q‖ = (ℓ : ℝ)⁻¹

def Period : Type := Multiplicative ℤ

instance : CommGroup Period := inferInstanceAs (CommGroup (Multiplicative ℤ))
instance : Countable Period := inferInstanceAs (Countable ℤ)

def Period.int : Period ≃ ℤ := Multiplicative.toAdd

omit [Datum] in @[simp] theorem Period.int_one : Period.int 1 = 0 := rfl
omit [Datum] in @[simp] theorem Period.int_mul (a b : Period) : (a * b).int = a.int + b.int := rfl
omit [Datum] in @[simp] theorem Period.int_inv (a : Period) : a⁻¹.int = -a.int := rfl

def Odometer : Type := ℤ_[ℓ]

namespace Odometer

instance instNormedCommRing : NormedCommRing Odometer := inferInstanceAs (NormedCommRing ℤ_[ℓ])
instance instCharZero : CharZero Odometer := inferInstanceAs (CharZero ℤ_[ℓ])
instance : CompactSpace Odometer := inferInstanceAs (CompactSpace ℤ_[ℓ])
instance : MeasureSpace Odometer := letI := borel Odometer; haveI : BorelSpace Odometer := ⟨rfl⟩; ⟨.addHaarMeasure ⊤⟩
instance instBorelSpace : BorelSpace Odometer := ⟨rfl⟩
instance instIsAddHaarMeasureVolume : (volume : Measure Odometer).IsAddHaarMeasure := inferInstanceAs (Measure.addHaarMeasure ⊤).IsAddHaarMeasure
instance : IsProbabilityMeasure (volume : Measure Odometer) := ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩

instance : MulAction Period Odometer where
  smul k g := (k.int : Odometer) + g
  one_smul g := by change ((0 : ℤ) : Odometer) + g = g; simp
  mul_smul a b g := by change ((a.int + b.int : ℤ) : Odometer) + g = a.int + (b.int + g); simp [add_assoc]

theorem smul_def (k : Period) (g : Odometer) : k • g = k.int + g := rfl

theorem denseRange (g : Odometer) : DenseRange fun k : Period => k • g :=
  ((add_right_surjective g).denseRange.comp (PadicInt.denseRange_intCast (p := ℓ)) (continuous_add_const g) :)

instance : Transversal Period Odometer :=
  haveI : ContinuousConstSMul Period Odometer := ⟨fun _ => continuous_const_add _⟩
  haveI : SMulInvariantMeasure Period Odometer volume := ⟨fun _ _ _ => measure_preimage_add ..⟩
  ⟨0, denseRange 0⟩

end Odometer

namespace Torus

theorem one_lt : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
theorem one_lt' : (1 : ℝ≥0) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
theorem ell_ne : (ℓ : ℝ≥0) ≠ 0 := (one_pos.trans one_lt').ne'

theorem rpow_le_iff {a b : ℝ} : (ℓ : ℝ≥0) ^ a ≤ ℓ ^ b ↔ a ≤ b := by
  rw [← NNReal.coe_le_coe]; simpa using Real.rpow_le_rpow_left_iff one_lt

def val (y : Clˣ) : ℝ := -Real.logb ℓ ‖(y : Cl)‖

theorem nnnorm_eq (y : Clˣ) : ‖(y : Cl)‖₊ = (ℓ : ℝ≥0) ^ (-val y) :=
  NNReal.eq <| by simp [val, Real.rpow_logb (one_pos.trans one_lt) one_lt.ne']

@[simp] theorem val_one : val 1 = 0 := by simp [val]
@[simp] theorem val_mul (y z : Clˣ) : val (y * z) = val y + val z := by simp [val, Real.logb_mul, add_comm]
@[simp] theorem val_inv (y : Clˣ) : val y⁻¹ = -val y := by simp [val]
@[simp] theorem val_zpow (y : Clˣ) (n : ℤ) : val (y ^ n) = n * val y := by simp [val, Real.logb, mul_div_assoc]
@[simp] theorem val_pow (y : Clˣ) (n : ℕ) : val (y ^ n) = n * val y := mod_cast val_zpow y n

theorem mem_region {y : Clˣ} {R : ℕ} : y ∈ region Clˣ R ↔ |val y| ≤ R := by
  have : y ∈ region Clˣ R ↔ ‖(y : Cl)‖₊ ≤ ℓ ^ R ∧ ‖((y⁻¹ : Clˣ) : Cl)‖₊ ≤ ℓ ^ R := by simp [region, walls]
  rw [this, nnnorm_eq, nnnorm_eq, ← NNReal.rpow_natCast, rpow_le_iff, rpow_le_iff, val_inv, neg_neg, abs_le', and_comm]

theorem height_eq (y : Clˣ) : height y = (ℓ : ℝ≥0) ^ |val y| := by
  have e : generators Clˣ = {fun z => z.1, fun z => (z.1)⁻¹} := by ext; simp [generators, walls, or_comm, eq_comm]
  have : ⨆ g : generators Clˣ, ‖g.1 y‖₊ = ‖(y : Cl)‖₊ ⊔ ‖((y⁻¹ : Clˣ) : Cl)‖₊ := by
    rw [← sSup_image' (f := fun g : Clˣ → Cl => ‖g y‖₊), e, image_pair, csSup_pair]; simp
  have m : Monotone fun a : ℝ => (ℓ : ℝ≥0) ^ a := fun _ _ => rpow_le_iff.2
  rw [height, this, nnnorm_eq, nnnorm_eq, ← m.map_max, val_inv, neg_neg, max_comm (-val y)]
  exact sup_eq_right.2 (NNReal.one_le_rpow one_lt'.le (abs_nonneg _))

theorem isFn_val {𝕜 : Coef} : IsFn 𝕜 fun y : Clˣ => (y : Cl) := mem_Fn.1 (Algebra.subset_adjoin (.inl ⟨(), rfl⟩))
theorem isFn_inv {𝕜 : Coef} : IsFn 𝕜 fun y : Clˣ => (y : Cl)⁻¹ := mem_Fn.1 (Algebra.subset_adjoin (.inr ⟨_, rfl, rfl⟩))

@[fun_prop] theorem isFn_zpow {𝕜 : Coef} (n : ℤ) : IsFn 𝕜 fun y : Clˣ => (y : Cl) ^ n := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using isFn_val.pow n
  · simpa using isFn_inv.pow n

theorem isFn_iff {P : Type} [Leaf P] {𝕜 : Coef} {f : P → Clˣ} : IsFn 𝕜 f ↔ (IsFn 𝕜 fun z => (f z : Cl)) ∧ IsFn 𝕜 fun z => (f z : Cl)⁻¹ :=
  ⟨fun h => ⟨isFn_val.comp h, isFn_inv.comp h⟩, fun h => by
    rintro _ (⟨_, rfl⟩ | ⟨_, rfl, rfl⟩)
    exacts [mem_Fn.2 h.1, mem_Fn.2 h.2]⟩

def chord (j : ℤ) (v : ℝ) : ℝ := (2 * j + 1) * v - j * (j + 1)

def parabola (v : ℝ) : ℝ := chord ⌊v⌋ v

theorem chord_le (j : ℤ) (v : ℝ) : chord j v ≤ parabola v := by
  have a := Int.floor_le v
  have b := Int.lt_floor_add_one v
  unfold parabola chord
  obtain h | rfl | h := lt_trichotomy j ⌊v⌋
  · have : (j : ℝ) + 1 ≤ ⌊v⌋ := mod_cast h
    nlinarith
  · rfl
  · have : (⌊v⌋ : ℝ) + 1 ≤ j := mod_cast h
    nlinarith

theorem parabola_add (k : ℤ) (v : ℝ) : parabola (k + v) = parabola v + 2 * k * v + k ^ 2 := by
  simp only [parabola, chord, Int.floor_intCast_add, Int.cast_add]; ring

variable [TatePeriod]

def tatePeriodUnit : Clˣ := .mk0 (algebraMap ℚ_[ℓ] Cl TatePeriod.q) <| norm_ne_zero_iff.1 <| by
  rw [norm_algebraMap', TatePeriod.norm_q]; exact inv_ne_zero (one_pos.trans one_lt).ne'

@[simp] theorem val_nome_eq_one : val tatePeriodUnit = 1 := by
  rw [val, tatePeriodUnit, Units.val_mk0, norm_algebraMap', TatePeriod.norm_q]; simp [Real.logb_self_eq_one one_lt]

@[fun_prop] theorem isFn_nome_zpow {P : Type} [Leaf P] {𝕜 : Coef} (n : ℤ) : IsFn 𝕜 fun _ : P => (tatePeriodUnit : Cl) ^ n :=
  mem_Fn.1 ((Fn 𝕜 P).algebraMap_mem ⟨_, zpow_mem (𝕜.field.algebraMap_mem _) n⟩)

instance : MulAction Period Clˣ where
  smul k y := tatePeriodUnit ^ k.int * y
  one_smul y := by change tatePeriodUnit ^ (0 : ℤ) * y = y; simp
  mul_smul a b y := by change tatePeriodUnit ^ (a.int + b.int) * y = tatePeriodUnit ^ a.int * (tatePeriodUnit ^ b.int * y); rw [zpow_add, mul_assoc]

theorem smul_def (k : Period) (y : Clˣ) : k • y = tatePeriodUnit ^ k.int * y := rfl

@[simp] theorem val_smul (k : Period) (y : Clˣ) : val (k • y) = k.int + val y := by simp [smul_def]

instance : LeafAction Clˣ Period := ⟨fun k => isFn_iff.2
  ⟨by simpa [smul_def] using (isFn_nome_zpow k.int).mul isFn_val, by simpa [smul_def, mul_comm] using (isFn_nome_zpow (-k.int)).mul isFn_inv⟩⟩

instance : IsLamination Clˣ Period Odometer where
  transversal := inferInstance
  leafAction := inferInstance
  openPos := inferInstance
  free e := Period.int.injective (by simpa [Odometer.smul_def] using e)
  proper R _ := ((finite_Icc (-(2 * R : ℤ)) (2 * R)).preimage Period.int.injective.injOn).subset fun k ⟨_, z, a, b⟩ => by
    simp only [mem_region, val_smul, abs_le] at a b
    constructor <;> rify <;> linarith
  cocompact {Z} o n := by
    obtain ⟨F, h⟩ := isCompact_univ.elim_finite_subcover (fun k : Period => (k • ·) ⁻¹' Z) (fun _ => o.preimage (continuous_const_add _))
      fun g _ => mem_iUnion.2 ((Odometer.denseRange g).exists_mem_open o n)
    refine ⟨F.sup (·.int.natAbs) + 1, fun g z => ?_⟩
    obtain ⟨k, m, e⟩ := mem_iUnion₂.1 (h (mem_univ (Period.int.symm (-⌊val z⌋) • g)))
    refine ⟨k * _, by rwa [mul_smul], mem_region.2 ?_⟩
    have l := Finset.le_sup (f := (·.int.natAbs)) m
    generalize F.sup (·.int.natAbs) = R at l ⊢
    have l : |(k.int : ℝ)| ≤ R := by simpa using (Nat.cast_le (α := ℝ)).2 l
    have a := Int.floor_le (val z)
    have b := Int.lt_floor_add_one (val z)
    simp only [abs_le, val_smul, Period.int_mul, Equiv.apply_symm_apply] at l ⊢
    push_cast; constructor <;> linarith

def theta (y : Clˣ) : ℝ≥0 := (ℓ : ℝ≥0) ^ parabola (val y)

def peak (j : ℤ) (y : Clˣ) : Clˣ := tatePeriodUnit ^ (j * (j + 1)) * y ^ (-(2 * j + 1))

theorem isFn_monomial {𝕜 : Coef} (a b : ℤ) : IsFn 𝕜 fun y : Clˣ => tatePeriodUnit ^ a * y ^ b :=
  isFn_iff.2 ⟨by simpa using (isFn_nome_zpow a).mul (isFn_zpow b), by simpa [mul_comm] using (isFn_nome_zpow (-a)).mul (isFn_zpow (-b))⟩

theorem nnnorm_peak (j : ℤ) (y : Clˣ) : ‖(peak j y : Cl)‖₊ = (ℓ : ℝ≥0) ^ chord j (val y) := by
  rw [nnnorm_eq, peak, val_mul, val_zpow, val_zpow, val_nome_eq_one, chord]; push_cast; ring_nf

theorem isPeak (j : ℤ) : IsPeak theta 1 fun y => (peak j y : Cl) where
  isFn := (isFn_iff.1 (isFn_monomial _ _)).1
  inv := (isFn_iff.1 (isFn_monomial _ _)).2
  ne_zero _ := Units.ne_zero _
  le y := (nnnorm_peak j y).trans_le (rpow_le_iff.2 (chord_le ..))
  decay y z := by
    conv_rhs => rw [← NNReal.rpow_one (ℓ : ℝ≥0)]
    simp only [pow_one, nnnorm_peak, theta, height_eq, ← NNReal.rpow_sub ell_ne, ← NNReal.rpow_add ell_ne, rpow_le_iff]
    have h (v) := And.intro (chord_le j v) (And.intro (chord_le (j + 1) v) (chord_le (j - 1) v))
    have ⟨_, _, _⟩ := h (val y)
    have ⟨_, _, _⟩ := h (val z)
    simp only [chord] at *; push_cast at *
    obtain ⟨e, -⟩ | ⟨e, -⟩ := abs_cases (val z) <;> linarith [le_abs_self (val y), neg_le_abs (val y)]

theorem ample : Ample theta := by
  classical
  refine ⟨fun _ => NNReal.rpow_pos (one_pos.trans one_lt'), 1, fun R =>
    ⟨(Finset.Icc (-R : ℤ) R).image fun j y => (peak j y : Cl), Finset.forall_mem_image.2 fun j _ => isPeak j, fun y m => ?_⟩⟩
  rw [mem_region, abs_le] at m
  rw [maxNorm, Finset.sup_image]
  refine le_antisymm (Finset.sup_le fun j _ => (isPeak j).le y) (Finset.le_sup_of_le (b := ⌊val y⌋) ?_ (nnnorm_peak _ y).ge)
  exact Finset.mem_Icc.2 ⟨Int.le_floor.2 (mod_cast m.1), (Int.cast_le (R := ℝ)).1 (by simpa using (Int.floor_le (val y)).trans m.2)⟩

def polarisation : Polarisation Clˣ Period where
  ω := theta
  ample := ample
  factor k y := (tatePeriodUnit ^ (k.int ^ 2) * y ^ (-(2 * k.int)) : Clˣ)
  isFn _ := (isFn_iff.1 (isFn_monomial _ _)).1
  one := by simp
  mul a b y := by
    rw [← Units.val_mul]; congr 1
    simp only [smul_def, Period.int_mul, Period.int_inv]
    refine Additive.ofMul.injective ?_
    simp only [ofMul_mul, ofMul_zpow]; module
  keeps k y := by
    simp only [nnnorm_eq, theta, ← NNReal.rpow_add ell_ne, val_mul, val_zpow, val_nome_eq_one, val_smul, parabola_add, Period.int_inv]
    push_cast; ring_nf

end Torus
end SteinbergRankThree.Bundles
