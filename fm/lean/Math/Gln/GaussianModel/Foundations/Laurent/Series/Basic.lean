import Gln.GaussianModel.Foundations.Laurent.Series.FormalRank

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Filter Topology
open HahnSeries (single)

def Ser (F : Type) [OpField F] : Type := (Formal.preField F).Completion

namespace Ser
variable {F : Type} [OpField F] {γ ι : Type*} [MulAction Sym γ] {z : γ} {g : Sym}

instance : OpField (Ser F) := (Formal.preField F).instOpFieldCompletion

variable {X Y : Ser F} {P : LaurentSeries F} {x : F} {a b c : ℝ} {m n k : ℤ}

def of : LaurentSeries F →+* Ser F := (Formal.preField F).of

theorem rank_of (P : LaurentSeries F) : ‖of P‖ = Formal.rank P := (Formal.preField F).rank_of P
@[simp] theorem of_smul (g : Sym) (P : LaurentSeries F) : of (g • P) = g • of P := (Formal.preField F).of_smul g P

theorem denseRange_of : DenseRange (of (F := F)) := (Formal.preField F).denseRange_of

attribute [irreducible] of Ser

theorem of_injective : Injective (of (F := F)) := (injective_iff_map_eq_zero _).2 fun P e => by
  ext n
  have := Formal.rank_coeff_le (Formal.mem_order P) (lt_add_one n)
  grw [Formal.rk_le_rank] at this
  simpa [← rank_of, e] using this

def C : F →ₒ Ser F := ⟨of.comp HahnSeries.C, by simp [← of_smul], by simp [rank_of, Formal.rank_single]⟩

theorem C_def (x : F) : C x = of (single 0 x) := rfl

attribute [irreducible] C

def ofScalar : LaurentSeries (Scalar F) →+* Scalar (Ser F) :=
  (of.comp (Formal.map (algebraMap _ F))).codRestrict (lying (Ser F) ∅) fun s => Lies.of_fixed fun g => by
    rw [RingHom.comp_apply, ← of_smul]; congr 1; ext; simp

theorem algebraMap_ofScalar (s : LaurentSeries (Scalar F)) : algebraMap _ (Ser F) (ofScalar s) = of (Formal.map (algebraMap _ F) s) := rfl

variable (F) in
def t : Scalar (Ser F) := ofScalar (single 1 1)

@[simp] theorem t_ne_zero : t F ≠ 0 := by simp [t]
theorem t_zpow (n : ℤ) : t F ^ n = ofScalar (single n 1) := by rw [t, ← map_zpow₀, ← RatFunc.single_zpow]

attribute [irreducible] t ofScalar

theorem zpow_smul_of (n : ℤ) (P : LaurentSeries F) : t F ^ n • of P = of (single n 1 * P) := by
  rw [t_zpow, Algebra.smul_def, algebraMap_ofScalar]; simp

theorem of_single (n : ℤ) (x : F) : of (single n x) = t F ^ n • C x := by rw [C_def, zpow_smul_of, HahnSeries.single_mul_single]; simp

variable (F) in
def series : Subring (Ser F) := of.range

theorem dense_series : Dense (series F : Set (Ser F)) := denseRange_of

theorem exists_series (X : Ser F) {ε : ℝ} (p : 0 < ε) : ∃ Y ∈ series F, ‖X - Y‖ < ε := by
  simpa [dist_eq_norm] using dense_series.exists_dist_lt X p

variable (F) in
theorem exists_formal : ∃ r : Ser F →+ LaurentSeries F, (∀ P, r (of P) = P) ∧
    ∀ (s : LaurentSeries (Scalar F)) X, r (ofScalar s • X) = Formal.map (algebraMap _ F) s * r X := by
  have k {K A B : Type} [Field K] [Ring A] [Ring B] (f : K →+* A) (i : A →+* B) (h : Injective i) :
      ∃ r : B →+ A, (∀ x, r (i x) = x) ∧ ∀ s x, r (i (f s) * x) = f s * r x := by
    let _ := f.toModule; let _ := (i.comp f).toModule
    obtain ⟨r, e⟩ := LinearMap.exists_leftInverse_of_injective (K := K) ⟨⟨i, map_add i⟩, fun s => map_mul i (f s)⟩ (by rw [LinearMap.ker_eq_bot]; exact h)
    exact ⟨r, LinearMap.congr_fun e, r.map_smul⟩
  simpa only [Algebra.smul_def, algebraMap_ofScalar] using k (Formal.map (algebraMap (Scalar F) F)) of of_injective

def coeff (n : ℤ) : Ser F →+ F := (HahnSeries.coeff.addMonoidHom n).comp (exists_formal F).choose

@[simp] theorem coeff_of (n) (P : LaurentSeries F) : coeff n (of P) = P.coeff n := congrArg (·.coeff n) ((exists_formal F).choose_spec.1 P)

theorem coeff_single_smul (s : Scalar F) : coeff n (ofScalar (single m s) • X) = s • coeff (n - m) X := by
  simp [coeff, (exists_formal F).choose_spec.2, HahnSeries.coeff_single_mul, Algebra.smul_def s]

attribute [irreducible] coeff

@[simp] theorem coeff_zpow_smul : coeff n (t F ^ m • X) = coeff (n - m) X := by simp [t_zpow, coeff_single_smul]
@[simp] theorem coeff_pow_smul {m : ℕ} : coeff n (t F ^ m • X) = coeff (n - m) X := by rw [← zpow_natCast, coeff_zpow_smul]
@[simp] theorem coeff_t_smul : coeff n (t F • X) = coeff (n - 1) X := by rw [← coeff_zpow_smul, zpow_one]
@[simp] theorem coeff_inv_zpow_smul : coeff n ((t F ^ m)⁻¹ • X) = coeff (n + m) X := by rw [← zpow_neg, coeff_zpow_smul, sub_neg_eq_add]
@[simp] theorem coeff_inv_pow_smul {m : ℕ} : coeff n ((t F ^ m)⁻¹ • X) = coeff (n + m) X := by rw [← zpow_natCast, coeff_inv_zpow_smul]
@[simp] theorem coeff_inv_t_smul : coeff n ((t F)⁻¹ • X) = coeff (n + 1) X := by rw [← coeff_inv_zpow_smul, zpow_one]
@[simp] theorem coeff_C : coeff n (C x) = if n = 0 then x else 0 := by rw [C_def, coeff_of]; split_ifs <;> simp [*]
@[simp] theorem coeff_one : coeff n (1 : Ser F) = if n = 0 then 1 else 0 := by rw [← map_one C, coeff_C]

theorem ext (h : X ∈ series F) (k : Y ∈ series F) (e : ∀ n, coeff n X = coeff n Y) : X = Y := by
  obtain ⟨⟨P, rfl⟩, Q, rfl⟩ := And.intro h k; congr 1; ext n; simpa using e n

theorem coeff_smul (h : X ∈ series F) : coeff n (g • X) = g • coeff n X := by obtain ⟨P, rfl⟩ := h; rw [← of_smul, coeff_of]; simp

theorem coeff_C_mul (h : X ∈ series F) : coeff n (C x * X) = x * coeff n X := by
  obtain ⟨P, rfl⟩ := h; rw [C_def, ← map_mul, coeff_of, coeff_of, HahnSeries.coeff_single_zero_mul]

theorem coeff_mul_C (h : X ∈ series F) : coeff n (X * C x) = coeff n X * x := by
  obtain ⟨P, rfl⟩ := h; rw [C_def, ← map_mul, coeff_of, coeff_of, HahnSeries.coeff_mul_single_zero]

attribute [simp] coeff_smul coeff_C_mul coeff_mul_C

theorem lies_iff_coeff {S} (h : X ∈ series F) : Lies S X ↔ ∀ n, Lies S (coeff n X) := by
  obtain ⟨P, rfl⟩ := h
  simp only [coeff_of, ← Formal.lies_iff]; simp only [Lies, ← of_smul, of_injective.eq_iff]

theorem coeff_apart (h : X ∈ series F) (a : X ⫫ z) : coeff n X ⫫ z := a.of fun g e => by rw [← coeff_smul h, e]

theorem commute_of_coeff (h : X ∈ series F) (k : Y ∈ series F) (e : ∀ m n, Commute (coeff m X) (coeff n Y)) : Commute X Y := by
  obtain ⟨⟨P, rfl⟩, Q, rfl⟩ := And.intro h k; exact (Formal.commute (by simpa using e)).map of

def Val (a : ℝ) : AddSubgroup (Ser F) where
  carrier := {X | X ∈ series F ∧ ∀ n : ℤ, n < a → coeff n X = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual [add_mem]
  neg_mem' := by simp

theorem mem_val : X ∈ Val a ↔ X ∈ series F ∧ ∀ n : ℤ, n < a → coeff n X = 0 := .rfl

attribute [irreducible] Val

@[simp] theorem of_mem_series (P : LaurentSeries F) : of P ∈ series F := ⟨P, rfl⟩
theorem of_mem_val : of P ∈ Val a ↔ P ∈ Formal.V ⌈a⌉ := by simp [mem_val, Formal.mem_V, Int.lt_ceil]
@[simp] theorem val_ceil (a : ℝ) : Val (F := F) ⌈a⌉ = Val a := by ext; simp [mem_val, Int.lt_ceil]

protected theorem Val.series (h : X ∈ Val a) : X ∈ series F := (mem_val.1 h).1
theorem Val.coeff_eq_zero (h : X ∈ Val a) (l : n < a) : coeff n X = 0 := (mem_val.1 h).2 n l
theorem Val.coeff_eq (h : X - Y ∈ Val a) (l : n < a) : coeff n X = coeff n Y := by simpa [sub_eq_zero] using Val.coeff_eq_zero h l
theorem Val.mono (h : X ∈ Val a) (l : b ≤ a) : X ∈ Val b := mem_val.2 ⟨Val.series h, fun _ k => Val.coeff_eq_zero h (k.trans_le l)⟩
theorem val_antitone : Antitone (Val (F := F)) := fun _ _ l _ h => Val.mono h l
theorem exists_val (h : X ∈ series F) : ∃ n : ℤ, X ∈ Val n := by obtain ⟨P, rfl⟩ := h; exact ⟨P.order, by simp [of_mem_val, Formal.mem_order]⟩

theorem Val.succ_of_lt (h : X ∈ Val a) (l : n < a) : X ∈ Val (n + 1) := Val.mono (a := ⌈a⌉) (by simpa) (mod_cast Int.lt_ceil.2 l)

theorem Val.one_of_pos (h : X ∈ Val a) (l : 0 < a) : X ∈ Val 1 := by simpa using Val.succ_of_lt (n := 0) h (by simpa)

theorem mem_val_succ : X ∈ Val (n + 1) ↔ X ∈ Val n ∧ coeff n X = 0 := by simp only [mem_val]; norm_cast; grind
theorem mem_val_one : X ∈ Val 1 ↔ X ∈ Val 0 ∧ coeff 0 X = 0 := by simpa using mem_val_succ (X := X) (n := 0)

theorem eq_zero_of_val (h : ∀ n : ℕ, X ∈ Val n) : X = 0 :=
  ext (Val.series (h 0)) (zero_mem _) fun n => let ⟨m, l⟩ := exists_nat_gt (n : ℝ); by simpa using Val.coeff_eq_zero (h m) l

theorem eq_of_val (h : ∀ n : ℕ, X - Y ∈ Val n) : X = Y := sub_eq_zero.1 (eq_zero_of_val h)

theorem exists_order (h : X ∈ series F) (z : X ≠ 0) : ∃ n : ℤ, coeff n X ≠ 0 ∧ ∀ a, X ∈ Val a ↔ a ≤ n := by
  obtain ⟨P, rfl⟩ := h
  replace z : P ≠ 0 := by rintro rfl; simp at z
  exact ⟨P.order, by simpa, fun a => by rw [of_mem_val, ← Int.ceil_le, HahnSeries.le_order_iff_forall z]; rfl⟩

protected theorem Val.mul (h : X ∈ Val a) (k : Y ∈ Val b) : X * Y ∈ Val (a + b) := by
  obtain ⟨⟨P, rfl⟩, Q, rfl⟩ := And.intro (Val.series h) (Val.series k)
  rw [← map_mul]; rw [of_mem_val] at *; exact (Formal.filtered F).mul h k (Int.ceil_add_le ..)

theorem Val.mul_le (h : X ∈ Val a) (k : Y ∈ Val b) (l : c ≤ a + b := by linarith) : X * Y ∈ Val c := Val.mono (Val.mul h k) l
theorem Val.mul_left (h : X ∈ Val 0) (k : Y ∈ Val a) : X * Y ∈ Val a := Val.mul_le h k
theorem Val.mul_right (h : X ∈ Val a) (k : Y ∈ Val 0) : X * Y ∈ Val a := Val.mul_le h k
@[simp] protected theorem Val.C : C x ∈ Val 0 := by simpa [C_def, of_mem_val] using Formal.single_mem x
@[simp] protected theorem Val.one : (1 : Ser F) ∈ Val 0 := map_one (C (F := F)) ▸ Val.C
@[simp] theorem C_mem_series : C x ∈ series F := Val.series Val.C

protected theorem Val.pow {n : ℕ} (h : X ∈ Val a) : X ^ n ∈ Val (n * a) := by
  induction n with
  | zero => simp
  | succ n k => rw [pow_succ]; exact Val.mul_le k h (by push_cast; linarith)

theorem Val.zpow_smul (h : X ∈ Val a) : t F ^ n • X ∈ Val (a + n) := mem_val.2
  ⟨by obtain ⟨P, rfl⟩ := Val.series h; exact zpow_smul_of n P ▸ of_mem_series _, fun m l => by
    rw [coeff_zpow_smul, Val.coeff_eq_zero h (by push_cast; linarith)]⟩

theorem Val.copy (h : X ∈ Val a) : g • X ∈ Val a := mem_val.2
  ⟨by obtain ⟨P, rfl⟩ := Val.series h; exact of_smul g P ▸ of_mem_series _, fun m l => by simp [Val.series h, Val.coeff_eq_zero h l]⟩

theorem copy_mem_series (h : X ∈ series F) : g • X ∈ series F := let ⟨_, h⟩ := exists_val h; Val.series (Val.copy h)
@[simp] theorem copy_mem_val_iff : g • X ∈ Val a ↔ X ∈ Val a := ⟨fun h => by simpa using Val.copy (g := g⁻¹) h, Val.copy⟩
@[simp] theorem copy_mem_series_iff : g • X ∈ series F ↔ X ∈ series F := ⟨fun h => by simpa using copy_mem_series (g := g⁻¹) h, copy_mem_series⟩

theorem Val.add_min (h : X ∈ Val a) (k : Y ∈ Val b) : X + Y ∈ Val (min a b) := add_mem (Val.mono h (min_le_left ..)) (Val.mono k (min_le_right ..))
theorem Val.sub_min (h : X ∈ Val a) (k : Y ∈ Val b) : X - Y ∈ Val (min a b) := sub_mem (Val.mono h (min_le_left ..)) (Val.mono k (min_le_right ..))

syntax "val_bound" : tactic
macro_rules | `(tactic| val_bound) => `(tactic| with_reducible first
  | assumption | exact Val.one | exact Val.C | (apply Val.mul; val_bound; val_bound) | (apply Val.add_min; val_bound; val_bound)
  | (apply Val.sub_min; val_bound; val_bound) | (apply AddSubgroup.neg_mem; val_bound) | (apply Val.pow; val_bound)
  | (apply Val.zpow_smul; val_bound) | (apply Val.copy; val_bound) | (apply AddSubgroup.sum_mem; intro _ _; val_bound)
  | (focus (apply_assumption -exfalso -symm; done)))

macro "val" : tactic => `(tactic| focus (apply Val.mono; val_bound; first | linarith | ((try simp) <;> first | linarith | grind)))

syntax "is_series" : tactic
macro_rules | `(tactic| is_series) => `(tactic| with_reducible first
  | assumption | (apply Val.series; val_bound) | exact zero_mem _ | exact of_mem_series _ | (apply Subring.mul_mem <;> is_series)
  | (apply Subring.add_mem <;> is_series) | (apply Subring.sub_mem <;> is_series) | (apply Subring.neg_mem; is_series)
  | (apply Subring.pow_mem; is_series) | (apply copy_mem_series; is_series) | (apply Subring.sum_mem; intro _ _; is_series)
  | (focus (apply_assumption -exfalso -symm; done)))

macro_rules | `(tactic| apart_step) => `(tactic| ((with_reducible apply coeff_apart); is_series))

theorem coeff_mul (h : X ∈ Val m) (j : Y ∈ Val n) (k) : coeff k (X * Y) = ∑ i ∈ .Icc m (k - n), coeff i X * coeff (k - i) Y := by
  obtain ⟨⟨P, rfl⟩, Q, rfl⟩ := And.intro (Val.series h) (Val.series j)
  simp only [← map_mul, coeff_of, of_mem_val, Int.ceil_intCast] at *; exact Formal.coeff_mul h j k

theorem coeff_lead (h : X ∈ Val m) (k : Y ∈ Val n) : coeff (m + n) (X * Y) = coeff m X * coeff n Y := by simp [coeff_mul h k]
theorem coeff_zero_mul (h : X ∈ Val 0) (k : Y ∈ Val 0) : coeff 0 (X * Y) = coeff 0 X * coeff 0 Y := coeff_lead (m := 0) (n := 0) (by simpa) (by simpa)
theorem Val.sub_C (h : X ∈ Val 0) : X - C (coeff 0 X) ∈ Val 1 := mem_val_one.2 ⟨by val, by simp⟩

theorem Val.sub_sum (h : X ∈ Val m) (n : ℤ) : X - ∑ i ∈ .Ico m n, t F ^ i • C (coeff i X) ∈ Val n := mem_val.2 ⟨by is_series, fun k l => by
  have := Val.coeff_eq_zero (n := k) h
  simp [sub_eq_zero] at l this ⊢; grind⟩

def mk (m : ℤ) (f : ℤ → F) : Ser F := of (.ofSuppBddBelow (fun n => if m ≤ n then f n else 0) ⟨m, fun n => by simp +contextual⟩)

@[simp] theorem coeff_mk {f : ℤ → F} : coeff n (mk m f) = if m ≤ n then f n else 0 := coeff_of ..
@[simp] theorem mk_mem_series {f : ℤ → F} : mk m f ∈ series F := of_mem_series _
@[simp] theorem mk_mem_val {f : ℤ → F} : mk m f ∈ Val m := mem_val.2 ⟨mk_mem_series, by simp; grind⟩
@[simp] theorem smul_mk {f : ℤ → F} : g • mk m f = mk m (g • f) := ext (by simp) (by simp) (by simp)
theorem mk_apart {f : ℤ → F} (h : f ⫫ z) : mk m f ⫫ z := h.of (by simp +contextual)
theorem exists_coeff_eq {f : ℤ → F} (h : ∀ n : ℤ, n < a → f n = 0) : ∃ X ∈ Val a, ∀ n, coeff n X = f n :=
  ⟨mk ⌈a⌉ f, val_ceil (F := F) a ▸ mk_mem_val, by simp +contextual [Int.lt_ceil, h]⟩

variable (F) in
def integral : Subring (Ser F) := { Val 0 with one_mem' := Val.one, mul_mem' := Val.mul_left }

@[simp] theorem mem_integral : X ∈ integral F ↔ X ∈ Val 0 := .rfl

def residue : integral F →+* F := ⟨⟨⟨fun X => coeff 0 X.1, by simp⟩, fun X Y => coeff_zero_mul X.2 Y.2⟩, by simp, by simp⟩

@[simp] theorem residue_apply (X : integral F) : residue X = coeff 0 X.1 := rfl

theorem exists_inverse (h : X - 1 ∈ Val 1) : ∃ Y ∈ Val 0, Y * X = 1 ∧ X * Y = 1 := by
  obtain ⟨P, e⟩ := Val.series h
  obtain ⟨Q, m, l, r⟩ := (Formal.filtered F).inv (x := P) (by simpa [← e, of_mem_val] using h)
  exact ⟨of Q, by simpa [of_mem_val], by simpa [e] using congrArg of l, by simpa [e] using congrArg of r⟩

theorem Val.exists_inverse (h : X ∈ Val 0) (u : IsUnit (coeff 0 X)) : ∃ Y ∈ Val 0, Y * X = 1 ∧ X * Y = 1 := by
  obtain ⟨y, r, l⟩ := isUnit_iff_exists.1 u
  obtain ⟨Y, m, p, q⟩ := Ser.exists_inverse (X := C y * X) (mem_val_one.2 ⟨by val, by simp [Val.series h, l]⟩)
  replace r := congrArg C r
  rw [map_mul, map_one] at r
  exact ⟨Y * C y, by val, by rw [mul_assoc, p], by linear_combination (norm := noncomm_ring) C (coeff 0 X) * q * C y + r * (1 - X * Y * C y)⟩

variable (F) in
@[reducible] def filtered : Filtered (Ser F) where
  V n := Val n
  one := by simp
  mul' h k l := Val.mul_le h k (mod_cast l)
  inv h := by simpa using exists_inverse (by simpa using h)

end Ser
end GaussianFoundations.Laurent
