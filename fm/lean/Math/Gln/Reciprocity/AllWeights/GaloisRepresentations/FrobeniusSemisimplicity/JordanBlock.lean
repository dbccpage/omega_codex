import Gln.Reciprocity.FontaineMazur.Local.Transport.Invariants
import Gln.Reciprocity.FontaineMazur.Local.Periods.Crystalline
import Gln.Reciprocity.FontaineMazur.Local.Transport.Shrinking

noncomputable section

open NumberField Real Filter MeasureTheory Function FontaineMazurTheory.Boxes FontaineMazurTheory.Fine FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Local.Transport

variable {B : Base} {r μ : ℕ}

structure JordanBlock {C : ℕ → Type} [∀ k, AddCommGroup (C k)] [∀ k, Module B.Adic (C k)] (Φ : ∀ k, Module.End B.Adic (C k)) (α : B.Adic)
    (m n c : ℕ) : Prop where
  big : ∀ k : ℕ, m * B.unit * k ≤ log (Nat.card (C k))
  small : ∀ k e : ℕ, e ≤ k → log (Nat.card (LinearMap.range (B.gen ^ e • (1 : Module.End B.Adic (C k))))) ≤ m * B.unit * (k - e)
  nil : ∀ k, (Φ k - α • 1) ^ (n + 2) = 0
  ne : ∀ k e : ℕ, e + c ≤ k → B.gen ^ e • (Φ k - α • 1) ^ (n + 1) ≠ 0

theorem exists_surjective_of_ker {R M A A' : Type} [Ring R] [AddCommGroup M] [AddCommGroup A] [AddCommGroup A'] [Module R M] [Module R A]
    [Module R A'] {f : M →ₗ[R] A} {g : M →ₗ[R] A'} (hf : Surjective f) (hg : Surjective g) (ker : ∀ x, f x = 0 → g x = 0) :
    ∃ h : A → A', Surjective h := by
  refine ⟨fun a => g (surjInv hf a), fun b => ?_⟩
  obtain ⟨x, rfl⟩ := hg b
  refine ⟨f x, ?_⟩
  have := ker (surjInv hf (f x) - x) (by rw [map_sub, surjInv_eq hf, sub_self])
  rwa [map_sub, sub_eq_zero] at this

theorem log_card_le_of_surjective {A A' : Type} [Finite A] {h : A → A'} (hh : Surjective h) :
    log (Nat.card A') ≤ log (Nat.card A) := by
  have le := Nat.card_le_card_of_surjective h hh
  rcases Nat.eq_zero_or_pos (Nat.card A') with e | pos
  · rw [e, Nat.cast_zero, log_zero]
    exact log_natCast_nonneg _
  · exact log_le_log (by exact_mod_cast pos) (by exact_mod_cast le)

variable (B) in
theorem gen_ne_zero_of_unit : B.gen ≠ 0 := fun e => by
  have h1 := log_card_res B 1
  have h2 := log_card_res B 2
  have eq : Nat.card (Res B 1) = Nat.card (Res B 2) :=
    Nat.card_congr (Ideal.quotEquivOfEq (by rw [e]; simp)).toEquiv
  rw [eq, h2] at h1
  have := B.unit_pos
  push_cast at h1
  linarith

variable (B r μ) in
def reduceConstants (k : ℕ) : Matrix (Fin μ) (Fin r) B.Adic →ₗ[B.Adic] Constants B r μ k where
  toFun x := x.map (Ideal.Quotient.mk (.span {B.gen ^ k}))
  map_add' x y := by ext i j; simp
  map_smul' c x := by ext i j; rfl

theorem reduceConstants_surjective (k : ℕ) : Surjective (reduceConstants B r μ k) := fun m => by
  choose x hx using fun i j => Ideal.Quotient.mk_surjective (m i j)
  exact ⟨Matrix.of x, Matrix.ext hx⟩

theorem reduceConstants_eq_zero (k : ℕ) (x : Matrix (Fin μ) (Fin r) B.Adic) :
    reduceConstants B r μ k x = 0 ↔ ∀ i j, B.gen ^ k ∣ x i j := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  rfl

theorem exists_last_pow {A : Type} [MonoidWithZero A] {N : A} (nil : IsNilpotent N) (ne : N ≠ 0) :
    ∃ n, N ^ (n + 1) ≠ 0 ∧ N ^ (n + 2) = 0 := by
  by_contra h
  have all (n : ℕ) : N ^ (n + 1) ≠ 0 := by
    induction n with
    | zero => simpa using ne
    | succ n ih => exact fun e => h ⟨n, ih, e⟩
  obtain ⟨n, hn⟩ := nil
  exact all n (by rw [pow_succ, hn, zero_mul])

theorem exists_jordanBlock_of_quotient [NeZero r] {C : ℕ → Type} [∀ k, AddCommGroup (C k)] [∀ k, Module B.Adic (C k)]
    {F : ∀ k, Module.End B.Adic (C k)} (p : ∀ k, Matrix (Fin μ) (Fin r) B.Adic →ₗ[B.Adic] C k) (surj : ∀ k, Surjective (p k))
    (ker : ∀ k x, p k x = 0 ↔ ∀ i j, B.gen ^ k ∣ x i j) {Φ : Matrix (Fin μ) (Fin μ) B.Adic}
    (comm : ∀ k x, F k (p k x) = p k (Φ * x)) {α : B.Adic} (nil : IsNilpotent (Φ - α • 1)) (ne : Φ - α • 1 ≠ 0) :
    ∃ n c, JordanBlock F α (μ * r) n c := by
  classical
  have pow (k n : ℕ) (x : Matrix (Fin μ) (Fin r) B.Adic) : ((F k - α • 1) ^ n) (p k x) = p k ((Φ - α • 1) ^ n * x) := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      have step : (F k - α • 1) (p k x) = p k ((Φ - α • 1) * x) := by
        simp [comm, Matrix.sub_mul]
      rw [pow_succ, Module.End.mul_apply, step, ih, pow_succ, Matrix.mul_assoc]
  obtain ⟨n, last, zero⟩ := exists_last_pow nil ne
  obtain ⟨i, j, hij⟩ : ∃ i j, ((Φ - α • 1) ^ (n + 1)) i j ≠ 0 := by
    by_contra h
    push Not at h
    exact last (Matrix.ext h)
  obtain ⟨T, -, -, hT⟩ := exists_order hij
  refine ⟨n, T + 1, fun k => ?_, fun k e le => ?_, fun k => ?_, fun k e le h => ?_⟩
  · obtain ⟨g, hg⟩ := exists_surjective_of_ker (reduceConstants_surjective k) (surj k)
      fun x h => (ker k x).2 ((reduceConstants_eq_zero k x).1 h)
    have : Finite (C k) := .of_surjective g hg
    obtain ⟨g', hg'⟩ := exists_surjective_of_ker (surj k) (reduceConstants_surjective k)
      fun x h => (reduceConstants_eq_zero k x).2 ((ker k x).1 h)
    have := log_card_le_of_surjective hg'
    rw [log_card_constants] at this
    push_cast
    exact this
  · obtain ⟨g, hg⟩ := exists_surjective_of_ker (reduceConstants_surjective (k - e))
      (g := (B.gen ^ e • (1 : Module.End B.Adic (C k))).rangeRestrict ∘ₗ p k)
      ((LinearMap.surjective_rangeRestrict _).comp (surj k)) fun x h => by
        refine Subtype.ext ?_
        change B.gen ^ e • p k x = 0
        rw [← map_smul, ker]
        intro a b
        have := mul_dvd_mul_left (B.gen ^ e) ((reduceConstants_eq_zero _ x).1 h a b)
        rwa [← pow_add, Nat.add_sub_cancel' le] at this
    have := log_card_le_of_surjective hg
    rw [log_card_constants, Nat.cast_sub le] at this
    push_cast
    exact this
  · refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := surj k y
    rw [pow, zero, Matrix.zero_mul, map_zero, LinearMap.zero_apply]
  · have := LinearMap.congr_fun h (p k (Matrix.of fun a _ => if a = j then 1 else 0))
    rw [LinearMap.smul_apply, pow, ← map_smul, LinearMap.zero_apply, ker] at this
    have dvd : B.gen ^ e * B.gen ^ (k - e) ∣ B.gen ^ e * ((Φ - α • 1) ^ (n + 1)) i j := by
      have := this i 0
      rw [Matrix.smul_apply, Matrix.mul_apply] at this
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      simpa using this
    have := hT _ ((mul_dvd_mul_iff_left (pow_ne_zero e (gen_ne_zero_of_unit B))).1 dvd)
    omega

def reduceLevel {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (a : R) : M →ₗ[R] QuotSMulTop a M := Submodule.mkQ _

theorem exists_jordanBlock_constants [NeZero r] {Φ : Matrix (Fin μ) (Fin μ) B.Adic} {α : B.Adic} (nil : IsNilpotent (Φ - α • 1))
    (ne : Φ - α • 1 ≠ 0) : ∃ n c, JordanBlock (C := Constants B r μ) (fun k => leftMulHom r k Φ) α (μ * r) n c := by
  exact exists_jordanBlock_of_quotient (reduceConstants B r μ) reduceConstants_surjective reduceConstants_eq_zero
    (fun k x => by
      change Φ.map (Ideal.Quotient.mk (.span {B.gen ^ k})) * x.map (Ideal.Quotient.mk (.span {B.gen ^ k})) =
        (Φ * x).map (Ideal.Quotient.mk (.span {B.gen ^ k}))
      rw [Matrix.map_mul]) nil ne

theorem exists_jordanBlock_level [NeZero r] {ℓ : ℕ} [Fact ℓ.Prime] {B : Character.AdicBase ℓ} {Φ : Matrix (Fin μ) (Fin μ) B.Adic} {α : B.Adic}
    (nil : IsNilpotent (Φ - α • 1)) (ne : Φ - α • 1 ≠ 0) : ∃ n c, JordanBlock (C := B.Level (Matrix (Fin μ) (Fin r) B.Adic))
      (fun k => QuotSMulTop.map (B.gen ^ k) (mulLeftLinearMap (Fin r) B.Adic Φ)) α (μ * r) n c := by
  refine exists_jordanBlock_of_quotient (B := B.toBase) (fun k => reduceLevel (B.gen ^ k))
    (fun k => Submodule.mkQ_surjective _) (fun k x => ?_) (fun k x => rfl) nil ne
  refine (Submodule.Quotient.mk_eq_zero _).trans ((Submodule.mem_smul_pointwise_iff_exists ..).trans ⟨?_, fun h => ?_⟩)
  · rintro ⟨y, -, rfl⟩ i j
    exact dvd_mul_right _ _
  · choose y hy using h
    exact ⟨Matrix.of y, trivial, Matrix.ext fun i j => (hy i j).symm⟩

end FontaineMazurTheory.Local.Transport
