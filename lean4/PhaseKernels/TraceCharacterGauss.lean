import PhaseKernels.PrimeGaussSignLaw
import PhaseKernels.RootOrderAllModuli

/-!
# Odd Prime-Power Trace Character, Uniform Trace Fibers, and Gauss Laws (`DER-11517` / `OWE-3847`)

Establishes on core Lean 4.33.0 terms (`S0_lean_core_host`, zero proof placeholders,
zero choice):
1. Scalar bridge on `FinField q` (`FinField.toScalars`, `FinField.pow`, `FinField.natMul`),
   domain integrity (`finField_noZeroDivisors`), and unconditional multiplicative periodicity
   `x^q = x` (`finField_pow_card_eq_self`).
2. Commutative binomial expansion (`add_pow_binom`), prime-characteristic Freshman's Dream
   (`char_p_add_pow`, `frob_add`), and absolute trace `absTrace F p k x = ∑_{j<k} x^(p^j)`
   additivity (`absTrace_add`) and Frobenius invariance `(absTrace F p k x)^p = absTrace F p k x`
   when `q = p^k` (`absTrace_frob_eq_self`).
3. Constructive `𝔽_p`-linear trace `LinearTrace F p`, surjectivity (`trace_surjective`),
   translation-bijection fiber uniformity (`trace_fiber_eq_ker_length`), exact partition law
   `p * |ker(tr)| = q` (`trace_ker_mul_prime_eq_card`), and uniform `p^(k-1)` fiber size
   when `q = p^k` (`trace_fiber_uniform_prime_pow`).
4. Canonical trace additive character `traceStarAddChar` (`ψ(x) = z^(Tr x)`), instantiated
   linear character sum dichotomy (`trace_linear_char_sum_dichotomy`), odd prime-power
   quadratic Gauss sum norm `|G(a, b)|² = q` for `a ≠ 0` (`trace_quad_gauss_norm_sq`), and
   combined prime Gauss sum norm and sign law (`prime_gauss_sum_norm_and_sq`), discharging
   all four clauses of `OWE-3847`.
5. Inhabited characteristic-zero fixtures `GF(9) → ℤ[ω]` (fiber size `3`) and `GF(27) → ℤ[ω]`
   (`X³ + 2X + 1`, fiber size `9`), plus `zero_trace_countermodel` obstructing linear-character
   vanishing and uniform `p^(k-1)` fibers when the nontriviality witness term is dropped.
-/

namespace PhaseKernels.FiniteFieldGaussNorm.FinField

/-- Scalar ring projection on `FinField q` reusing `MassKeeping.Scalars`. -/
def toScalars {q : Nat} (F : FinField q) : MassKeeping.Scalars (Fin q) where
  zero := F.zero
  one := F.one
  add := F.add
  mul := F.mul
  neg := F.neg
  add_assoc := F.add_assoc
  add_comm := F.add_comm
  add_zero := F.add_zero
  add_neg := F.add_neg
  mul_assoc := F.mul_assoc
  mul_comm := F.mul_comm
  mul_one := F.mul_one
  mul_add := F.mul_add

/-- Monoid power `x^n` in `FinField q`. -/
def pow {q : Nat} (F : FinField q) (x : Fin q) (n : Nat) : Fin q :=
  MassKeeping.pow F.toScalars x n

/-- Canonical natural-number multiple `n · 1_F` in `FinField q`. -/
def natMul {q : Nat} (F : FinField q) (n : Nat) : Fin q :=
  PhaseKernels.FiniteFieldGaussNorm.natMul F.toScalars n

end PhaseKernels.FiniteFieldGaussNorm.FinField

namespace PhaseKernels.TraceCharacterGauss

open MassKeeping
open PhaseKernels.FiniteFieldGaussNorm
open PhaseKernels.PrimeGaussSignLaw
open PhaseKernels.RootOrderAllModuli

abbrev FinField.toScalars {q : Nat} (F : FinField q) : Scalars (Fin q) :=
  PhaseKernels.FiniteFieldGaussNorm.FinField.toScalars F

abbrev FinField.pow {q : Nat} (F : FinField q) (x : Fin q) (n : Nat) : Fin q :=
  PhaseKernels.FiniteFieldGaussNorm.FinField.pow F x n

abbrev FinField.natMul {q : Nat} (F : FinField q) (n : Nat) : Fin q :=
  PhaseKernels.FiniteFieldGaussNorm.FinField.natMul F n

/-! ## Section 1: `FinField` domain property, unit product, and `x^q = x` -/

theorem finField_noZeroDivisors {q : Nat} (F : FinField q) : NoZeroDivisors F.toScalars := by
  intro a b hab
  if ha : a = F.zero then
    exact Or.inl ha
  else if hb : b = F.zero then
    exact Or.inr hb
  else
    exact False.elim (F.mul_ne_zero ha hb hab)

theorem finField_card_pos {q : Nat} (F : FinField q) : 0 < q :=
  Nat.zero_lt_of_lt F.zero.isLt

def prodList {RK : Type} (K : Scalars RK) : List RK → RK
  | [] => K.one
  | x :: xs => K.mul x (prodList K xs)

theorem prodList_perm {RK : Type} (K : Scalars RK) :
    ∀ {l₁ l₂ : List RK}, List.Perm l₁ l₂ → prodList K l₁ = prodList K l₂ := by
  intro l₁ l₂ hp
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [prodList, ih]
  | swap x y l =>
    simp only [prodList]
    rw [← K.mul_assoc, K.mul_comm y x, K.mul_assoc]
  | trans _ _ ih₁ ih₂ => exact Eq.trans ih₁ ih₂

theorem prodList_map_mul {α RK : Type} (K : Scalars RK) (c : RK) (f : α → RK) :
    ∀ (l : List α),
      prodList K (l.map (fun x => K.mul c (f x))) =
        K.mul (pow K c l.length) (prodList K (l.map f))
  | [] => by
    simp only [List.map, List.length, prodList, pow]
    exact (one_mul K K.one).symm
  | x :: xs => by
    simp only [List.map, List.length, prodList, prodList_map_mul K c f xs, pow]
    have : Std.Associative K.mul := ⟨K.mul_assoc⟩
    have : Std.Commutative K.mul := ⟨K.mul_comm⟩
    ac_rfl

def unitsFieldList {q : Nat} (F : FinField q) : List (Fin q) :=
  (List.finRange q).filter (fun x => decide (x ≠ F.zero))

theorem mem_unitsFieldList {q : Nat} (F : FinField q) (x : Fin q) :
    x ∈ unitsFieldList F ↔ x ≠ F.zero := by
  simp [unitsFieldList, List.mem_finRange]

theorem unitsFieldList_nodup {q : Nat} (F : FinField q) : (unitsFieldList F).Nodup :=
  (List.nodup_finRange q).filter _

theorem unitsFieldList_length {q : Nat} (F : FinField q) :
    (unitsFieldList F).length = q - 1 := by
  have hperm : List.Perm (F.zero :: unitsFieldList F) (List.finRange q) := by
    apply perm_of_nodup_mem
    · refine List.nodup_cons.mpr ⟨?_, unitsFieldList_nodup F⟩
      intro hmem
      exact (mem_unitsFieldList F F.zero).mp hmem rfl
    · exact List.nodup_finRange q
    · intro x
      constructor
      · intro _; exact List.mem_finRange x
      · intro _
        if hx : x = F.zero then
          exact List.mem_cons.mpr (Or.inl hx)
        else
          exact List.mem_cons.mpr (Or.inr ((mem_unitsFieldList F x).mpr hx))
  have hlen := hperm.length_eq
  have hq : 0 < q := finField_card_pos F
  simp only [List.length_cons, List.length_finRange] at hlen
  omega

theorem prodList_ne_zero_of_all_ne_zero {q : Nat} (F : FinField q) :
    ∀ {l : List (Fin q)}, (∀ x, x ∈ l → x ≠ F.zero) → prodList F.toScalars l ≠ F.zero
  | [], _ => F.one_ne_zero
  | x :: xs, hall =>
    F.mul_ne_zero
      (hall x (List.mem_cons.mpr (Or.inl rfl)))
      (@prodList_ne_zero_of_all_ne_zero q F xs (fun y hy => hall y (List.mem_cons.mpr (Or.inr hy))))

theorem finField_pow_sub_one_eq_one {q : Nat} (F : FinField q) {a : Fin q}
    (ha : a ≠ F.zero) : F.pow a (q - 1) = F.one := by
  let mulA : Fin q → Fin q := fun x => F.mul a x
  have hinj : ∀ x y, mulA x = mulA y → x = y := by
    intro x y hxy
    have h1 := congrArg (F.mul (F.inv a)) hxy
    dsimp only [mulA] at h1
    rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm (F.inv a) a,
        F.mul_inv_cancel a ha, F.one_mul, F.one_mul] at h1
    exact h1
  have hinv_ne : F.inv a ≠ F.zero := by
    intro h0
    have h1 := F.mul_inv_cancel a ha
    rw [h0, F.mul_zero] at h1
    exact F.one_ne_zero h1.symm
  have hperm : List.Perm ((unitsFieldList F).map mulA) (unitsFieldList F) := by
    apply perm_of_nodup_mem
    · exact nodup_map_of_inj hinj (unitsFieldList_nodup F)
    · exact unitsFieldList_nodup F
    · intro y
      constructor
      · intro hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact (mem_unitsFieldList F _).mpr (F.mul_ne_zero ha ((mem_unitsFieldList F x).mp hx))
      · intro hy
        have hy0 : y ≠ F.zero := (mem_unitsFieldList F y).mp hy
        refine List.mem_map.mpr ⟨F.mul (F.inv a) y, ?_, ?_⟩
        · exact (mem_unitsFieldList F _).mpr (F.mul_ne_zero hinv_ne hy0)
        · dsimp only [mulA]
          rw [← F.mul_assoc, F.mul_inv_cancel a ha, F.one_mul]
  have hprod := prodList_perm F.toScalars hperm
  have hscale :
      prodList F.toScalars ((unitsFieldList F).map mulA) =
        F.mul (F.pow a (unitsFieldList F).length) (prodList F.toScalars (unitsFieldList F)) := by
    have hid : (unitsFieldList F).map (fun x => x) = unitsFieldList F := List.map_id _
    have h := prodList_map_mul F.toScalars a (fun x => x) (unitsFieldList F)
    rw [hid] at h
    exact h
  rw [hscale, unitsFieldList_length F] at hprod
  let U := prodList F.toScalars (unitsFieldList F)
  have hU : U ≠ F.zero :=
    prodList_ne_zero_of_all_ne_zero F (fun x hx => (mem_unitsFieldList F x).mp hx)
  have hcancel := congrArg (fun t => F.mul t (F.inv U)) hprod
  change F.mul (F.mul (F.pow a (q - 1)) U) (F.inv U) = F.mul U (F.inv U) at hcancel
  rw [F.mul_assoc, F.mul_inv_cancel U hU, F.mul_one] at hcancel
  exact hcancel

/-- Unconditional finite-field power identity: `x^q = x` for every `x` in `FinField q`. -/
theorem finField_pow_card_eq_self {q : Nat} (F : FinField q) (x : Fin q) :
    F.pow x q = x := by
  have hq : 1 ≤ q := finField_card_pos F
  have hsplit : q = (q - 1) + 1 := (Nat.sub_add_cancel hq).symm
  if hx : x = F.zero then
    subst hx
    unfold PhaseKernels.FiniteFieldGaussNorm.FinField.pow
    conv => lhs; arg 3; rw [hsplit]
    unfold MassKeeping.pow
    exact F.mul_zero _
  else
    unfold PhaseKernels.FiniteFieldGaussNorm.FinField.pow
    conv => lhs; arg 3; rw [hsplit]
    change F.mul (F.pow x (q - 1)) x = x
    rw [finField_pow_sub_one_eq_one F hx, F.one_mul]

/-! ## Section 2: Binomial theorem, Freshman's Dream, and absolute trace -/

theorem sumTo_congr_lt {RK : Type} (K : Scalars RK) {f g : Nat → RK} :
    ∀ {m : Nat}, (∀ k, k < m → f k = g k) → sumTo K f m = sumTo K g m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [sumTo, sumTo_congr_lt K (fun k hk => h k (Nat.lt_succ_of_lt hk)),
      h m (Nat.lt_succ_self m)]

theorem sumTo_peel_zero {RK : Type} (K : Scalars RK) (g : Nat → RK) :
    ∀ (m : Nat), sumTo K g (m + 1) = K.add (g 0) (sumTo K (fun k => g (k + 1)) m)
  | 0 => by simp only [sumTo, MassKeeping.zero_add, K.add_zero]
  | m + 1 => by
    conv => lhs; unfold sumTo
    rw [sumTo_peel_zero K g m, K.add_assoc]
    rfl

theorem mul_sumTo_right {RK : Type} (K : Scalars RK) (f : Nat → RK) (c : RK) (m : Nat) :
    K.mul (sumTo K f m) c = sumTo K (fun k => K.mul (f k) c) m := by
  rw [K.mul_comm, mul_sum K c f m]
  exact sumTo_congr_lt K (fun k _ => K.mul_comm c (f k))

theorem mul_natMulK_right {RK : Type} (K : Scalars RK) (x y : RK) :
    ∀ (c : Nat), K.mul (natMulK K c x) y = natMulK K c (K.mul x y)
  | 0 => zero_mul K y
  | c + 1 => by
    simp only [natMulK_succ, add_mul K, mul_natMulK_right K x y c]

/-- Binomial theorem in any commutative ring `K : Scalars RK`. -/
theorem add_pow_binom {RK : Type} (K : Scalars RK) (a b : RK) (n : Nat) :
    pow K (K.add a b) n =
      sumTo K (fun k => natMulK K (choose n k) (K.mul (pow K a k) (pow K b (n - k)))) (n + 1) := by
  induction n with
  | zero =>
    simp only [pow, sumTo, choose, Nat.sub_self, natMulK_one, K.mul_one, MassKeeping.zero_add]
  | succ n ih =>
    have : Std.Associative K.add := ⟨K.add_assoc⟩
    have : Std.Commutative K.add := ⟨K.add_comm⟩
    have : Std.Associative K.mul := ⟨K.mul_assoc⟩
    have : Std.Commutative K.mul := ⟨K.mul_comm⟩
    change K.mul (pow K (K.add a b) n) (K.add a b) = _
    rw [K.mul_add, ih, mul_sumTo_right, mul_sumTo_right]
    have ha_rw :
        sumTo K (fun k => K.mul (natMulK K (choose n k) (K.mul (pow K a k) (pow K b (n - k)))) a) (n + 1) =
        sumTo K (fun k => natMulK K (choose n k) (K.mul (pow K a (k + 1)) (pow K b (n - k)))) (n + 1) := by
      apply sumTo_congr_lt K
      intro k _
      rw [mul_natMulK_right]
      congr 1
      change K.mul (K.mul (pow K a k) (pow K b (n - k))) a =
        K.mul (K.mul (pow K a k) a) (pow K b (n - k))
      ac_rfl
    have hb_rw :
        sumTo K (fun k => K.mul (natMulK K (choose n k) (K.mul (pow K a k) (pow K b (n - k)))) b) (n + 1) =
        sumTo K (fun k => natMulK K (choose n k) (K.mul (pow K a k) (pow K b (n + 1 - k)))) (n + 1) := by
      apply sumTo_congr_lt K
      intro k hk
      rw [mul_natMulK_right]
      congr 1
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub]
      change K.mul (K.mul (pow K a k) (pow K b (n - k))) b =
        K.mul (pow K a k) (K.mul (pow K b (n - k)) b)
      ac_rfl
    rw [ha_rw, hb_rw]
    -- Peel last term k = n from the `a`-sum and first term k = 0 from the `b`-sum
    have hpeel_a :
        sumTo K (fun k => natMulK K (choose n k) (K.mul (pow K a (k + 1)) (pow K b (n - k)))) (n + 1) =
        K.add
          (sumTo K (fun k => natMulK K (choose n k) (K.mul (pow K a (k + 1)) (pow K b (n - k)))) n)
          (natMulK K (choose (n + 1) (n + 1)) (K.mul (pow K a (n + 1)) (pow K b 0))) := by
      simp only [sumTo, choose_self, Nat.sub_self]
    have hpeel_b :
        sumTo K (fun k => natMulK K (choose n k) (K.mul (pow K a k) (pow K b (n + 1 - k)))) (n + 1) =
        K.add
          (natMulK K (choose (n + 1) 0) (K.mul (pow K a 0) (pow K b (n + 1 - 0))))
          (sumTo K (fun k => natMulK K (choose n (k + 1)) (K.mul (pow K a (k + 1)) (pow K b (n - k)))) n) := by
      rw [sumTo_peel_zero K]
      simp only [choose_zero_right, Nat.add_sub_add_right]
    rw [hpeel_a, hpeel_b]
    -- Expand RHS by peeling k = 0 and then k = n + 1 (i.e. k = n of shifted sum)
    rw [sumTo_peel_zero K _ (n + 1)]
    have hrhs_tail :
        sumTo K (fun k => natMulK K (choose (n + 1) (k + 1))
          (K.mul (pow K a (k + 1)) (pow K b (n + 1 - (k + 1))))) (n + 1) =
        K.add
          (sumTo K (fun k => natMulK K (choose (n + 1) (k + 1))
            (K.mul (pow K a (k + 1)) (pow K b (n - k)))) n)
          (natMulK K (choose (n + 1) (n + 1)) (K.mul (pow K a (n + 1)) (pow K b 0))) := by
      simp only [Nat.add_sub_add_right, sumTo, Nat.sub_self]
    rw [hrhs_tail]
    have hmid :
        K.add
          (sumTo K (fun k => natMulK K (choose n k) (K.mul (pow K a (k + 1)) (pow K b (n - k)))) n)
          (sumTo K (fun k => natMulK K (choose n (k + 1)) (K.mul (pow K a (k + 1)) (pow K b (n - k)))) n) =
        sumTo K (fun k => natMulK K (choose (n + 1) (k + 1))
          (K.mul (pow K a (k + 1)) (pow K b (n - k)))) n := by
      rw [← sumTo_add K n]
      apply sumTo_congr_lt K
      intro k _
      have hch : choose n k + choose n (k + 1) = choose (n + 1) (k + 1) := rfl
      rw [← natMulK_add_nat K, hch]
    -- Rearrange `(midA + top) + (bot + midB) = bot + ((midA + midB) + top)`
    calc
      K.add
        (K.add
          (sumTo K (fun k => natMulK K (choose n k) (K.mul (pow K a (k + 1)) (pow K b (n - k)))) n)
          (natMulK K (choose (n + 1) (n + 1)) (K.mul (pow K a (n + 1)) (pow K b 0))))
        (K.add
          (natMulK K (choose (n + 1) 0) (K.mul (pow K a 0) (pow K b (n + 1 - 0))))
          (sumTo K (fun k => natMulK K (choose n (k + 1)) (K.mul (pow K a (k + 1)) (pow K b (n - k)))) n))
      _ = K.add
            (natMulK K (choose (n + 1) 0) (K.mul (pow K a 0) (pow K b (n + 1 - 0))))
            (K.add
              (K.add
                (sumTo K (fun k => natMulK K (choose n k) (K.mul (pow K a (k + 1)) (pow K b (n - k)))) n)
                (sumTo K (fun k => natMulK K (choose n (k + 1)) (K.mul (pow K a (k + 1)) (pow K b (n - k)))) n))
              (natMulK K (choose (n + 1) (n + 1)) (K.mul (pow K a (n + 1)) (pow K b 0)))) := by ac_rfl
      _ = _ := by rw [hmid]

/-- Freshman's Dream `(a + b)^p = a^p + b^p` in prime characteristic `p`. -/
theorem char_p_add_pow {RK : Type} (K : Scalars RK) {p : Nat} (hp : 0 < p)
    (hchar : PhaseKernels.FiniteFieldGaussNorm.natMul K p = K.zero)
    (heuclid : ∀ u v : Nat, p ∣ u * v → p ∣ u ∨ p ∣ v) (a b : RK) :
    pow K (K.add a b) p = K.add (pow K a p) (pow K b p) := by
  have hcharK : natMulK K p K.one = K.zero := by
    unfold natMulK
    rw [← natMul_eq_sumTo K p]
    exact hchar
  rw [add_pow_binom K a b p]
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  -- Peel last term k = m + 1, then peel first term k = 0
  unfold sumTo
  rw [sumTo_peel_zero K _ m]
  have hint_zero :
      sumTo K (fun k => natMulK K (choose (m + 1) (k + 1))
        (K.mul (pow K a (k + 1)) (pow K b (m + 1 - (k + 1))))) m = K.zero := by
    rw [← sum_zero K m]
    apply sumTo_congr_lt K
    intro k hk
    exact natMulK_dvd_zero K hcharK (prime_dvd_choose_p heuclid (by omega) (by omega)) _
  rw [hint_zero, K.add_zero]
  simp only [choose_zero_right, choose_self, Nat.sub_zero, Nat.sub_self,
    natMulK_one, pow, one_mul K, K.mul_one]
  exact K.add_comm (pow K b (m + 1)) (pow K a (m + 1))

theorem euclid_nat_of_int {p : Nat} (_hp : 0 < p)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v) :
    ∀ u v : Nat, p ∣ u * v → p ∣ u ∨ p ∣ v := by
  intro u v hdvd
  rcases hdvd with ⟨k, hk⟩
  have hint : (p : Int) ∣ (u : Int) * (v : Int) :=
    ⟨(k : Int), by exact_mod_cast hk⟩
  rcases euclid (u : Int) (v : Int) hint with hu | hv
  · exact Or.inl (Int.ofNat_dvd.mp hu)
  · exact Or.inr (Int.ofNat_dvd.mp hv)

/-- Frobenius additivity `(x + y)^p = x^p + y^p` on `FinField q` of prime characteristic `p`. -/
theorem frob_add {q p : Nat} (F : FinField q) (hp : 0 < p)
    (hchar : F.natMul p = F.zero)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (x y : Fin q) :
    F.pow (F.add x y) p = F.add (F.pow x p) (F.pow y p) :=
  char_p_add_pow F.toScalars hp hchar (euclid_nat_of_int hp euclid) x y

theorem frob_iter_add {q p : Nat} (F : FinField q) (hp : 0 < p)
    (hchar : F.natMul p = F.zero)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (j : Nat) (x y : Fin q) :
    F.pow (F.add x y) (p ^ j) = F.add (F.pow x (p ^ j)) (F.pow y (p ^ j)) := by
  induction j with
  | zero =>
    simp only [Nat.pow_zero, PhaseKernels.FiniteFieldGaussNorm.FinField.pow, pow, one_mul F.toScalars]
  | succ j ih =>
    rw [Nat.pow_succ]
    unfold PhaseKernels.FiniteFieldGaussNorm.FinField.pow at *
    rw [pow_mul F.toScalars, pow_mul F.toScalars, pow_mul F.toScalars, ih]
    exact frob_add F hp hchar euclid _ _

theorem frob_zero {q p : Nat} (F : FinField q) (hp : 0 < p) :
    F.pow F.zero p = F.zero := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  unfold PhaseKernels.FiniteFieldGaussNorm.FinField.pow pow
  exact F.mul_zero _

theorem frob_sumTo {q p : Nat} (F : FinField q) (hp : 0 < p)
    (hchar : F.natMul p = F.zero)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (g : Nat → Fin q) :
    ∀ (k : Nat),
      F.pow (sumTo F.toScalars g k) p = sumTo F.toScalars (fun j => F.pow (g j) p) k
  | 0 => frob_zero F hp
  | k + 1 => by
    change F.pow (F.add (sumTo F.toScalars g k) (g k)) p =
      F.add (sumTo F.toScalars (fun j => F.pow (g j) p) k) (F.pow (g k) p)
    rw [frob_add F hp hchar euclid, frob_sumTo F hp hchar euclid g k]

/-- Absolute trace `absTrace F p k x = ∑_{j=0}^{k-1} x^(p^j)` on `FinField q`. -/
def absTrace {q : Nat} (F : FinField q) (p k : Nat) (x : Fin q) : Fin q :=
  sumTo F.toScalars (fun j => F.pow x (p ^ j)) k

/-- Additivity of `absTrace` in prime characteristic `p`. -/
theorem absTrace_add {q p : Nat} (F : FinField q) (hp : 0 < p)
    (hchar : F.natMul p = F.zero)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (k : Nat) (x y : Fin q) :
    absTrace F p k (F.add x y) = F.add (absTrace F p k x) (absTrace F p k y) := by
  unfold absTrace
  rw [sumTo_congr_lt F.toScalars (fun j _ => frob_iter_add F hp hchar euclid j x y)]
  exact sum_add F.toScalars (fun j => F.pow x (p ^ j)) (fun j => F.pow y (p ^ j)) k

/-- `𝔽_p`-invariance `(absTrace F p k x)^p = absTrace F p k x` when `q = p^k`. -/
theorem absTrace_frob_eq_self {q p k : Nat} (F : FinField q) (hp : 0 < p)
    (hchar : F.natMul p = F.zero)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (hq : q = p ^ k) (x : Fin q) :
    F.pow (absTrace F p k x) p = absTrace F p k x := by
  unfold absTrace
  rw [frob_sumTo F hp hchar euclid]
  have hshift :
      (fun j => F.pow (F.pow x (p ^ j)) p) = (fun j => F.pow x (p ^ (j + 1))) := by
    funext j
    unfold PhaseKernels.FiniteFieldGaussNorm.FinField.pow
    rw [← pow_mul F.toScalars, ← Nat.pow_succ]
  rw [hshift]
  apply periodic_shift F.toScalars (fun j => F.pow x (p ^ j)) k
  rw [← hq, finField_pow_card_eq_self F x]
  simp only [Nat.pow_zero, PhaseKernels.FiniteFieldGaussNorm.FinField.pow, pow, one_mul F.toScalars]

/-! ## Section 3: Constructive `LinearTrace` and uniform `p^(k-1)` trace fibers -/

/-- Constructive `𝔽_p`-linear surjective trace structure on `FinField q`. -/
structure LinearTrace {q : Nat} (F : FinField q) (p : Nat) where
  hp : 0 < p
  tr : Fin q → Fin p
  map_zero : (tr F.zero).val = 0
  map_add : ∀ x y, (tr (F.add x y)).val = ((tr x).val + (tr y).val) % p
  nontrivial_witness : Fin q
  tr_nontrivial : (tr nontrivial_witness).val ≠ 0

theorem linearTrace_map_neg {q p : Nat} {F : FinField q} (T : LinearTrace F p) (x : Fin q) :
    (T.tr (F.neg x)).val = (p - (T.tr x).val) % p := by
  have hsum := T.map_add x (F.neg x)
  rw [F.add_neg, T.map_zero] at hsum
  have hxlt := (T.tr x).isLt
  have hnlt := (T.tr (F.neg x)).isLt
  if hx0 : (T.tr x).val = 0 then
    rw [hx0, Nat.zero_add, Nat.mod_eq_of_lt hnlt] at hsum
    rw [hx0, Nat.sub_zero, Nat.mod_self]
    exact hsum.symm
  else
    rcases Nat.dvd_of_mod_eq_zero hsum.symm with ⟨d, hd⟩
    have htot : (T.tr x).val + (T.tr (F.neg x)).val = p := by
      cases d with
      | zero => omega
      | succ d' =>
        cases d' with
        | zero => omega
        | succ d'' =>
          simp only [Nat.mul_add, Nat.mul_one] at hd
          omega
    have hval : (T.tr (F.neg x)).val = p - (T.tr x).val := by omega
    rw [hval, Nat.mod_eq_of_lt (by omega)]

theorem linearTrace_map_natMul {q p : Nat} {F : FinField q} (T : LinearTrace F p) :
    ∀ (m : Nat) (x : Fin q),
      (T.tr (F.mul (F.natMul m) x)).val = (m * (T.tr x).val) % p
  | 0, x => by
    change (T.tr (F.mul F.zero x)).val = (0 * (T.tr x).val) % p
    rw [F.zero_mul, T.map_zero, Nat.zero_mul, Nat.zero_mod]
  | m + 1, x => by
    have hstep : F.mul (F.natMul (m + 1)) x = F.add (F.mul (F.natMul m) x) x := by
      change F.mul (F.add (F.natMul m) F.one) x = F.add (F.mul (F.natMul m) x) x
      rw [F.add_mul, F.one_mul]
    rw [hstep, T.map_add, linearTrace_map_natMul T m x, Nat.succ_mul]
    exact Nat.mod_add_mod (m * (T.tr x).val) p (T.tr x).val

/-- Every residue `c : Fin p` has an explicit preimage under `T.tr`. -/
theorem trace_surjective {q p : Nat} {F : FinField q} (T : LinearTrace F p)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (c : Fin p) :
    ∃ x : Fin q, T.tr x = c := by
  let w0 := T.tr T.nontrivial_witness
  have hinv := invFin_mul_eq_one T.hp euclid h2 w0 T.tr_nontrivial
  let m := c.val * (invFin p w0).val
  refine ⟨F.mul (F.natMul m) T.nontrivial_witness, Fin.ext ?_⟩
  rw [linearTrace_map_natMul T m T.nontrivial_witness]
  have hmul : (m * w0.val) % p = c.val := by
    calc
      (c.val * (invFin p w0).val * w0.val) % p
        = (c.val * ((w0.val * (invFin p w0).val))) % p := by
            rw [Nat.mul_assoc, Nat.mul_comm (invFin p w0).val w0.val]
      _ = ((c.val % p) * ((w0.val * (invFin p w0).val) % p)) % p := Nat.mul_mod _ _ _
      _ = ((c.val % p) * 1) % p := by rw [hinv]
      _ = c.val := by rw [Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt c.isLt]
  exact hmul

/-- Fiber `{x ∈ Fin q | T.tr x = c}` enumerated canonically without duplicates. -/
def traceFiber {q p : Nat} {F : FinField q} (T : LinearTrace F p) (c : Fin p) : List (Fin q) :=
  (List.finRange q).filter (fun x => decide (T.tr x = c))

theorem mem_traceFiber {q p : Nat} {F : FinField q} (T : LinearTrace F p) (c : Fin p) (x : Fin q) :
    x ∈ traceFiber T c ↔ T.tr x = c := by
  simp [traceFiber, List.mem_finRange]

/-- Translation bijection: every fiber `traceFiber T c` has the same cardinality as `ker(T.tr)`. -/
theorem trace_fiber_eq_ker_length {q p : Nat} {F : FinField q} (T : LinearTrace F p)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (c : Fin p) :
    (traceFiber T c).length = (traceFiber T ⟨0, T.hp⟩).length := by
  rcases trace_surjective T euclid h2 c with ⟨s, hs⟩
  let shift : Fin q → Fin q := fun x => F.add x s
  have hinj : ∀ x y, shift x = shift y → x = y := fun x y h => F.add_right_cancel h
  have hperm : List.Perm ((traceFiber T ⟨0, T.hp⟩).map shift) (traceFiber T c) := by
    apply perm_of_nodup_mem
    · exact nodup_map_of_inj hinj ((List.nodup_finRange q).filter _)
    · exact (List.nodup_finRange q).filter _
    · intro y
      constructor
      · intro hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        have hx0 : T.tr x = ⟨0, T.hp⟩ := (mem_traceFiber T _ x).mp hx
        refine (mem_traceFiber T c (F.add x s)).mpr (Fin.ext ?_)
        rw [T.map_add, hx0, hs, Nat.zero_add, Nat.mod_eq_of_lt c.isLt]
      · intro hy
        have hyc : T.tr y = c := (mem_traceFiber T c y).mp hy
        refine List.mem_map.mpr ⟨F.add y (F.neg s), ?_, ?_⟩
        · refine (mem_traceFiber T ⟨0, T.hp⟩ _).mpr (Fin.ext ?_)
          rw [T.map_add, hyc, linearTrace_map_neg T s, hs]
          have hclt := c.isLt
          if hc0 : c.val = 0 then
            rw [hc0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
          else
            rw [Nat.mod_eq_of_lt (by omega : p - c.val < p),
                Nat.add_sub_of_le (Nat.le_of_lt hclt), Nat.mod_self]
        · dsimp only [shift]
          rw [F.add_assoc, F.neg_add, F.add_zero]
  have hlen := hperm.length_eq
  rw [List.length_map] at hlen
  exact hlen.symm

theorem countEq_map_eq_filter_length {α β : Type} [DecidableEq β] (f : α → β) (c : β) :
    ∀ (l : List α),
      countEq c (l.map f) = (l.filter (fun x => decide (f x = c))).length
  | [] => rfl
  | a :: l => by
    simp only [List.map, countEq, List.filter]
    if h : f a = c then
      simp only [h, ↓reduceIte, decide_true, List.length_cons,
        countEq_map_eq_filter_length f c l]
      omega
    else
      have hd : decide (f a = c) = false := decide_eq_false h
      rw [if_neg h, hd, Nat.zero_add]
      exact countEq_map_eq_filter_length f c l

theorem list_map_const_sum {α : Type} (k : Nat) :
    ∀ (l : List α), (l.map (fun _ => k)).sum = l.length * k
  | [] => by simp
  | _ :: xs => by
    simp only [List.map, List.sum_cons, List.length_cons, list_map_const_sum k xs]
    rw [Nat.succ_mul, Nat.add_comm]

/-- Exact fiber-partition equation `p * |ker(T.tr)| = q`. -/
theorem trace_ker_mul_prime_eq_card {q p : Nat} {F : FinField q} (T : LinearTrace F p)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) :
    p * (traceFiber T ⟨0, T.hp⟩).length = q := by
  have hpart := sum_countEq_finRange ((List.finRange q).map T.tr)
  rw [List.length_map, List.length_finRange] at hpart
  have hmap :
      (List.finRange p).map (fun c => countEq c ((List.finRange q).map T.tr)) =
        (List.finRange p).map (fun _ => (traceFiber T ⟨0, T.hp⟩).length) := by
    apply List.map_congr_left
    intro c _
    rw [countEq_map_eq_filter_length T.tr c (List.finRange q)]
    exact trace_fiber_eq_ker_length T euclid h2 c
  rw [hmap, list_map_const_sum, List.length_finRange] at hpart
  exact hpart

/-- Uniform `p^(k-1)` trace fiber size when `q = p^k` (`1 ≤ k`). -/
theorem trace_fiber_uniform_prime_pow {q p k : Nat} {F : FinField q} (T : LinearTrace F p)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (hq : q = p ^ k) (hk : 1 ≤ k) (c : Fin p) :
    (traceFiber T c).length = p ^ (k - 1) := by
  rw [trace_fiber_eq_ker_length T euclid h2 c]
  have hcard := trace_ker_mul_prime_eq_card T euclid h2
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hpow : q = p * p ^ m := by
    rw [hq, Nat.pow_succ, Nat.mul_comm]
  have heq : p * (traceFiber T ⟨0, T.hp⟩).length = p * p ^ m := Eq.trans hcard hpow
  simp only [Nat.add_sub_cancel]
  exact Nat.eq_of_mul_eq_mul_left T.hp heq

/-! ## Section 4: `traceStarAddChar` and all four clauses of `OWE-3847` -/

theorem star_pow {R : Type} (S : StarScalars R) (z : R) :
    ∀ (n : Nat), S.star (pow S.toScalars z n) = pow S.toScalars (S.star z) n
  | 0 => S.star_one
  | n + 1 => by
    simp only [pow, S.star_mul, star_pow S z n]

theorem star_sumTo {R : Type} (S : StarScalars R) (f : Nat → R) :
    ∀ (n : Nat), S.star (sumTo S.toScalars f n) = sumTo S.toScalars (fun x => S.star (f x)) n
  | 0 => S.star_zero
  | n + 1 => by
    simp only [sumTo, S.star_add, star_sumTo S f n]

/-- Canonical star-compatible additive character `ψ(x) = z^(T.tr x)` on `FinField q`. -/
def traceStarAddChar {q p : Nat} {R : Type} (F : FinField q) (T : LinearTrace F p)
    (S : StarScalars R) (z : R)
    (hord : ExactOrder S.toScalars p z)
    (hstar : S.star z = zp S.toScalars p z (-1)) : StarAddChar F S where
  val := fun x => pow S.toScalars z (T.tr x).val
  map_zero := by
    rw [T.map_zero]
    rfl
  map_add := fun x y => by
    rw [T.map_add x y, ← pow_mod S.toScalars hord.period ((T.tr x).val + (T.tr y).val),
        pow_add S.toScalars]
  star_eq_neg := fun x => by
    rw [star_pow S z (T.tr x).val, hstar,
        ← zp_mul_nat S.toScalars hord.pos hord.period (-1) (T.tr x).val,
        linearTrace_map_neg T x, ← zp_nat S.toScalars hord.period ((p - (T.tr x).val) % p)]
    apply zp_congr S.toScalars
    have hvlt := (T.tr x).isLt
    if hv0 : (T.tr x).val = 0 then
      rw [hv0, Nat.sub_zero, Nat.mod_self]
      exact ⟨0, by omega⟩
    else
      rw [Nat.mod_eq_of_lt (by omega : p - (T.tr x).val < p)]
      exact ⟨-1, by omega⟩
  nontrivial_witness := T.nontrivial_witness
  nontrivial_ne_one :=
    hord.exact (T.tr T.nontrivial_witness).val
      (Nat.pos_of_ne_zero T.tr_nontrivial)
      (T.tr T.nontrivial_witness).isLt

/-- Clause (i) of `OWE-3847`: `∑_{x ∈ F} ψ(b x) = q` if `b = 0` and `0` otherwise. -/
theorem trace_linear_char_sum_dichotomy {q p : Nat} {R : Type}
    (F : FinField q) (T : LinearTrace F p) (S : StarScalars R)
    (hz : NoZeroDivisors S.toScalars) (z : R)
    (hord : ExactOrder S.toScalars p z)
    (hstar : S.star z = zp S.toScalars p z (-1)) (b : Fin q) :
    sumFin S.toScalars (fun x => (traceStarAddChar F T S z hord hstar).val (F.mul b x)) =
      if b = F.zero then PhaseKernels.FiniteFieldGaussNorm.natMul S.toScalars q else S.zero := by
  if hb : b = F.zero then
    subst hb
    simp only [↓reduceIte]
    exact linear_char_sum_zero (traceStarAddChar F T S z hord hstar)
  else
    simp only [hb, ↓reduceIte]
    exact linear_char_sum_eq_zero hz (traceStarAddChar F T S z hord hstar) hb

/-- Clause (ii) of `OWE-3847`: for `a ≠ 0` and any `b`, `|∑_{x ∈ F} ψ(a x² + b x)|² = q`. -/
theorem trace_quad_gauss_norm_sq {q p : Nat} {R : Type}
    (F : FinField q) (T : LinearTrace F p) (S : StarScalars R)
    (hz : NoZeroDivisors S.toScalars) (z : R)
    (hord : ExactOrder S.toScalars p z)
    (hstar : S.star z = zp S.toScalars p z (-1))
    {a : Fin q} (ha : a ≠ F.zero) (b : Fin q) :
    normSq S (quadGaussSum F S (traceStarAddChar F T S z hord hstar) a b) =
      PhaseKernels.FiniteFieldGaussNorm.natMul S.toScalars q :=
  quad_gauss_norm_sq hz (traceStarAddChar F T S z hord hstar) ha b

theorem star_zp_eq_neg {p : Nat} {R : Type} (S : StarScalars R) {z : R}
    (hord : ExactOrder S.toScalars p z)
    (hstar : S.star z = zp S.toScalars p z (-1)) (k : Int) :
    S.star (zp S.toScalars p z k) = zp S.toScalars p z (-k) := by
  unfold zp
  rw [star_pow S z (k % (p : Int)).toNat, hstar,
      ← zp_mul_nat S.toScalars hord.pos hord.period (-1) (k % (p : Int)).toNat]
  rw [toNat_emod hord.pos k]
  apply zp_congr S.toScalars
  have hdiv := Int.emod_add_mul_ediv k (p : Int)
  exact ⟨k / (p : Int), by omega⟩

theorem star_gaussSum_eq_partner {p : Nat} {R : Type} (S : StarScalars R) {z : R}
    (hord : ExactOrder S.toScalars p z)
    (hstar : S.star z = zp S.toScalars p z (-1)) :
    S.star (gaussSum S.toScalars p z) = gaussSumPartner S.toScalars p z := by
  unfold gaussSum gaussSumPartner gaussSumScaled
  rw [star_sumTo S]
  apply sumTo_congr_lt S.toScalars
  intro x _
  rw [star_zp_eq_neg S hord hstar]
  congr 1
  simp only [Int.one_mul, Int.neg_mul]

/-- Clause (iii) of `OWE-3847`: for odd prime `p`, `|g_p|² = p` and `g_p² = (-1)^((p-1)/2) p`. -/
theorem prime_gauss_sum_norm_and_sq {p : Nat} {R : Type}
    (S : StarScalars R) (hz : NoZeroDivisors S.toScalars) {z : R}
    (hord : ExactOrder S.toScalars p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2)
    (hstar : S.star z = zp S.toScalars p z (-1)) :
    normSq S (gaussSum S.toScalars p z) =
      PhaseKernels.FiniteFieldGaussNorm.natMul S.toScalars p ∧
    S.mul (gaussSum S.toScalars p z) (gaussSum S.toScalars p z) =
      if p % 4 = 1 then PhaseKernels.FiniteFieldGaussNorm.natMul S.toScalars p
      else S.neg (PhaseKernels.FiniteFieldGaussNorm.natMul S.toScalars p) := by
  constructor
  · unfold normSq
    rw [star_gaussSum_eq_partner S hord hstar,
        gaussSum_mul_partner S.toScalars hz hord euclid h2,
        ← natMul_eq_sumTo S.toScalars p]
  · rw [prime_gauss_sum_sq S.toScalars hz hord euclid h2,
        ← natMul_eq_sumTo S.toScalars p]

/-! ## Section 5: Inhabited `GF(9)` & `GF(27)` fixtures and zero-trace countermodel -/

theorem omegaExactOrder3 :
    ExactOrder FiniteFieldGaussNormFixture.eisensteinStar.toScalars 3
      (FiniteFieldGaussNormFixture.omegaPow 1) where
  pos := by omega
  period := by decide
  exact := fun j hj1 hj2 => by
    have : j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl <;> decide

theorem omegaStar_eq_zp_neg_one :
    FiniteFieldGaussNormFixture.eisensteinStar.star (FiniteFieldGaussNormFixture.omegaPow 1) =
      zp FiniteFieldGaussNormFixture.eisensteinStar.toScalars 3
        (FiniteFieldGaussNormFixture.omegaPow 1) (-1) := by
  decide

/-- Canonical trace `Tr(u + v i) = 2u mod 3` on `GF(9) = 𝔽₃[i]/(i² + 1)`. -/
def gf9Trace : LinearTrace FiniteFieldGaussNormFixture.gf9Field 3 where
  hp := by omega
  tr := fun x => ⟨(2 * (x.val % 3)) % 3, by omega⟩
  map_zero := by decide
  map_add := by decide
  nontrivial_witness := ⟨1, by omega⟩
  tr_nontrivial := by decide

theorem gf9_trace_eq_absTrace :
    ∀ x : Fin 9,
      absTrace FiniteFieldGaussNormFixture.gf9Field 3 2 x =
        FiniteFieldGaussNormFixture.gf9Field.natMul (gf9Trace.tr x).val := by
  decide +kernel

theorem gf9_trace_fibers_eq_3 (c : Fin 3) :
    (traceFiber gf9Trace c).length = 3 :=
  trace_fiber_uniform_prime_pow gf9Trace MassKeepingFixture.euclid3 MassKeepingFixture.not2
    (k := 2) rfl (by omega) c

theorem gf9_trace_gauss_norm_9 :
    normSq FiniteFieldGaussNormFixture.eisensteinStar
      (quadGaussSum FiniteFieldGaussNormFixture.gf9Field FiniteFieldGaussNormFixture.eisensteinStar
        (traceStarAddChar FiniteFieldGaussNormFixture.gf9Field gf9Trace
          FiniteFieldGaussNormFixture.eisensteinStar (FiniteFieldGaussNormFixture.omegaPow 1)
          omegaExactOrder3 omegaStar_eq_zp_neg_one)
        ⟨4, by omega⟩ ⟨2, by omega⟩) =
      PhaseKernels.FiniteFieldGaussNorm.natMul
        FiniteFieldGaussNormFixture.eisensteinStar.toScalars 9 :=
  trace_quad_gauss_norm_sq FiniteFieldGaussNormFixture.gf9Field gf9Trace
    FiniteFieldGaussNormFixture.eisensteinStar FiniteFieldGaussNormFixture.eisenstein_nzd
    (FiniteFieldGaussNormFixture.omegaPow 1) omegaExactOrder3 omegaStar_eq_zp_neg_one
    (by decide) ⟨2, by omega⟩

/-- Explicit odd prime-power field `GF(27) = 𝔽₃[α]/(α³ + 2α + 1)` encoded on `Fin 27` via
`x = c₀ + 3 c₁ + 9 c₂` (`α³ = α + 2`, `α⁴ = α² + 2α`, matching `ExplicitFinField::canonical(27)`). -/
def gf27Add (x y : Fin 27) : Fin 27 :=
  let a0 := x.val % 3; let a1 := (x.val / 3) % 3; let a2 := x.val / 9
  let b0 := y.val % 3; let b1 := (y.val / 3) % 3; let b2 := y.val / 9
  ⟨(a0 + b0) % 3 + 3 * ((a1 + b1) % 3) + 9 * ((a2 + b2) % 3), by omega⟩

def gf27Neg (x : Fin 27) : Fin 27 :=
  let a0 := x.val % 3; let a1 := (x.val / 3) % 3; let a2 := x.val / 9
  ⟨(3 - a0) % 3 + 3 * ((3 - a1) % 3) + 9 * ((3 - a2) % 3), by omega⟩

def gf27Mul (x y : Fin 27) : Fin 27 :=
  let a0 := x.val % 3; let a1 := (x.val / 3) % 3; let a2 := x.val / 9
  let b0 := y.val % 3; let b1 := (y.val / 3) % 3; let b2 := y.val / 9
  let d0 := a0 * b0
  let d1 := a0 * b1 + a1 * b0
  let d2 := a0 * b2 + a1 * b1 + a2 * b0
  let d3 := a1 * b2 + a2 * b1
  let d4 := a2 * b2
  ⟨(d0 + 2 * d3) % 3 + 3 * ((d1 + d3 + 2 * d4) % 3) + 9 * ((d2 + d4) % 3), by omega⟩

/-- Multiplicative inverse `x²⁵ = x · x⁸ · x¹⁶` on `GF(27)` (`0 ↦ 0`). -/
def gf27Inv (x : Fin 27) : Fin 27 :=
  let x2 := gf27Mul x x
  let x4 := gf27Mul x2 x2
  let x8 := gf27Mul x4 x4
  let x16 := gf27Mul x8 x8
  gf27Mul x (gf27Mul x8 x16)

def gf27Field : FinField 27 where
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add := gf27Add
  neg := gf27Neg
  mul := gf27Mul
  inv := gf27Inv
  add_assoc := by decide +kernel
  add_comm := by decide +kernel
  add_zero := by decide +kernel
  add_neg := by decide +kernel
  mul_assoc := by decide +kernel
  mul_comm := by decide +kernel
  mul_one := by decide +kernel
  mul_add := by decide +kernel
  one_ne_zero := by decide
  mul_inv_cancel := by decide +kernel
  two_ne_zero := by decide

/-- Canonical trace `Tr(c₀ + c₁ α + c₂ α²) = 2 c₂ mod 3` on `GF(27)` (`nontrivial_witness = α² = 9`). -/
def gf27Trace : LinearTrace gf27Field 3 where
  hp := by omega
  tr := fun x => ⟨(2 * (x.val / 9)) % 3, by omega⟩
  map_zero := by decide
  map_add := by decide +kernel
  nontrivial_witness := ⟨9, by omega⟩
  tr_nontrivial := by decide

theorem gf27_trace_eq_absTrace :
    ∀ x : Fin 27, absTrace gf27Field 3 3 x = gf27Field.natMul (gf27Trace.tr x).val := by
  decide +kernel

theorem gf27_trace_fibers_eq_9 (c : Fin 3) :
    (traceFiber gf27Trace c).length = 9 :=
  trace_fiber_uniform_prime_pow gf27Trace MassKeepingFixture.euclid3 MassKeepingFixture.not2
    (k := 3) rfl (by omega) c

theorem gf27_trace_gauss_norm_27 :
    normSq FiniteFieldGaussNormFixture.eisensteinStar
      (quadGaussSum gf27Field FiniteFieldGaussNormFixture.eisensteinStar
        (traceStarAddChar gf27Field gf27Trace
          FiniteFieldGaussNormFixture.eisensteinStar (FiniteFieldGaussNormFixture.omegaPow 1)
          omegaExactOrder3 omegaStar_eq_zp_neg_one)
        ⟨3, by omega⟩ ⟨5, by omega⟩) =
      PhaseKernels.FiniteFieldGaussNorm.natMul
        FiniteFieldGaussNormFixture.eisensteinStar.toScalars 27 :=
  trace_quad_gauss_norm_sq gf27Field gf27Trace
    FiniteFieldGaussNormFixture.eisensteinStar FiniteFieldGaussNormFixture.eisenstein_nzd
    (FiniteFieldGaussNormFixture.omegaPow 1) omegaExactOrder3 omegaStar_eq_zp_neg_one
    (by decide) ⟨5, by omega⟩

/-- Countermodel to dropping `nontrivial_witness` / `tr_nontrivial`:
the zero additive map `tr₀(x) = 0` on `GF(9)` gives degenerate fiber sizes `9 ≠ 3` at `0`
and `0 ≠ 3` at `1`, and fails linear-character vanishing at `b = 1 ≠ 0`. -/
def gf9ZeroMap : Fin 9 → Fin 3 := fun _ => ⟨0, by omega⟩

theorem zero_trace_countermodel :
    ((List.finRange 9).filter (fun x => decide (gf9ZeroMap x = ⟨0, by omega⟩))).length = 9 ∧
    ((List.finRange 9).filter (fun x => decide (gf9ZeroMap x = ⟨1, by omega⟩))).length = 0 ∧
    sumFin FiniteFieldGaussNormFixture.eisensteinStar.toScalars
      (fun x : Fin 9 =>
        pow FiniteFieldGaussNormFixture.eisensteinStar.toScalars
          (FiniteFieldGaussNormFixture.omegaPow 1)
          (gf9ZeroMap (FiniteFieldGaussNormFixture.gf9Field.mul ⟨1, by omega⟩ x)).val) ≠
      FiniteFieldGaussNormFixture.eisensteinStar.zero := by
  decide +kernel

end PhaseKernels.TraceCharacterGauss

#print axioms PhaseKernels.TraceCharacterGauss.finField_noZeroDivisors
#print axioms PhaseKernels.TraceCharacterGauss.finField_pow_card_eq_self
#print axioms PhaseKernels.TraceCharacterGauss.add_pow_binom
#print axioms PhaseKernels.TraceCharacterGauss.char_p_add_pow
#print axioms PhaseKernels.TraceCharacterGauss.frob_add
#print axioms PhaseKernels.TraceCharacterGauss.absTrace_add
#print axioms PhaseKernels.TraceCharacterGauss.absTrace_frob_eq_self
#print axioms PhaseKernels.TraceCharacterGauss.trace_surjective
#print axioms PhaseKernels.TraceCharacterGauss.trace_fiber_eq_ker_length
#print axioms PhaseKernels.TraceCharacterGauss.trace_ker_mul_prime_eq_card
#print axioms PhaseKernels.TraceCharacterGauss.trace_fiber_uniform_prime_pow
#print axioms PhaseKernels.TraceCharacterGauss.trace_linear_char_sum_dichotomy
#print axioms PhaseKernels.TraceCharacterGauss.trace_quad_gauss_norm_sq
#print axioms PhaseKernels.TraceCharacterGauss.prime_gauss_sum_norm_and_sq
#print axioms PhaseKernels.TraceCharacterGauss.gf9_trace_eq_absTrace
#print axioms PhaseKernels.TraceCharacterGauss.gf9_trace_fibers_eq_3
#print axioms PhaseKernels.TraceCharacterGauss.gf9_trace_gauss_norm_9
#print axioms PhaseKernels.TraceCharacterGauss.gf27_trace_eq_absTrace
#print axioms PhaseKernels.TraceCharacterGauss.gf27_trace_fibers_eq_9
#print axioms PhaseKernels.TraceCharacterGauss.gf27_trace_gauss_norm_27
#print axioms PhaseKernels.TraceCharacterGauss.zero_trace_countermodel
