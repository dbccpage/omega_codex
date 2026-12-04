import PhaseKernels.GaussNorm
/-!
# Finite-group Gauss-sum modulus, odd prime-power fields, and MUB theorem

Core-only Lean 4.33.0; imports only `PhaseKernels.GaussNorm` (DER-11501).
Axioms within `propext` and `Quot.sound`; no Mathlib, no `Classical`, kernel-checked only.

Source blueprint:
* Levent Alpöge's GRH Lean development (`leanprover-community/riemann-hypothesis`,
  commit `40e56bab026552e089d7afcfeff08d2defb9c005`),
  `src/Formalism/HermitianCurvature/HermitianCurvatureProofs/GaussSumModulusOfLattice.lean`
  (lines 95–130, `gauss_abs`), translated from Mathlib (`Complex`, `Fintype`, `AddChar`,
  `Classical`) to Omega's core-Lean setting over an arbitrary involutive commutative domain.

Terms (what must hold for the results to count):
* `S : StarScalars R` is a commutative ring with one (`MassKeeping.Scalars R`) equipped with
  an involution `star : R → R` preserving `0`, `1`, `+`, `*`, plus `NoZeroDivisors S.toScalars`.
* For Layer 1 (`gauss_abs_radical`, `gauss_abs_nondeg`): `G : FinAbGroup n` is a finite abelian
  group on `Fin n`, `F : Fin n → R` and `B : Fin n → Fin n → R` satisfy
  `F (y + w) = F y · F w · B y w`, `F y · star (F y) = 1`, `B` additive in the first slot with
  `B 0 w = 1`, and `F w = 1` on the radical `{w | ∀ y, B y w = 1}`, given via a certified
  Boolean predicate `isRad : Fin n → Bool`.
* For Layers 2–3 (`linear_char_sum_eq_zero`, `quad_gauss_norm_sq`, `mub_*`):
  `F : FinField q` is a finite field on `Fin q` with odd characteristic (`1 + 1 ≠ 0`),
  and `ψ : StarAddChar F S` is a nontrivial additive character with `star (ψ t) = ψ (-t)`.

Results:
* `gauss_abs_radical`: `(∑ F) · star (∑ F) = |H| · |rad(B)|` on any finite abelian group `H`.
* `gauss_abs_nondeg`: when `rad(B) = {0}`, `(∑ F) · star (∑ F) = |H|`.
* `linear_char_sum_eq_zero` & `linear_char_sum_zero`: `∑_x ψ(c x) = q [c = 0]` on `FinField q`.
* `quad_gauss_norm_sq`: for `a ≠ 0` and any `b`, `|∑_x ψ(a x² + b x)|² = q` on any odd
  finite field `𝔽_q` (prime-power norm portion of OWE-3123; companion module
  `PhaseKernels.PrimeGaussSignLaw` / DER-11516 proves the prime sign law
  `g_p² = (-1)^((p-1)/2) p`).
* `std_inner`, `chirp_inner_same_basis`, `mub_std_chirp`, `mub_chirp_chirp`,
  `chirp_scaled_expansion`: over any commutative involutive domain (`StarScalars R`,
  `NoZeroDivisors`), the `q + 1` families `{e_y}` and `{x ↦ ψ(a x² + b x)}_b` (`a ∈ F`) are
  orthogonal with squared norms `1` or `q`, satisfy `|⟨u, v⟩|² · q = |u|² · |v|²` across
  distinct families, and satisfy the scaled expansion `∑_b ⟨v, v_{a,b}⟩ v_{a,b} = q · v`.
* `std_basis_expansion`, `std_basis_unique`, `chirp_linear_indep`, `chirp_basis_expansion`,
  `chirp_basis_unique`: `{e_y}` is an `R`-basis over any `StarScalars R`; each chirp family
  is linearly independent whenever `q ≠ 0` in `R`, and is an `R`-basis (spanning with unique
  coordinates) under the explicit invertibility term `S.mul invQ (natMul q) = S.one` (e.g.
  after extending scalars to a field where `q` is invertible).

Fixtures & Countermodels:
* `GF(9) = 𝔽₃[i]` (`FinField 9`) into Eisenstein integers `ℤ[ω]` (`StarScalars`, `NoZeroDivisors`,
  characteristic zero) shows all Gram-identity terms are jointly inhabited at a non-prime odd
  prime power (`gf9_gauss_norm_example`, `gf9_mub_example`), while `gf9_chirp_not_eisenstein_basis`
  shows via mod-3 reduction `ω ↦ 1` that the `GF(9)` chirps do not span `ℤ[ω]^9` without
  inverting `q = 9`.
* `ℤ/9` with `F(x) = ω^(x² mod 3)` and `B(y, w) = ω^(2 y w mod 3)` (`|rad| = 3`) realizes
  `gauss_abs_radical` with `|G|² = 9 · 3 = 27 ≠ 9` (`z9_degenerate_radical_norm_27`).
-/

namespace PhaseKernels.FiniteFieldGaussNorm

open MassKeeping

/-- Commutative ring with one and an involution `star` preserving `0`, `1`, `+`, `*`. -/
structure StarScalars (R : Type) extends Scalars R where
  star : R → R
  star_zero : star zero = zero
  star_one : star one = one
  star_add : ∀ a b, star (add a b) = add (star a) (star b)
  star_mul : ∀ a b, star (mul a b) = mul (star a) (star b)

/-- Squared modulus `x · star x` in an involutive ring. -/
def normSq {R : Type} (S : StarScalars R) (x : R) : R :=
  S.mul x (S.star x)

/-- Natural multiple of one: `n` ones summed in `S`. -/
def natMul {R : Type} (S : Scalars R) : Nat → R
  | 0 => S.zero
  | n + 1 => S.add (natMul S n) S.one

theorem natMul_eq_sumTo {R : Type} (S : Scalars R) (n : Nat) :
    natMul S n = sumTo S (fun _ => S.one) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natMul, sumTo, ih]

theorem natMul_one {R : Type} (S : Scalars R) : natMul S 1 = S.one := by
  simp only [natMul, zero_add]

theorem one_mul {R : Type} (S : Scalars R) (a : R) : S.mul S.one a = a := by
  rw [S.mul_comm, S.mul_one]

theorem zero_mul {R : Type} (S : Scalars R) (a : R) : S.mul S.zero a = S.zero := by
  rw [S.mul_comm, mul_zero]

theorem neg_add {R : Type} (S : Scalars R) (a : R) : S.add (S.neg a) a = S.zero := by
  rw [S.add_comm, S.add_neg]

theorem add_mul {R : Type} (S : Scalars R) (a b c : R) :
    S.mul (S.add a b) c = S.add (S.mul a c) (S.mul b c) := by
  rw [S.mul_comm, S.mul_add, S.mul_comm c a, S.mul_comm c b]

theorem sub_eq_zero_iff {R : Type} (S : Scalars R) {a b : R} :
    S.add a (S.neg b) = S.zero ↔ a = b := by
  constructor
  · intro h
    have h' : S.add a (S.neg b) = S.add b (S.neg b) := by rw [h, S.add_neg]
    exact add_right_cancel S h'
  · intro h
    subst h
    exact S.add_neg a

theorem mul_neg {R : Type} (S : Scalars R) (a b : R) :
    S.mul a (S.neg b) = S.neg (S.mul a b) := by
  apply neg_unique S
  rw [← S.mul_add, S.add_comm, S.add_neg, mul_zero]

theorem natMul_add {R : Type} (S : Scalars R) (a b : Nat) :
    S.add (natMul S a) (natMul S b) = natMul S (a + b) := by
  induction b with
  | zero => simp only [Nat.add_zero, natMul, S.add_zero]
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [natMul]
    rw [← S.add_assoc, ih]
    rfl

theorem mul_natMul_one {R : Type} (S : Scalars R) (m n : Nat) :
    S.mul (natMul S m) (natMul S n) = natMul S (m * n) := by
  induction m with
  | zero => simp only [natMul, Nat.zero_mul, zero_mul]
  | succ m ih =>
    rw [Nat.succ_mul]
    simp only [natMul]
    rw [add_mul, ih, one_mul, natMul_add]

/-! ### Finite list sums and bijection invariance (core Lean only) -/

/-- Sum of `f` over a list `l` in `S`. -/
def sumList {R α : Type} (S : Scalars R) (l : List α) (f : α → R) : R :=
  match l with
  | [] => S.zero
  | a :: as => S.add (f a) (sumList S as f)

theorem sumList_perm {R α : Type} (S : Scalars R) {l₁ l₂ : List α}
    (hp : List.Perm l₁ l₂) (f : α → R) :
    sumList S l₁ f = sumList S l₂ f := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumList, ih]
  | swap x y l =>
    simp only [sumList]
    rw [← S.add_assoc, S.add_comm (f y) (f x), S.add_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sumList_map {R α β : Type} (S : Scalars R) (l : List α) (g : α → β) (f : β → R) :
    sumList S (l.map g) f = sumList S l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.map, sumList, ih]

theorem sumList_congr {R α : Type} (S : Scalars R) (l : List α) {f g : α → R}
    (h : ∀ x, x ∈ l → f x = g x) :
    sumList S l f = sumList S l g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [sumList]
    rw [h a (List.Mem.head as), ih (fun x hx => h x (List.Mem.tail a hx))]

theorem sumList_zero {R α : Type} (S : Scalars R) (l : List α) :
    sumList S l (fun _ => S.zero) = S.zero := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [sumList, ih, S.add_zero]

theorem sumList_add {R α : Type} (S : Scalars R) (l : List α) (f g : α → R) :
    sumList S l (fun x => S.add (f x) (g x)) = S.add (sumList S l f) (sumList S l g) := by
  induction l with
  | nil => simp only [sumList]; exact (S.add_zero S.zero).symm
  | cons a as ih =>
    simp only [sumList, ih]
    rw [S.add_assoc, S.add_assoc]
    congr 1
    rw [← S.add_assoc, S.add_comm (g a) (sumList S as f), S.add_assoc]

theorem mul_sumList {R α : Type} (S : Scalars R) (c : R) (l : List α) (f : α → R) :
    S.mul c (sumList S l f) = sumList S l (fun x => S.mul c (f x)) := by
  induction l with
  | nil => simp only [sumList]; exact mul_zero S c
  | cons a as ih => simp only [sumList, S.mul_add, ih]

theorem star_sumList {R α : Type} (S : StarScalars R) (l : List α) (f : α → R) :
    S.star (sumList S.toScalars l f) = sumList S.toScalars l (fun x => S.star (f x)) := by
  induction l with
  | nil => simp only [sumList]; exact S.star_zero
  | cons a as ih => simp only [sumList, S.star_add, ih]

theorem sumList_comm {R α β : Type} (S : Scalars R) (l₁ : List α) (l₂ : List β) (f : α → β → R) :
    sumList S l₁ (fun a => sumList S l₂ (fun b => f a b)) =
    sumList S l₂ (fun b => sumList S l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil => simp only [sumList]; exact (sumList_zero S l₂).symm
  | cons a as ih => simp only [sumList, ih, ← sumList_add]

theorem sumList_const_one {R α : Type} (S : Scalars R) (l : List α) :
    sumList S l (fun _ => S.one) = natMul S l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [sumList, List.length, natMul, ih, S.add_comm]

theorem sumList_filter_ite {R α : Type} (S : Scalars R) (l : List α) (p : α → Bool) (c : R) :
    sumList S l (fun x => if p x then c else S.zero) =
      S.mul (natMul S (l.filter p).length) c := by
  induction l with
  | nil => simp only [sumList, List.filter, List.length, natMul, zero_mul]
  | cons a as ih =>
    simp only [sumList, List.filter]
    cases hpa : p a with
    | true =>
      simp only [ite_true, List.length, natMul]
      rw [ih, add_mul, one_mul, S.add_comm]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [ih, zero_add]

theorem perm_extract {α : Type} {x : α} : ∀ {l : List α}, x ∈ l →
    ∃ l', List.Perm l (x :: l')
  | [], h => nomatch h
  | a :: as, h => by
    cases h with
    | head => exact ⟨as, List.Perm.refl _⟩
    | tail _ hm =>
      have ⟨l', hp⟩ := perm_extract hm
      exact ⟨a :: l', List.Perm.trans (List.Perm.cons a hp) (List.Perm.swap x a l')⟩

theorem perm_of_nodup_mem {α : Type} : ∀ {l₁ l₂ : List α},
    l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → List.Perm l₁ l₂
  | [], l₂, _, _, hmem => by
    cases l₂ with
    | nil => exact List.Perm.nil
    | cons b bs =>
      have : b ∈ ([] : List α) := (hmem b).mpr (List.Mem.head bs)
      exact nomatch this
  | a :: as, l₂, hnd₁, hnd₂, hmem => by
    have ha₂ : a ∈ l₂ := (hmem a).mp (List.Mem.head as)
    have ⟨l₂', hp⟩ := perm_extract ha₂
    have hnd_al₂' : (a :: l₂').Nodup := (List.Perm.nodup_iff hp).mp hnd₂
    have ha_not_as : a ∉ as := (List.nodup_cons.mp hnd₁).1
    have hnd_as : as.Nodup := (List.nodup_cons.mp hnd₁).2
    have ha_not_l₂' : a ∉ l₂' := (List.nodup_cons.mp hnd_al₂').1
    have hnd_l₂' : l₂'.Nodup := (List.nodup_cons.mp hnd_al₂').2
    have hmem' : ∀ x, x ∈ as ↔ x ∈ l₂' := by
      intro x
      constructor
      · intro hxa
        have hne : x ≠ a := fun heq => ha_not_as (heq ▸ hxa)
        have hx2 : x ∈ l₂ := (hmem x).mp (List.Mem.tail a hxa)
        have hxal2' : x ∈ a :: l₂' := hp.subset hx2
        cases hxal2' with
        | head => exact absurd rfl hne
        | tail _ hxl => exact hxl
      · intro hxl
        have hne : x ≠ a := fun heq => ha_not_l₂' (heq ▸ hxl)
        have hx2 : x ∈ l₂ := hp.symm.subset (List.Mem.tail a hxl)
        have hxaas : x ∈ a :: as := (hmem x).mpr hx2
        cases hxaas with
        | head => exact absurd rfl hne
        | tail _ hxa => exact hxa
    have hpas : List.Perm as l₂' := perm_of_nodup_mem hnd_as hnd_l₂' hmem'
    exact List.Perm.trans (List.Perm.cons a hpas) hp.symm

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hnd => by
    have ⟨ha, has⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj hinj has⟩
    intro hmem
    have ⟨x, hx, hfx⟩ := List.mem_map.mp hmem
    exact ha (hinj x a hfx ▸ hx)

theorem filter_eq_nil_of_not_mem {n : Nat} (a : Fin n) :
    ∀ {l : List (Fin n)}, a ∉ l → l.filter (fun w => decide (w = a)) = []
  | [], _ => rfl
  | b :: bs, h => by
    have hne : b ≠ a := fun heq => h (heq ▸ List.Mem.head bs)
    have hbs : a ∉ bs := fun hm => h (List.Mem.tail b hm)
    simp only [List.filter, decide_eq_false_iff_not.mpr hne, filter_eq_nil_of_not_mem a hbs]

/-- Sum of `f : Fin n → R` over all elements of `Fin n`. -/
def sumFin {R : Type} {n : Nat} (S : Scalars R) (f : Fin n → R) : R :=
  sumList S (List.finRange n) f

theorem sumFin_bijection {R : Type} {n : Nat} (S : Scalars R)
    (σ τ : Fin n → Fin n) (hleft : ∀ x, τ (σ x) = x) (hright : ∀ x, σ (τ x) = x)
    (f : Fin n → R) :
    sumFin S (fun x => f (σ x)) = sumFin S f := by
  unfold sumFin
  rw [← sumList_map]
  apply sumList_perm
  apply perm_of_nodup_mem
  · refine nodup_map_of_inj (fun x y hxy => ?_) (List.nodup_finRange n)
    have := congrArg τ hxy
    rw [hleft x, hleft y] at this
    exact this
  · exact List.nodup_finRange n
  · intro y
    constructor
    · intro _; exact List.mem_finRange y
    · intro _
      exact List.mem_map.mpr ⟨τ y, List.mem_finRange (τ y), hright y⟩

theorem filter_eq_length_one {n : Nat} (a : Fin n) :
    ((List.finRange n).filter (fun w => decide (w = a))).length = 1 := by
  have ⟨l', hp⟩ := perm_extract (List.mem_finRange a)
  have hnd : (a :: l').Nodup := (List.Perm.nodup_iff hp).mp (List.nodup_finRange n)
  have ha_not : a ∉ l' := (List.nodup_cons.mp hnd).1
  have hpf : List.Perm ((List.finRange n).filter (fun w => decide (w = a)))
      ((a :: l').filter (fun w => decide (w = a))) := hp.filter _
  rw [hpf.length_eq]
  simp only [List.filter, decide_true, filter_eq_nil_of_not_mem a ha_not, List.length]

theorem sumFin_single {R : Type} {n : Nat} (S : Scalars R) (a : Fin n) (f : Fin n → R)
    (h0 : ∀ x : Fin n, x ≠ a → f x = S.zero) :
    sumFin S f = f a := by
  unfold sumFin
  have ⟨l', hp⟩ := perm_extract (List.mem_finRange a)
  rw [sumList_perm S hp f]
  have hnd : (a :: l').Nodup := (List.Perm.nodup_iff hp).mp (List.nodup_finRange n)
  have ha_not : a ∉ l' := (List.nodup_cons.mp hnd).1
  simp only [sumList]
  have hzero : sumList S l' f = S.zero := by
    rw [sumList_congr S l' (g := fun _ => S.zero)
      (fun x hx => h0 x (fun heq => ha_not (heq ▸ hx)))]
    exact sumList_zero S l'
  rw [hzero, S.add_zero]

/-! ### Layer 1: Finite abelian groups and `gauss_abs` (port of GRH `GaussSumModulusOfLattice.lean`) -/

/-- A finite abelian group on `Fin n`. -/
structure FinAbGroup (n : Nat) where
  zero : Fin n
  add : Fin n → Fin n → Fin n
  neg : Fin n → Fin n
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero

theorem FinAbGroup.zero_add {n : Nat} (G : FinAbGroup n) (a : Fin n) :
    G.add G.zero a = a := by
  rw [G.add_comm, G.add_zero]

theorem FinAbGroup.neg_add {n : Nat} (G : FinAbGroup n) (a : Fin n) :
    G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

theorem sumFin_translate {R : Type} {n : Nat} (S : Scalars R) (G : FinAbGroup n)
    (g : Fin n) (f : Fin n → R) :
    sumFin S (fun x => f (G.add g x)) = sumFin S f := by
  refine sumFin_bijection S (G.add g) (G.add (G.neg g)) ?_ ?_ f
  · intro x; rw [← G.add_assoc, G.neg_add, G.zero_add]
  · intro x; rw [← G.add_assoc, G.add_neg, G.zero_add]

/-- Character orthogonality on any finite abelian group into a commutative domain:
if an additive character `χ` takes a value `χ x₀ ≠ 1`, its sum over the group is `0`. -/
theorem char_sum_eq_zero {R : Type} {n : Nat} (S : Scalars R) (hz : NoZeroDivisors S)
    (G : FinAbGroup n) (χ : Fin n → R)
    (hadd : ∀ a b, χ (G.add a b) = S.mul (χ a) (χ b))
    (x₀ : Fin n) (hx₀ : χ x₀ ≠ S.one) :
    sumFin S χ = S.zero := by
  have hshift : S.mul (χ x₀) (sumFin S χ) = sumFin S χ := by
    unfold sumFin
    rw [mul_sumList]
    have hc : sumList S (List.finRange n) (fun y => S.mul (χ x₀) (χ y)) =
        sumList S (List.finRange n) (fun y => χ (G.add x₀ y)) :=
      sumList_congr S _ (fun y _ => (hadd x₀ y).symm)
    rw [hc]
    exact sumFin_translate S G x₀ χ
  have hprod : S.mul (S.add (χ x₀) (S.neg S.one)) (sumFin S χ) = S.zero := by
    rw [add_mul, hshift, S.mul_comm (S.neg S.one), mul_neg_one, S.add_neg]
  rcases hz _ _ hprod with h1 | h2
  · exact absurd ((sub_eq_zero_iff S).mp h1) hx₀
  · exact h2

/-- The sum of the trivial character over `Fin n` is `n` ones. -/
theorem char_sum_trivial {R : Type} {n : Nat} (S : Scalars R) (χ : Fin n → R)
    (h1 : ∀ x, χ x = S.one) :
    sumFin S χ = natMul S n := by
  unfold sumFin
  rw [sumList_congr S _ (fun x _ => h1 x), sumList_const_one, List.length_finRange]

/-- General finite-group Gauss-sum modulus identity (direct core-Lean port of GRH's
`GaussSumModulusOfLattice.gauss_abs`):
for any finite abelian group `G` on `Fin n`, quadratic phase `F : Fin n → R` with
`F (y + w) = F y · F w · B y w`, `F y · star (F y) = 1`, bilinear character `B`, and
radical predicate `isRad` certifying `{w | ∀ y, B y w = 1}` on which `F w = 1`,
`normSq (∑ F) = |G| · |rad(B)|`. -/
theorem gauss_abs_radical {R : Type} {n : Nat} (S : StarScalars R)
    (hz : NoZeroDivisors S.toScalars) (G : FinAbGroup n)
    (F : Fin n → R) (B : Fin n → Fin n → R)
    (hF : ∀ y w, F (G.add y w) = S.mul (S.mul (F y) (F w)) (B y w))
    (hn : ∀ y, S.mul (F y) (S.star (F y)) = S.one)
    (hB : ∀ w y y', B (G.add y y') w = S.mul (B y w) (B y' w))
    (h1 : ∀ w, (∀ y, B y w = S.one) → F w = S.one)
    (isRad : Fin n → Bool)
    (hRad_true : ∀ w, isRad w = true → ∀ y, B y w = S.one)
    (hRad_false : ∀ w, isRad w = false → ∃ y, B y w ≠ S.one) :
    normSq S (sumFin S.toScalars F) =
      S.mul (natMul S.toScalars n) (natMul S.toScalars ((List.finRange n).filter isRad).length) := by
  unfold normSq
  -- Step 1: expand (∑ y, F y) * star (∑ z, F z) = ∑ z, ∑ y, F y * star (F z)
  have e1 : S.mul (sumFin S.toScalars F) (S.star (sumFin S.toScalars F)) =
      sumFin S.toScalars (fun z => sumFin S.toScalars (fun y => S.mul (F y) (S.star (F z)))) := by
    unfold sumFin
    rw [star_sumList, mul_sumList]
    refine sumList_congr S.toScalars _ (fun z _ => ?_)
    rw [S.mul_comm, mul_sumList]
    exact sumList_congr S.toScalars _ (fun y _ => S.mul_comm _ _)
  -- Step 2: shift inner sum y ↦ z + w and simplify F (z + w) * star (F z) = F w * B z w
  have e2 : sumFin S.toScalars (fun z => sumFin S.toScalars (fun y => S.mul (F y) (S.star (F z)))) =
      sumFin S.toScalars (fun z => sumFin S.toScalars (fun w => S.mul (F w) (B z w))) := by
    unfold sumFin
    refine sumList_congr S.toScalars _ (fun z _ => ?_)
    have hsh := (sumFin_translate S.toScalars G z (fun y => S.mul (F y) (S.star (F z)))).symm
    rw [show sumList S.toScalars (List.finRange n) (fun y => S.mul (F y) (S.star (F z))) =
      sumFin S.toScalars (fun y => S.mul (F y) (S.star (F z))) from rfl, hsh]
    unfold sumFin
    refine sumList_congr S.toScalars _ (fun w _ => ?_)
    rw [hF z w]
    -- ((F z * F w) * B z w) * star (F z) = F w * B z w
    calc S.mul (S.mul (S.mul (F z) (F w)) (B z w)) (S.star (F z))
        = S.mul (S.mul (F z) (S.star (F z))) (S.mul (F w) (B z w)) := by
            rw [S.mul_assoc (F z) (F w) (B z w),
                S.mul_comm (S.mul (F z) (S.mul (F w) (B z w))) (S.star (F z)),
                ← S.mul_assoc (S.star (F z)) (F z) (S.mul (F w) (B z w)),
                S.mul_comm (S.star (F z)) (F z)]
      _ = S.mul S.one (S.mul (F w) (B z w)) := by rw [hn z]
      _ = S.mul (F w) (B z w) := one_mul S.toScalars _
  -- Step 3: swap sums and factor F w out
  have e3 : sumFin S.toScalars (fun z => sumFin S.toScalars (fun w => S.mul (F w) (B z w))) =
      sumFin S.toScalars (fun w => S.mul (F w) (sumFin S.toScalars (fun z => B z w))) := by
    unfold sumFin
    rw [sumList_comm]
    exact sumList_congr S.toScalars _ (fun w _ => (mul_sumList S.toScalars (F w) _ _).symm)
  -- Step 4: evaluate each inner character sum via isRad
  have e4 : sumFin S.toScalars (fun w => S.mul (F w) (sumFin S.toScalars (fun z => B z w))) =
      sumFin S.toScalars (fun w => if isRad w then natMul S.toScalars n else S.zero) := by
    unfold sumFin
    refine sumList_congr S.toScalars _ (fun w _ => ?_)
    cases hr : isRad w with
    | true =>
      have hall := hRad_true w hr
      have hsum : sumList S.toScalars (List.finRange n) (fun z => B z w) = natMul S.toScalars n :=
        char_sum_trivial S.toScalars (fun z => B z w) hall
      rw [hsum, h1 w hall, one_mul]
      simp only [ite_true]
    | false =>
      have ⟨y₀, hy₀⟩ := hRad_false w hr
      have hsum : sumList S.toScalars (List.finRange n) (fun z => B z w) = S.zero :=
        char_sum_eq_zero S.toScalars hz G (fun z => B z w) (hB w) y₀ hy₀
      rw [hsum, mul_zero]
      simp only [Bool.false_eq_true, ite_false]
  rw [e1, e2, e3, e4]
  unfold sumFin
  rw [sumList_filter_ite, S.mul_comm]

/-- Nondegenerate specialization of `gauss_abs_radical`: when `rad(B) = {0}` and `F 0 = 1`,
`normSq (∑ F) = |G|`. -/
theorem gauss_abs_nondeg {R : Type} {n : Nat} (S : StarScalars R)
    (hz : NoZeroDivisors S.toScalars) (G : FinAbGroup n)
    (F : Fin n → R) (B : Fin n → Fin n → R)
    (hF : ∀ y w, F (G.add y w) = S.mul (S.mul (F y) (F w)) (B y w))
    (hn : ∀ y, S.mul (F y) (S.star (F y)) = S.one)
    (hB : ∀ w y y', B (G.add y y') w = S.mul (B y w) (B y' w))
    (hB0 : ∀ y, B y G.zero = S.one)
    (hF0 : F G.zero = S.one)
    (hnondeg : ∀ w, w ≠ G.zero → ∃ y, B y w ≠ S.one) :
    normSq S (sumFin S.toScalars F) = natMul S.toScalars n := by
  have hrad := gauss_abs_radical S hz G F B hF hn hB
    (fun w hall => by
      by_cases hw : w = G.zero
      · subst hw; exact hF0
      · have ⟨y, hy⟩ := hnondeg w hw; exact absurd (hall y) hy)
    (fun w => decide (w = G.zero))
    (fun w hw y => by
      have heq : w = G.zero := of_decide_eq_true hw
      subst heq; exact hB0 y)
    (fun w hw => hnondeg w (of_decide_eq_false hw))
  rw [hrad, filter_eq_length_one G.zero, natMul_one, S.mul_one]

/-! ### Layer 2: Odd finite fields `FinField q` and quadratic Gauss-sum norm (`OWE-3123`) -/

/-- A finite field of odd characteristic on `Fin q` (covers every odd prime power `q = p^k`). -/
structure FinField (q : Nat) extends FinAbGroup q where
  one : Fin q
  mul : Fin q → Fin q → Fin q
  inv : Fin q → Fin q
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  two_ne_zero : add one one ≠ zero

namespace FinField

variable {q : Nat} (F : FinField q)

def sub (a b : Fin q) : Fin q := F.add a (F.neg b)
def two : Fin q := F.add F.one F.one

theorem one_mul (a : Fin q) : F.mul F.one a = a := by
  rw [F.mul_comm, F.mul_one]

theorem add_right_cancel {a b c : Fin q} (h : F.add a c = F.add b c) : a = b := by
  have h' := congrArg (fun z => F.add z (F.neg c)) h
  simp only [F.add_assoc, F.add_neg, F.add_zero] at h'
  exact h'

theorem mul_zero (a : Fin q) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add F.zero (F.mul a F.zero) := by
    rw [← F.mul_add, F.add_zero, F.toFinAbGroup.zero_add]
  exact F.add_right_cancel h

theorem zero_mul (a : Fin q) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, F.mul_zero]

theorem add_mul (a b c : Fin q) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.mul_add, F.mul_comm c a, F.mul_comm c b]

theorem neg_unique {x a : Fin q} (h : F.add x a = F.zero) : x = F.neg a := by
  have h' : F.add x a = F.add (F.neg a) a := by rw [h, F.toFinAbGroup.neg_add]
  exact F.add_right_cancel h'

theorem mul_neg (a b : Fin q) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply F.neg_unique
  rw [← F.mul_add, F.add_comm, F.add_neg, F.mul_zero]

theorem neg_mul (a b : Fin q) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, F.mul_neg, F.mul_comm]

theorem neg_add_distrib (a b : Fin q) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm
  apply F.neg_unique
  rw [F.add_assoc, ← F.add_assoc (F.neg b) a b, F.add_comm (F.neg b) a, F.add_assoc a (F.neg b) b,
      F.toFinAbGroup.neg_add, F.add_zero, F.toFinAbGroup.neg_add]

theorem add_add_add_comm (x y u v : Fin q) :
    F.add (F.add x y) (F.add u v) = F.add (F.add x u) (F.add y v) := by
  rw [F.add_assoc x y (F.add u v), ← F.add_assoc y u v, F.add_comm y u,
      F.add_assoc u y v, ← F.add_assoc x u]

theorem mul_ne_zero {a b : Fin q} (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.mul a b ≠ F.zero := by
  intro hab
  have h1 : F.mul (F.mul a b) (F.inv b) = F.zero := by rw [hab, F.zero_mul]
  rw [F.mul_assoc, F.mul_inv_cancel b hb, F.mul_one] at h1
  exact ha h1

theorem sub_eq_zero_iff {a b : Fin q} : F.sub a b = F.zero ↔ a = b := by
  unfold sub
  constructor
  · intro h
    have h' : F.add a (F.neg b) = F.add b (F.neg b) := by rw [h, F.add_neg]
    exact F.add_right_cancel h'
  · intro h; subst h; exact F.add_neg a

theorem sub_self (a : Fin q) : F.sub a a = F.zero :=
  F.sub_eq_zero_iff.mpr rfl

theorem two_mul (a : Fin q) : F.mul F.two a = F.add a a := by
  unfold two; rw [F.add_mul, F.one_mul]

/-- Expansion of `a (y + w)² + b (y + w)` into `(a y² + b y) + (a w² + b w) + 2 a y w`. -/
theorem quad_expand (a b y w : Fin q) :
    F.add (F.mul a (F.mul (F.add y w) (F.add y w))) (F.mul b (F.add y w)) =
    F.add (F.add (F.add (F.mul a (F.mul y y)) (F.mul b y))
                 (F.add (F.mul a (F.mul w w)) (F.mul b w)))
          (F.mul (F.mul F.two a) (F.mul y w)) := by
  have hsq : F.mul (F.add y w) (F.add y w) =
      F.add (F.add (F.mul y y) (F.mul w w)) (F.mul F.two (F.mul y w)) := by
    rw [F.mul_add, F.add_mul, F.add_mul, F.mul_comm w y, F.two_mul]
    rw [F.add_assoc, ← F.add_assoc (F.mul y w) (F.mul y w) (F.mul w w),
        F.add_comm (F.add (F.mul y w) (F.mul y w)) (F.mul w w), ← F.add_assoc]
  rw [hsq, F.mul_add, F.mul_add, F.mul_add, ← F.mul_assoc a F.two, F.mul_comm a F.two]
  rw [F.add_assoc, F.add_comm (F.mul (F.mul F.two a) (F.mul y w)), ← F.add_assoc,
      F.add_add_add_comm]

theorem quad_diff (a a' b b' x : Fin q) :
    F.add (F.add (F.mul a (F.mul x x)) (F.mul b x))
          (F.neg (F.add (F.mul a' (F.mul x x)) (F.mul b' x))) =
    F.add (F.mul (F.sub a a') (F.mul x x)) (F.mul (F.sub b b') x) := by
  rw [F.neg_add_distrib]
  unfold sub
  rw [F.add_mul, F.add_mul, F.neg_mul, F.neg_mul, F.add_add_add_comm]

end FinField

/-- A nontrivial star-compatible additive character `ψ : F → R` (`star (ψ t) = ψ (-t)`). -/
structure StarAddChar {q : Nat} {R : Type} (F : FinField q) (S : StarScalars R) where
  val : Fin q → R
  map_zero : val F.zero = S.one
  map_add : ∀ x y, val (F.add x y) = S.mul (val x) (val y)
  star_eq_neg : ∀ x, S.star (val x) = val (F.neg x)
  nontrivial_witness : Fin q
  nontrivial_ne_one : val nontrivial_witness ≠ S.one

theorem StarAddChar.mul_star {q : Nat} {R : Type} {F : FinField q} {S : StarScalars R}
    (ψ : StarAddChar F S) (x : Fin q) :
    S.mul (ψ.val x) (S.star (ψ.val x)) = S.one := by
  rw [ψ.star_eq_neg, ← ψ.map_add, F.add_neg, ψ.map_zero]

/-- Linear character sum vanishes for every `c ≠ 0` on `FinField q`. -/
theorem linear_char_sum_eq_zero {q : Nat} {R : Type} {F : FinField q} {S : StarScalars R}
    (hz : NoZeroDivisors S.toScalars) (ψ : StarAddChar F S)
    {c : Fin q} (hc : c ≠ F.zero) :
    sumFin S.toScalars (fun x => ψ.val (F.mul c x)) = S.zero := by
  refine char_sum_eq_zero S.toScalars hz F.toFinAbGroup (fun x => ψ.val (F.mul c x))
    (fun a b => by rw [F.mul_add, ψ.map_add])
    (F.mul (F.inv c) ψ.nontrivial_witness) ?_
  rw [← F.mul_assoc, F.mul_inv_cancel c hc, F.one_mul]
  exact ψ.nontrivial_ne_one

/-- Linear character sum at `c = 0` equals `q` ones. -/
theorem linear_char_sum_zero {q : Nat} {R : Type} {F : FinField q} {S : StarScalars R}
    (ψ : StarAddChar F S) :
    sumFin S.toScalars (fun x => ψ.val (F.mul F.zero x)) = natMul S.toScalars q := by
  apply char_sum_trivial S.toScalars
  intro x; rw [F.zero_mul, ψ.map_zero]

/-- Quadratic Gauss sum `G(a, b) = ∑_{x ∈ F} ψ(a x² + b x)` over `FinField q`. -/
def quadGaussSum {q : Nat} {R : Type} (F : FinField q) (S : StarScalars R)
    (ψ : StarAddChar F S) (a b : Fin q) : R :=
  sumFin S.toScalars (fun x => ψ.val (F.add (F.mul a (F.mul x x)) (F.mul b x)))

/-- Prime-power quadratic Gauss-sum norm law (OWE-3123 prime-power half & OWE-3003 lemma):
for any odd finite field `F` of size `q`, any `a ≠ 0`, and any `b`,
`normSq (∑_x ψ(a x² + b x)) = q`. -/
theorem quad_gauss_norm_sq {q : Nat} {R : Type} {F : FinField q} {S : StarScalars R}
    (hz : NoZeroDivisors S.toScalars) (ψ : StarAddChar F S)
    {a : Fin q} (ha : a ≠ F.zero) (b : Fin q) :
    normSq S (quadGaussSum F S ψ a b) = natMul S.toScalars q := by
  unfold quadGaussSum
  let ph : Fin q → R := fun x => ψ.val (F.add (F.mul a (F.mul x x)) (F.mul b x))
  let B : Fin q → Fin q → R := fun y w => ψ.val (F.mul (F.mul F.two a) (F.mul y w))
  refine gauss_abs_nondeg S hz F.toFinAbGroup ph B ?_ ?_ ?_ ?_ ?_ ?_
  · intro y w
    show ψ.val (F.add (F.mul a (F.mul (F.add y w) (F.add y w))) (F.mul b (F.add y w))) = _
    rw [F.quad_expand, ψ.map_add, ψ.map_add]
  · intro y; exact ψ.mul_star _
  · intro w y y'
    show ψ.val (F.mul (F.mul F.two a) (F.mul (F.add y y') w)) = _
    rw [F.add_mul, F.mul_add, ψ.map_add]
  · intro y
    show ψ.val (F.mul (F.mul F.two a) (F.mul y F.zero)) = S.one
    rw [F.mul_zero, F.mul_zero, ψ.map_zero]
  · show ψ.val (F.add (F.mul a (F.mul F.zero F.zero)) (F.mul b F.zero)) = S.one
    rw [F.mul_zero, F.mul_zero, F.mul_zero, F.add_zero, ψ.map_zero]
  · intro w hw
    have h2a : F.mul F.two a ≠ F.zero := F.mul_ne_zero F.two_ne_zero ha
    have h2aw : F.mul (F.mul F.two a) w ≠ F.zero := F.mul_ne_zero h2a hw
    refine ⟨F.mul (F.inv (F.mul (F.mul F.two a) w)) ψ.nontrivial_witness, ?_⟩
    show ψ.val (F.mul (F.mul F.two a)
      (F.mul (F.mul (F.inv (F.mul (F.mul F.two a) w)) ψ.nontrivial_witness) w)) ≠ S.one
    have hsimp : F.mul (F.mul F.two a)
        (F.mul (F.mul (F.inv (F.mul (F.mul F.two a) w)) ψ.nontrivial_witness) w) =
        ψ.nontrivial_witness := by
      rw [F.mul_comm (F.mul (F.inv _) ψ.nontrivial_witness) w,
          ← F.mul_assoc (F.mul F.two a) w,
          ← F.mul_assoc (F.mul (F.mul F.two a) w) (F.inv _),
          F.mul_inv_cancel _ h2aw, F.one_mul]
    rw [hsimp]
    exact ψ.nontrivial_ne_one

/-! ### Layer 3: Odd-characteristic MUB theorem (`OWE-3003`) -/

/-- Star inner product `⟨u, v⟩ = ∑_{x ∈ F} u(x) · star (v(x))`. -/
def inner {q : Nat} {R : Type} (S : StarScalars R) (u v : Fin q → R) : R :=
  sumFin S.toScalars (fun x => S.mul (u x) (S.star (v x)))

/-- Standard computational basis vector `e_y`. -/
def stdBasis {q : Nat} {R : Type} (S : StarScalars R) (y : Fin q) : Fin q → R :=
  fun x => if x = y then S.one else S.zero

/-- Quadratic chirp basis vector `v_{a,b}(x) = ψ(a x² + b x)`. -/
def chirpVec {q : Nat} {R : Type} (F : FinField q) (S : StarScalars R)
    (ψ : StarAddChar F S) (a b : Fin q) : Fin q → R :=
  fun x => ψ.val (F.add (F.mul a (F.mul x x)) (F.mul b x))

/-- Computational basis `{e_y}` is orthonormal (norm `1`). -/
theorem std_inner {q : Nat} {R : Type} (S : StarScalars R) (y y' : Fin q) :
    inner S (stdBasis S y) (stdBasis S y') = if y = y' then S.one else S.zero := by
  unfold inner stdBasis
  rw [sumFin_single S.toScalars y]
  · by_cases h : y = y'
    · subst h; simp only [ite_true, S.star_one, S.mul_one]
    · simp only [h, ite_true, ite_false, S.star_zero, mul_zero]
  · intro x hx
    simp only [hx, ite_false, zero_mul]

/-- Within each chirp basis `a`, vectors `{v_{a,b}}_b` are orthogonal with squared norm `q`. -/
theorem chirp_inner_same_basis {q : Nat} {R : Type} {F : FinField q} {S : StarScalars R}
    (hz : NoZeroDivisors S.toScalars) (ψ : StarAddChar F S) (a b b' : Fin q) :
    inner S (chirpVec F S ψ a b) (chirpVec F S ψ a b') =
      if b = b' then natMul S.toScalars q else S.zero := by
  unfold inner chirpVec
  have hrewrite : sumFin S.toScalars (fun x =>
      S.mul (ψ.val (F.add (F.mul a (F.mul x x)) (F.mul b x)))
            (S.star (ψ.val (F.add (F.mul a (F.mul x x)) (F.mul b' x))))) =
      sumFin S.toScalars (fun x => ψ.val (F.mul (F.sub b b') x)) := by
    unfold sumFin
    refine sumList_congr S.toScalars _ (fun x _ => ?_)
    rw [ψ.star_eq_neg, ← ψ.map_add, F.quad_diff, F.sub_self, F.zero_mul, F.toFinAbGroup.zero_add]
  rw [hrewrite]
  by_cases hbb' : b = b'
  · subst hbb'
    simp only [ite_true, F.sub_self]
    exact linear_char_sum_zero ψ
  · simp only [hbb', ite_false]
    exact linear_char_sum_eq_zero hz ψ (fun h0 => hbb' (F.sub_eq_zero_iff.mp h0))

/-- Standard basis vs. any chirp basis: `|⟨e_y, v_{a,b}⟩|² = 1`, hence
`|⟨e_y, v_{a,b}⟩|² · q = |e_y|² · |v_{a,b}|²`. -/
theorem mub_std_chirp {q : Nat} {R : Type} {F : FinField q} {S : StarScalars R}
    (ψ : StarAddChar F S) (y a b : Fin q) :
    normSq S (inner S (stdBasis S y) (chirpVec F S ψ a b)) = S.one ∧
    S.mul (normSq S (inner S (stdBasis S y) (chirpVec F S ψ a b))) (natMul S.toScalars q) =
      S.mul (inner S (stdBasis S y) (stdBasis S y))
            (inner S (chirpVec F S ψ a b) (chirpVec F S ψ a b)) := by
  have hval : inner S (stdBasis S y) (chirpVec F S ψ a b) =
      S.star (ψ.val (F.add (F.mul a (F.mul y y)) (F.mul b y))) := by
    unfold inner stdBasis chirpVec
    rw [sumFin_single S.toScalars y]
    · simp only [ite_true, one_mul]
    · intro x hx; simp only [hx, ite_false, zero_mul]
  have hns : normSq S (inner S (stdBasis S y) (chirpVec F S ψ a b)) = S.one := by
    rw [hval]
    unfold normSq
    rw [ψ.star_eq_neg, ψ.mul_star]
  refine ⟨hns, ?_⟩
  rw [hns, std_inner S y y, if_pos rfl, one_mul, one_mul]
  -- inner (chirpVec a b) (chirpVec a b) = q ones (directly, without even needing hz!)
  unfold inner chirpVec
  have h1 : ∀ x : Fin q, S.mul (ψ.val (F.add (F.mul a (F.mul x x)) (F.mul b x)))
      (S.star (ψ.val (F.add (F.mul a (F.mul x x)) (F.mul b x)))) = S.one := fun x => ψ.mul_star _
  exact (char_sum_trivial S.toScalars _ h1).symm

/-- Across any two distinct chirp bases (`a ≠ a'`): `|⟨v_{a,b}, v_{a',b'}⟩|² = q`, hence
`|⟨v_{a,b}, v_{a',b'}⟩|² · q = |v_{a,b}|² · |v_{a',b'}|²`. -/
theorem mub_chirp_chirp {q : Nat} {R : Type} {F : FinField q} {S : StarScalars R}
    (hz : NoZeroDivisors S.toScalars) (ψ : StarAddChar F S)
    {a a' : Fin q} (haa' : a ≠ a') (b b' : Fin q) :
    normSq S (inner S (chirpVec F S ψ a b) (chirpVec F S ψ a' b')) = natMul S.toScalars q ∧
    S.mul (normSq S (inner S (chirpVec F S ψ a b) (chirpVec F S ψ a' b'))) (natMul S.toScalars q) =
      S.mul (inner S (chirpVec F S ψ a b) (chirpVec F S ψ a b))
            (inner S (chirpVec F S ψ a' b') (chirpVec F S ψ a' b')) := by
  have hinner : inner S (chirpVec F S ψ a b) (chirpVec F S ψ a' b') =
      quadGaussSum F S ψ (F.sub a a') (F.sub b b') := by
    unfold inner chirpVec quadGaussSum sumFin
    refine sumList_congr S.toScalars _ (fun x _ => ?_)
    rw [ψ.star_eq_neg, ← ψ.map_add, F.quad_diff]
  have hns : normSq S (inner S (chirpVec F S ψ a b) (chirpVec F S ψ a' b')) =
      natMul S.toScalars q := by
    rw [hinner]
    exact quad_gauss_norm_sq hz ψ (fun h0 => haa' (F.sub_eq_zero_iff.mp h0)) (F.sub b b')
  refine ⟨hns, ?_⟩
  rw [hns, chirp_inner_same_basis hz ψ a b b, chirp_inner_same_basis hz ψ a' b' b',
      if_pos rfl, if_pos rfl]

/-- Standard family `{e_y}` spans `Fin q → R` over any `StarScalars R`. -/
theorem std_basis_expansion {q : Nat} {R : Type} (S : StarScalars R) (v : Fin q → R) (x : Fin q) :
    sumFin S.toScalars (fun y => S.mul (v y) (stdBasis S y x)) = v x := by
  unfold stdBasis
  rw [sumFin_single S.toScalars x]
  · simp only [ite_true, S.mul_one]
  · intro y hy
    have hne : x ≠ y := fun h => hy h.symm
    simp only [hne, ite_false, mul_zero]

/-- Coordinates in the standard family `{e_y}` are unique over any `StarScalars R`. -/
theorem std_basis_unique {q : Nat} {R : Type} (S : StarScalars R) (v c : Fin q → R)
    (hrep : ∀ x : Fin q, sumFin S.toScalars (fun y => S.mul (c y) (stdBasis S y x)) = v x)
    (y : Fin q) : c y = v y := by
  have hx := hrep y
  rw [std_basis_expansion S c y] at hx
  exact hx

/-- Scaled reconstruction (Parseval spanning identity) for each chirp family `a ∈ F`,
holding over every commutative involutive domain (`StarScalars R`, `NoZeroDivisors`)
without requiring `q` to be invertible in `R`:
`∑_b ⟨v, v_{a,b}⟩ v_{a,b}(x) = q · v(x)`. -/
theorem chirp_scaled_expansion {q : Nat} {R : Type} {F : FinField q} {S : StarScalars R}
    (hz : NoZeroDivisors S.toScalars) (ψ : StarAddChar F S) (a : Fin q)
    (v : Fin q → R) (x : Fin q) :
    sumFin S.toScalars (fun b =>
      S.mul (inner S v (chirpVec F S ψ a b)) (chirpVec F S ψ a b x)) =
      S.mul (natMul S.toScalars q) (v x) := by
  unfold inner chirpVec sumFin
  have hpush : sumList S.toScalars (List.finRange q) (fun b =>
      S.mul (sumList S.toScalars (List.finRange q) (fun y =>
        S.mul (v y) (S.star (ψ.val (F.add (F.mul a (F.mul y y)) (F.mul b y))))))
        (ψ.val (F.add (F.mul a (F.mul x x)) (F.mul b x)))) =
      sumList S.toScalars (List.finRange q) (fun b =>
        sumList S.toScalars (List.finRange q) (fun y =>
          S.mul (S.mul (v y) (ψ.val (F.mul a (F.sub (F.mul x x) (F.mul y y)))))
                (ψ.val (F.mul (F.sub x y) b)))) := by
    refine sumList_congr S.toScalars _ (fun b _ => ?_)
    rw [S.mul_comm, mul_sumList]
    refine sumList_congr S.toScalars _ (fun y _ => ?_)
    have hphase : S.mul (ψ.val (F.add (F.mul a (F.mul x x)) (F.mul b x)))
        (S.star (ψ.val (F.add (F.mul a (F.mul y y)) (F.mul b y)))) =
        S.mul (ψ.val (F.mul a (F.sub (F.mul x x) (F.mul y y))))
              (ψ.val (F.mul (F.sub x y) b)) := by
      rw [ψ.star_eq_neg, ← ψ.map_add, ← ψ.map_add]
      congr 1
      unfold FinField.sub
      rw [F.neg_add_distrib, F.add_add_add_comm, ← F.mul_neg a (F.mul y y), ← F.mul_neg b y,
          ← F.mul_add, ← F.mul_add, F.mul_comm b (F.add x (F.neg y))]
    calc
      S.mul (ψ.val (F.add (F.mul a (F.mul x x)) (F.mul b x)))
            (S.mul (v y) (S.star (ψ.val (F.add (F.mul a (F.mul y y)) (F.mul b y)))))
          = S.mul (v y) (S.mul (ψ.val (F.add (F.mul a (F.mul x x)) (F.mul b x)))
              (S.star (ψ.val (F.add (F.mul a (F.mul y y)) (F.mul b y))))) := by
            rw [← S.mul_assoc, S.mul_comm (ψ.val _) (v y), S.mul_assoc]
      _ = S.mul (v y) (S.mul (ψ.val (F.mul a (F.sub (F.mul x x) (F.mul y y))))
              (ψ.val (F.mul (F.sub x y) b))) := by rw [hphase]
      _ = S.mul (S.mul (v y) (ψ.val (F.mul a (F.sub (F.mul x x) (F.mul y y)))))
              (ψ.val (F.mul (F.sub x y) b)) := (S.mul_assoc _ _ _).symm
  rw [hpush, sumList_comm]
  have hfactor : sumList S.toScalars (List.finRange q) (fun y =>
      sumList S.toScalars (List.finRange q) (fun b =>
        S.mul (S.mul (v y) (ψ.val (F.mul a (F.sub (F.mul x x) (F.mul y y)))))
              (ψ.val (F.mul (F.sub x y) b)))) =
      sumList S.toScalars (List.finRange q) (fun y =>
        S.mul (S.mul (v y) (ψ.val (F.mul a (F.sub (F.mul x x) (F.mul y y)))))
              (sumFin S.toScalars (fun b => ψ.val (F.mul (F.sub x y) b)))) := by
    refine sumList_congr S.toScalars _ (fun y _ => ?_)
    exact (mul_sumList S.toScalars _ (List.finRange q) _).symm
  rw [hfactor]
  change sumFin S.toScalars (fun y =>
    S.mul (S.mul (v y) (ψ.val (F.mul a (F.sub (F.mul x x) (F.mul y y)))))
          (sumFin S.toScalars (fun b => ψ.val (F.mul (F.sub x y) b)))) = _
  rw [sumFin_single S.toScalars x]
  · rw [F.sub_self, F.sub_self, F.mul_zero, ψ.map_zero, S.mul_one, linear_char_sum_zero ψ, S.mul_comm]
  · intro y hy
    have hne : F.sub x y ≠ F.zero := fun h0 => hy (F.sub_eq_zero_iff.mp h0).symm
    rw [linear_char_sum_eq_zero hz ψ hne, mul_zero]

/-- Inner product of an `R`-linear combination of chirps with a chirp `v_{a,b₀}` extracts
`q · c(b₀)`. -/
theorem inner_chirp_lincomb {q : Nat} {R : Type} {F : FinField q} {S : StarScalars R}
    (hz : NoZeroDivisors S.toScalars) (ψ : StarAddChar F S) (a : Fin q)
    (c : Fin q → R) (b₀ : Fin q) :
    inner S (fun x => sumFin S.toScalars (fun b => S.mul (c b) (chirpVec F S ψ a b x)))
            (chirpVec F S ψ a b₀) =
      S.mul (c b₀) (natMul S.toScalars q) := by
  unfold inner sumFin
  have hpush : sumList S.toScalars (List.finRange q) (fun x =>
      S.mul (sumList S.toScalars (List.finRange q) (fun b => S.mul (c b) (chirpVec F S ψ a b x)))
            (S.star (chirpVec F S ψ a b₀ x))) =
      sumList S.toScalars (List.finRange q) (fun x =>
        sumList S.toScalars (List.finRange q) (fun b =>
          S.mul (c b) (S.mul (chirpVec F S ψ a b x) (S.star (chirpVec F S ψ a b₀ x))))) := by
    refine sumList_congr S.toScalars _ (fun x _ => ?_)
    rw [S.mul_comm, mul_sumList]
    refine sumList_congr S.toScalars _ (fun b _ => ?_)
    rw [S.mul_comm, S.mul_assoc]
  rw [hpush, sumList_comm]
  have hfactor : sumList S.toScalars (List.finRange q) (fun b =>
      sumList S.toScalars (List.finRange q) (fun x =>
        S.mul (c b) (S.mul (chirpVec F S ψ a b x) (S.star (chirpVec F S ψ a b₀ x))))) =
      sumList S.toScalars (List.finRange q) (fun b =>
        S.mul (c b) (inner S (chirpVec F S ψ a b) (chirpVec F S ψ a b₀))) := by
    refine sumList_congr S.toScalars _ (fun b _ => ?_)
    exact (mul_sumList S.toScalars _ (List.finRange q) _).symm
  rw [hfactor]
  change sumFin S.toScalars (fun b =>
    S.mul (c b) (inner S (chirpVec F S ψ a b) (chirpVec F S ψ a b₀))) = _
  rw [sumFin_single S.toScalars b₀]
  · rw [chirp_inner_same_basis hz ψ a b₀ b₀, if_pos rfl]
  · intro b hb
    rw [chirp_inner_same_basis hz ψ a b b₀, if_neg hb, mul_zero]

/-- Linear independence of each chirp family `{v_{a,b}}_b` over `R`, provided `q ≠ 0` in `R`. -/
theorem chirp_linear_indep {q : Nat} {R : Type} {F : FinField q} {S : StarScalars R}
    (hz : NoZeroDivisors S.toScalars) (ψ : StarAddChar F S)
    (hq : natMul S.toScalars q ≠ S.zero) (a : Fin q)
    (c : Fin q → R)
    (hlin : ∀ x : Fin q,
      sumFin S.toScalars (fun b => S.mul (c b) (chirpVec F S ψ a b x)) = S.zero)
    (b₀ : Fin q) : c b₀ = S.zero := by
  have h0 : inner S (fun x => sumFin S.toScalars (fun b => S.mul (c b) (chirpVec F S ψ a b x)))
                    (chirpVec F S ψ a b₀) = S.zero := by
    unfold inner
    change sumList S.toScalars (List.finRange q) (fun x =>
        S.mul (sumFin S.toScalars (fun b => S.mul (c b) (chirpVec F S ψ a b x)))
              (S.star (chirpVec F S ψ a b₀ x))) = S.zero
    have hzero : sumList S.toScalars (List.finRange q) (fun x =>
        S.mul (sumFin S.toScalars (fun b => S.mul (c b) (chirpVec F S ψ a b x)))
              (S.star (chirpVec F S ψ a b₀ x))) =
        sumList S.toScalars (List.finRange q) (fun _ => S.zero) := by
      refine sumList_congr S.toScalars _ (fun x _ => ?_)
      rw [hlin x, zero_mul]
    rw [hzero, sumList_zero]
  rw [inner_chirp_lincomb hz ψ a c b₀] at h0
  rcases hz _ _ h0 with hc0 | hq0
  · exact hc0
  · exact absurd hq0 hq

/-- `R`-basis spanning theorem for each chirp family `{v_{a,b}}_b` under the explicit scalar
invertibility term `S.mul invQ (natMul q) = S.one` (e.g. after extending scalars to a field
where `q` is invertible). -/
theorem chirp_basis_expansion {q : Nat} {R : Type} {F : FinField q} {S : StarScalars R}
    (hz : NoZeroDivisors S.toScalars) (ψ : StarAddChar F S)
    (invQ : R) (hinvQ : S.mul invQ (natMul S.toScalars q) = S.one)
    (a : Fin q) (v : Fin q → R) (x : Fin q) :
    sumFin S.toScalars (fun b =>
      S.mul (S.mul invQ (inner S v (chirpVec F S ψ a b))) (chirpVec F S ψ a b x)) = v x := by
  have hscaled := congrArg (S.mul invQ) (chirp_scaled_expansion hz ψ a v x)
  rw [← S.mul_assoc, hinvQ, one_mul] at hscaled
  rw [← hscaled]
  unfold sumFin
  rw [mul_sumList]
  refine sumList_congr S.toScalars _ (fun b _ => ?_)
  exact S.mul_assoc invQ _ _

/-- Unique coordinates in each chirp family `{v_{a,b}}_b` under scalar invertibility of `q`. -/
theorem chirp_basis_unique {q : Nat} {R : Type} {F : FinField q} {S : StarScalars R}
    (hz : NoZeroDivisors S.toScalars) (ψ : StarAddChar F S)
    (invQ : R) (hinvQ : S.mul invQ (natMul S.toScalars q) = S.one)
    (a : Fin q) (v c : Fin q → R)
    (hrep : ∀ x : Fin q,
      sumFin S.toScalars (fun b => S.mul (c b) (chirpVec F S ψ a b x)) = v x)
    (b₀ : Fin q) :
    c b₀ = S.mul invQ (inner S v (chirpVec F S ψ a b₀)) := by
  have hinner : inner S (fun x => sumFin S.toScalars (fun b => S.mul (c b) (chirpVec F S ψ a b x)))
                        (chirpVec F S ψ a b₀) =
      inner S v (chirpVec F S ψ a b₀) := by
    unfold inner
    change sumList S.toScalars (List.finRange q) (fun x =>
        S.mul (sumFin S.toScalars (fun b => S.mul (c b) (chirpVec F S ψ a b x)))
              (S.star (chirpVec F S ψ a b₀ x))) =
      sumList S.toScalars (List.finRange q) (fun x =>
        S.mul (v x) (S.star (chirpVec F S ψ a b₀ x)))
    refine sumList_congr S.toScalars _ (fun x _ => ?_)
    rw [hrep x]
  rw [inner_chirp_lincomb hz ψ a c b₀] at hinner
  have hmul := congrArg (S.mul invQ) hinner
  rw [← S.mul_assoc, S.mul_comm invQ (c b₀), S.mul_assoc, hinvQ, S.mul_one] at hmul
  exact hmul

end PhaseKernels.FiniteFieldGaussNorm

/-! ### Fixtures: inhabited non-prime odd prime power `GF(9)` into `ℤ[ω]`, plus `ℤ/9` radical control -/
namespace FiniteFieldGaussNormFixture

open MassKeeping PhaseKernels.FiniteFieldGaussNorm

/-- Eisenstein integers `ℤ[ω]` (`ω² + ω + 1 = 0`), characteristic-zero star-domain. -/
structure Eisenstein where
  a : Int
  b : Int
  deriving DecidableEq

def eAdd (x y : Eisenstein) : Eisenstein := ⟨x.a + y.a, x.b + y.b⟩
def eNeg (x : Eisenstein) : Eisenstein := ⟨-x.a, -x.b⟩
def eMul (x y : Eisenstein) : Eisenstein :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def eStar (x : Eisenstein) : Eisenstein := ⟨x.a - x.b, -x.b⟩

def eisensteinStar : StarScalars Eisenstein where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add := eAdd
  mul := eMul
  neg := eNeg
  star := eStar
  add_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => by
    simp only [eAdd, Eisenstein.mk.injEq]; constructor <;> omega
  add_comm := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
    simp only [eAdd, Eisenstein.mk.injEq]; constructor <;> omega
  add_zero := fun ⟨a1, b1⟩ => by
    simp only [eAdd, Eisenstein.mk.injEq]; constructor <;> omega
  add_neg := fun ⟨a1, b1⟩ => by
    simp only [eAdd, eNeg, Eisenstein.mk.injEq]; constructor <;> omega
  mul_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => by
    simp only [eMul, Eisenstein.mk.injEq]
    constructor <;> (
      simp only [Int.mul_sub, Int.mul_add, Int.mul_comm, Int.mul_left_comm]
      omega)
  mul_comm := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
    simp only [eMul, Eisenstein.mk.injEq]
    exact ⟨by simp only [Int.mul_comm], by simp only [Int.mul_comm]; omega⟩
  mul_one := fun ⟨a1, b1⟩ => by
    simp only [eMul, Eisenstein.mk.injEq]; constructor <;> omega
  mul_add := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => by
    simp only [eMul, eAdd, Eisenstein.mk.injEq]
    constructor <;> (simp only [Int.mul_add]; omega)
  star_zero := by rfl
  star_one := by rfl
  star_add := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
    simp only [eStar, eAdd, Eisenstein.mk.injEq]; constructor <;> omega
  star_mul := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
    simp only [eStar, eMul, Eisenstein.mk.injEq]
    constructor <;> (
      simp only [Int.mul_sub, Int.mul_neg, Int.neg_neg, Int.mul_comm]
      omega)

def eNorm (x : Eisenstein) : Int := x.a * x.a - x.a * x.b + x.b * x.b

theorem eNorm_mul (x y : Eisenstein) :
    eNorm (eMul x y) = eNorm x * eNorm y := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  simp only [eNorm, eMul, Int.mul_sub, Int.mul_add, Int.mul_comm, Int.mul_left_comm]
  omega

theorem sq_nonneg_int (t : Int) : 0 ≤ t * t := by
  if h : 0 ≤ t then
    exact Int.mul_nonneg h h
  else
    have h2 : 0 ≤ -t := by omega
    have h3 : (-t) * (-t) = t * t := Int.neg_mul_neg t t
    rw [← h3]
    exact Int.mul_nonneg h2 h2

theorem sq_eq_zero_int (t : Int) (h : t * t = 0) : t = 0 := by
  if ht : t = 0 then
    exact ht
  else
    have hpos : 0 < t * t := by
      if hp : 0 < t then
        exact Int.mul_pos hp hp
      else
        have hn : 0 < -t := by omega
        have heq : (-t) * (-t) = t * t := Int.neg_mul_neg t t
        rw [← heq]
        exact Int.mul_pos hn hn
    omega

theorem eNorm_eq_zero_iff (x : Eisenstein) :
    eNorm x = 0 ↔ x = ⟨0, 0⟩ := by
  cases x with | mk a b =>
  simp only [eNorm, Eisenstein.mk.injEq]
  constructor
  · intro h
    have hexp : (2 * a - b) * (2 * a - b) = 4 * (a * a) - 4 * (a * b) + b * b := by
      have h1 : (2 * a - b) * (2 * a - b) =
          (2 * a) * (2 * a) - (2 * a) * b - (b * (2 * a) - b * b) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have h2 : (2 * a) * (2 * a) = 4 * (a * a) := by
        rw [Int.mul_assoc, Int.mul_left_comm a 2 a, ← Int.mul_assoc]; rfl
      have h3 : (2 * a) * b = 2 * (a * b) := Int.mul_assoc 2 a b
      have h4 : b * (2 * a) = 2 * (a * b) := by rw [Int.mul_comm b, Int.mul_assoc]
      omega
    have h4 : (2 * a - b) * (2 * a - b) + 3 * (b * b) = 4 * (a * a - a * b + b * b) := by
      omega
    rw [h] at h4
    have hs1 : 0 ≤ (2 * a - b) * (2 * a - b) := sq_nonneg_int (2 * a - b)
    have hs2 : 0 ≤ b * b := sq_nonneg_int b
    have hb2 : b * b = 0 := by omega
    have hb : b = 0 := sq_eq_zero_int b hb2
    subst hb
    have ha2 : a * a = 0 := by omega
    have ha : a = 0 := sq_eq_zero_int a ha2
    exact ⟨ha, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem eisenstein_nzd : NoZeroDivisors eisensteinStar.toScalars := by
  intro x y hxy
  have hxy' : eMul x y = ⟨0, 0⟩ := hxy
  have hn : eNorm x * eNorm y = 0 := by
    rw [← eNorm_mul, hxy']; rfl
  rcases Int.mul_eq_zero.mp hn with hx | hy
  · left; exact (eNorm_eq_zero_iff x).mp hx
  · right; exact (eNorm_eq_zero_iff y).mp hy

/-- Explicit odd prime-power field `GF(9) = 𝔽₃[i]` (`i² = -1`) encoded on `Fin 9` via
`x = u + 3 * v` (`u, v ∈ {0, 1, 2}`). -/
def gf9Add (x y : Fin 9) : Fin 9 :=
  ⟨(x.val % 3 + y.val % 3) % 3 + 3 * ((x.val / 3 + y.val / 3) % 3), by omega⟩

def gf9Neg (x : Fin 9) : Fin 9 :=
  ⟨(3 - x.val % 3) % 3 + 3 * ((3 - x.val / 3) % 3), by omega⟩

def gf9Mul (x y : Fin 9) : Fin 9 :=
  let u1 := x.val % 3; let v1 := x.val / 3
  let u2 := y.val % 3; let v2 := y.val / 3
  ⟨((u1 * u2 + 2 * (v1 * v2)) % 3) + 3 * ((u1 * v2 + v1 * u2) % 3), by omega⟩

def gf9Inv (x : Fin 9) : Fin 9 :=
  let u := x.val % 3; let v := x.val / 3
  let n := (u * u + v * v) % 3
  -- in F_3*, n⁻¹ = n
  ⟨((u * n) % 3) + 3 * (((3 - v) * n) % 3), by omega⟩

def gf9Field : FinField 9 where
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add := gf9Add
  neg := gf9Neg
  mul := gf9Mul
  inv := gf9Inv
  add_assoc := by decide
  add_comm := by decide
  add_zero := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  mul_one := by decide
  mul_add := by decide
  one_ne_zero := by decide
  mul_inv_cancel := by decide
  two_ne_zero := by decide

/-- Nontrivial star-compatible additive character `ψ(u + v i) = ω^u` from `GF(9)` into `ℤ[ω]`. -/
def omegaPow (u : Nat) : Eisenstein :=
  match u % 3 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | _ => ⟨-1, -1⟩

def gf9Char : StarAddChar gf9Field eisensteinStar where
  val := fun x => omegaPow (x.val % 3)
  map_zero := by decide
  map_add := by decide
  star_eq_neg := by decide
  nontrivial_witness := ⟨1, by omega⟩
  nontrivial_ne_one := by decide

/-- The terms of `quad_gauss_norm_sq` and `mub_chirp_chirp` are jointly inhabited at `q = 9`
in characteristic zero (`GF(9) → ℤ[ω]`). -/
theorem gf9_gauss_norm_example :
    normSq eisensteinStar (quadGaussSum gf9Field eisensteinStar gf9Char ⟨4, by omega⟩ ⟨2, by omega⟩) =
      natMul eisensteinStar.toScalars 9 :=
  quad_gauss_norm_sq eisenstein_nzd gf9Char (by decide) ⟨2, by omega⟩

theorem gf9_mub_example :
    normSq eisensteinStar
      (inner eisensteinStar (chirpVec gf9Field eisensteinStar gf9Char ⟨1, by omega⟩ ⟨0, by omega⟩)
                            (chirpVec gf9Field eisensteinStar gf9Char ⟨4, by omega⟩ ⟨5, by omega⟩)) =
      natMul eisensteinStar.toScalars 9 :=
  (mub_chirp_chirp eisenstein_nzd gf9Char (by decide) ⟨0, by omega⟩ ⟨5, by omega⟩).1

/-- Reduction homomorphism `ℤ[ω] → 𝔽₃` sending `ω ↦ 1`, i.e. `a + b ω ↦ (a + b) mod 3`. -/
def eMod3 (z : Eisenstein) : Fin 3 :=
  ⟨((z.a + z.b) % 3).toNat, by
    have hlt := Int.emod_lt_of_pos (z.a + z.b) (by omega : (0 : Int) < 3)
    have hnn := Int.emod_nonneg (z.a + z.b) (by omega : (3 : Int) ≠ 0)
    omega⟩

def sumListFin3 {α : Type} : List α → (α → Fin 3) → Fin 3
  | [], _ => 0
  | a :: t, f => f a + sumListFin3 t f

theorem eMod3_add (x y : Eisenstein) :
    eMod3 (eAdd x y) = eMod3 x + eMod3 y := by
  apply Fin.ext
  have hnx := Int.emod_nonneg (x.a + x.b) (by omega : (3 : Int) ≠ 0)
  have hny := Int.emod_nonneg (y.a + y.b) (by omega : (3 : Int) ≠ 0)
  have htx := Int.toNat_of_nonneg hnx
  have hty := Int.toNat_of_nonneg hny
  have hsum : (eAdd x y).a + (eAdd x y).b = (x.a + x.b) + (y.a + y.b) := by
    simp only [eAdd]; omega
  have h1 : (((eAdd x y).a + (eAdd x y).b) % 3) =
      (((x.a + x.b) % 3) + ((y.a + y.b) % 3)) % 3 := by
    rw [hsum, Int.add_emod]
  have h2 : (((eMod3 x).val + (eMod3 y).val : Nat) : Int) =
      ((x.a + x.b) % 3) + ((y.a + y.b) % 3) := by
    simp only [eMod3, Int.natCast_add, htx, hty]
  have hcast : (((((eMod3 x).val + (eMod3 y).val) % 3 : Nat) : Int)) =
      (((eAdd x y).a + (eAdd x y).b) % 3) := by
    rw [Int.natCast_emod, h2]
    change (((x.a + x.b) % 3) + ((y.a + y.b) % 3)) % 3 = _
    exact h1.symm
  have hnxy := Int.emod_nonneg ((eAdd x y).a + (eAdd x y).b) (by omega : (3 : Int) ≠ 0)
  have htxy := Int.toNat_of_nonneg hnxy
  show (((eAdd x y).a + (eAdd x y).b) % 3).toNat = ((eMod3 x).val + (eMod3 y).val) % 3
  exact Int.ofNat.inj (htxy.trans hcast.symm)

theorem eMod3_mul (x y : Eisenstein) :
    eMod3 (eMul x y) = eMod3 x * eMod3 y := by
  apply Fin.ext
  have hnx := Int.emod_nonneg (x.a + x.b) (by omega : (3 : Int) ≠ 0)
  have hny := Int.emod_nonneg (y.a + y.b) (by omega : (3 : Int) ≠ 0)
  have htx := Int.toNat_of_nonneg hnx
  have hty := Int.toNat_of_nonneg hny
  have hdiff : (eMul x y).a + (eMul x y).b = (x.a + x.b) * (y.a + y.b) - 3 * (x.b * y.b) := by
    simp only [eMul, Int.add_mul, Int.mul_add]
    omega
  have hmod : ((eMul x y).a + (eMul x y).b) % 3 = ((x.a + x.b) * (y.a + y.b)) % 3 := by
    rw [hdiff]
    have hd : (3 : Int) ∣ (((x.a + x.b) * (y.a + y.b) - 3 * (x.b * y.b)) - (x.a + x.b) * (y.a + y.b)) :=
      ⟨-(x.b * y.b), by rw [Int.mul_neg]; omega⟩
    exact (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr (Int.emod_eq_zero_of_dvd hd)
  have h1 : (((eMul x y).a + (eMul x y).b) % 3) =
      (((x.a + x.b) % 3) * ((y.a + y.b) % 3)) % 3 := by
    rw [hmod, Int.mul_emod]
  have h2 : (((eMod3 x).val * (eMod3 y).val : Nat) : Int) =
      ((x.a + x.b) % 3) * ((y.a + y.b) % 3) := by
    simp only [eMod3, Int.natCast_mul, htx, hty]
  have hcast : (((((eMod3 x).val * (eMod3 y).val) % 3 : Nat) : Int)) =
      (((eMul x y).a + (eMul x y).b) % 3) := by
    rw [Int.natCast_emod, h2]
    change (((x.a + x.b) % 3) * ((y.a + y.b) % 3)) % 3 = _
    exact h1.symm
  have hnxy := Int.emod_nonneg ((eMul x y).a + (eMul x y).b) (by omega : (3 : Int) ≠ 0)
  have htxy := Int.toNat_of_nonneg hnxy
  show (((eMul x y).a + (eMul x y).b) % 3).toNat = ((eMod3 x).val * (eMod3 y).val) % 3
  exact Int.ofNat.inj (htxy.trans hcast.symm)

theorem eMod3_sumList {α : Type} (l : List α) (f : α → Eisenstein) :
    eMod3 (sumList eisensteinStar.toScalars l f) = sumListFin3 l (fun x => eMod3 (f x)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumList, sumListFin3]
    show eMod3 (eAdd (f a) (sumList eisensteinStar.toScalars t f)) = _
    rw [eMod3_add, ih]

theorem eMod3_omegaPow (u : Nat) : eMod3 (omegaPow u) = 1 := by
  unfold omegaPow
  have h : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases h with h0 | h1 | h2
  · rw [h0]; decide
  · rw [h1]; decide
  · rw [h2]; decide

/-- Every entry of every `GF(9)` chirp vector reduces to `1 ∈ 𝔽₃` under `ω ↦ 1`,
so the reduced `9 × 9` chirp matrix has rank `1` over `𝔽₃`. -/
theorem gf9_chirp_entry_mod3 (a b x : Fin 9) :
    eMod3 (chirpVec gf9Field eisensteinStar gf9Char a b x) = 1 := by
  unfold chirpVec gf9Char
  exact eMod3_omegaPow _

/-- Counterexample to claiming the `GF(9)` chirps form a `ℤ[ω]`-basis without inverting `q = 9`:
no `ℤ[ω]`-linear combination of `{v_{a,b}}_b` equals the standard basis vector `e_0`. -/
theorem gf9_chirp_not_eisenstein_basis (a : Fin 9) :
    ¬ ∃ c : Fin 9 → Eisenstein, ∀ x : Fin 9,
      sumFin eisensteinStar.toScalars
        (fun b => eisensteinStar.mul (c b) (chirpVec gf9Field eisensteinStar gf9Char a b x)) =
        stdBasis eisensteinStar ⟨0, by omega⟩ x := by
  rintro ⟨c, hc⟩
  have hAt : ∀ x : Fin 9,
      sumListFin3 (List.finRange 9) (fun b => eMod3 (c b)) =
        eMod3 (stdBasis eisensteinStar (⟨0, by omega⟩ : Fin 9) x) := by
    intro x
    have hx := congrArg eMod3 (hc x)
    unfold sumFin at hx
    rw [eMod3_sumList] at hx
    have hfun : (fun b : Fin 9 =>
        eMod3 (eisensteinStar.mul (c b) (chirpVec gf9Field eisensteinStar gf9Char a b x))) =
        (fun b : Fin 9 => eMod3 (c b)) := by
      funext b
      show eMod3 (eMul (c b) (chirpVec gf9Field eisensteinStar gf9Char a b x)) = _
      rw [eMod3_mul, gf9_chirp_entry_mod3, Fin.mul_one]
    rw [hfun] at hx
    exact hx
  have h0 := hAt ⟨0, by omega⟩
  have h1 := hAt ⟨1, by omega⟩
  have heq : eMod3 (stdBasis eisensteinStar (⟨0, by omega⟩ : Fin 9) (⟨0, by omega⟩ : Fin 9)) =
             eMod3 (stdBasis eisensteinStar (⟨0, by omega⟩ : Fin 9) (⟨1, by omega⟩ : Fin 9)) :=
    h0.symm.trans h1
  have h0v : eMod3 (stdBasis eisensteinStar (⟨0, by omega⟩ : Fin 9) (⟨0, by omega⟩ : Fin 9)) = 1 := by
    simp [stdBasis, eMod3, eisensteinStar]
  have h1v : eMod3 (stdBasis eisensteinStar (⟨0, by omega⟩ : Fin 9) (⟨1, by omega⟩ : Fin 9)) = 0 := by
    simp [stdBasis, eMod3, eisensteinStar]
  rw [h0v, h1v] at heq
  cases heq

/-- Degenerate radical witness on `ℤ/9`: `F(x) = ω^(x² mod 3)` and `B(y, w) = ω^(2 y w mod 3)`
has radical `3ℤ/9ℤ` of size `3`, so `gauss_abs_radical` gives `|G|² = 9 · 3 = 27 ≠ 9`. -/
def z9Group : FinAbGroup 9 where
  zero := ⟨0, by omega⟩
  add := fun x y => ⟨(x.val + y.val) % 9, Nat.mod_lt _ (by omega)⟩
  neg := fun x => ⟨(9 - x.val) % 9, Nat.mod_lt _ (by omega)⟩
  add_assoc := by decide
  add_comm := by decide
  add_zero := by decide
  add_neg := by decide

def z9DegF (x : Fin 9) : Eisenstein := omegaPow ((x.val * x.val) % 3)
def z9DegB (y w : Fin 9) : Eisenstein := omegaPow ((2 * y.val * w.val) % 3)
def z9IsRad (w : Fin 9) : Bool := decide (w.val % 3 = 0)

theorem z9_degenerate_radical_norm_27 :
    normSq eisensteinStar (sumFin eisensteinStar.toScalars z9DegF) =
      natMul eisensteinStar.toScalars 27 := by
  have h := gauss_abs_radical eisensteinStar eisenstein_nzd z9Group z9DegF z9DegB
    (by decide) (by decide) (by decide) (by decide) z9IsRad (by decide) (by decide)
  have hlen : ((List.finRange 9).filter z9IsRad).length = 3 := by decide
  rw [hlen, mul_natMul_one] at h
  exact h

end FiniteFieldGaussNormFixture

#print axioms PhaseKernels.FiniteFieldGaussNorm.sumFin_bijection
#print axioms PhaseKernels.FiniteFieldGaussNorm.char_sum_eq_zero
#print axioms PhaseKernels.FiniteFieldGaussNorm.gauss_abs_radical
#print axioms PhaseKernels.FiniteFieldGaussNorm.gauss_abs_nondeg
#print axioms PhaseKernels.FiniteFieldGaussNorm.linear_char_sum_eq_zero
#print axioms PhaseKernels.FiniteFieldGaussNorm.quad_gauss_norm_sq
#print axioms PhaseKernels.FiniteFieldGaussNorm.std_inner
#print axioms PhaseKernels.FiniteFieldGaussNorm.chirp_inner_same_basis
#print axioms PhaseKernels.FiniteFieldGaussNorm.mub_std_chirp
#print axioms PhaseKernels.FiniteFieldGaussNorm.mub_chirp_chirp
#print axioms PhaseKernels.FiniteFieldGaussNorm.std_basis_expansion
#print axioms PhaseKernels.FiniteFieldGaussNorm.std_basis_unique
#print axioms PhaseKernels.FiniteFieldGaussNorm.chirp_scaled_expansion
#print axioms PhaseKernels.FiniteFieldGaussNorm.chirp_linear_indep
#print axioms PhaseKernels.FiniteFieldGaussNorm.chirp_basis_expansion
#print axioms PhaseKernels.FiniteFieldGaussNorm.chirp_basis_unique
#print axioms FiniteFieldGaussNormFixture.gf9_gauss_norm_example
#print axioms FiniteFieldGaussNormFixture.gf9_mub_example
#print axioms FiniteFieldGaussNormFixture.gf9_chirp_entry_mod3
#print axioms FiniteFieldGaussNormFixture.gf9_chirp_not_eisenstein_basis
#print axioms FiniteFieldGaussNormFixture.z9_degenerate_radical_norm_27
