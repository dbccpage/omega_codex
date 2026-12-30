import Gln.GaussianModel.SteinbergForms.Lifting.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Real.Pointwise
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Algebra.Order.Group.CompleteLattice

noncomputable section
namespace SteinbergForms.Filling.Stokes
open Finset Lifting Lifting.Exp
open scoped NNReal NNRat
variable {n : ℕ} {P : Type} {v : P → Val n} {φ ψ : P → ℝ} {c : ℝ}

def flat [NeZero n] (v : P → Val n) : (Fin 2 → Fin n → ℚ) →+ P → ℝ :=
  .mk' (fun e y => ∑ k, ∑ i, e k i * ((v y).1 k i - (v y).1 k 0 : ℝ)) fun _ _ => by ext; simp only [Pi.add_apply, Rat.cast_add, add_mul, sum_add_distrib]

def hodge [NeZero n] (v : P → Val n) : Weight →ₗ[ℚ≥0] P → ℝ where
  toFun w y := -∑ k, w k * ((v y).1 k 0 : ℝ)
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp [NNRat.smul_def]; ring

structure IsCone (N : Set (P → ℝ)) : Prop where
  zero : 0 ∈ N
  add {φ ψ : P → ℝ} : φ ∈ N → ψ ∈ N → φ + ψ ∈ N
  inf {φ ψ : P → ℝ} : φ ∈ N → ψ ∈ N → φ ⊓ ψ ∈ N
  smul {φ : P → ℝ} {c : ℝ} : 0 ≤ c → φ ∈ N → c • φ ∈ N

theorem IsCone.inf' {N : Set (P → ℝ)} (h : IsCone N) {ι : Type*} {s : Finset ι} (e : s.Nonempty) {f : ι → P → ℝ} (m : ∀ i, f i ∈ N) : s.inf' e f ∈ N :=
  inf'_mem N (fun _ a _ => h.inf a) _ _ _ fun i _ => m i

structure CousinData (N : Set (P → ℝ)) where
  B : Type
  [ring : Ring B]
  [algebra : Algebra ℚ B]
  ge : (P → ℝ) → Submodule ℚ B
  anti : Antitone ge
  one_mem : 1 ∈ ge 0
  mul_mem {φ ψ : P → ℝ} {a b} : a ∈ ge φ → b ∈ ge ψ → a * b ∈ ge (φ + ψ)
  split {φ ψ : P → ℝ} : φ ∈ N → ψ ∈ N → φ ⊔ ψ ∈ N → ge (φ ⊓ ψ) ≤ ge φ ⊔ ge ψ

namespace CousinData
attribute [instance] ring algebra
variable {N : Set (P → ℝ)} (A : CousinData N) (h : IsCone N)

include h in
theorem skoda {ι : Type*} {s : Finset ι} (e : s.Nonempty) {f : ι → P → ℝ} (m : ∀ i, f i ∈ N) (k : φ ∈ N) :
    A.ge (φ + (#s : ℝ) • s.inf' e f) ≤ ⨆ i, A.ge (f i + (φ + (#s - 1 : ℝ) • s.inf' e f)) := by
  induction e using Nonempty.cons_induction generalizing φ with
  | singleton i => exact le_iSup_of_le i (by simp [add_comm])
  | cons i s _ e ih =>
    have j := h.inf' e m
    have : (1 : ℝ) ≤ #s := by exact_mod_cast e.card_pos
    rw [inf'_cons e, card_cons]; push_cast
    generalize s.inf' e f = J at *
    have u := h.add k (h.inf (m i) j)
    refine (A.anti fun y => ?_).trans ((A.split (h.add (m i) (h.add k (h.smul (#s).cast_nonneg (h.inf (m i) j))))
      (h.add u (h.smul (#s).cast_nonneg j)) ?_).trans (sup_le (le_iSup_of_le i (by simp)) ((ih u).trans (iSup_mono fun _ => A.anti fun y => ?_))))
    · simp only [Pi.add_apply, Pi.inf_apply, Pi.smul_apply, smul_eq_mul, inf_le_iff]
      refine (le_total (f i y) (J y)).imp ?_ ?_ <;> intro l <;> simp only [inf_of_le_left, inf_of_le_right, l] <;> linarith
    · convert h.add k (h.add (m i) (h.smul (#s).cast_nonneg j)) using 1
      ext y; simp only [Pi.add_apply, Pi.inf_apply, Pi.sup_apply, Pi.smul_apply, smul_eq_mul]
      obtain l | l := le_total (f i y) (J y)
      · rw [inf_of_le_left l, sup_of_le_right (by nlinarith)]; ring
      · rw [inf_of_le_right l, sup_of_le_left (by linarith)]; ring
    · simp only [Pi.add_apply, Pi.inf_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [min_le_right (f i y) (J y)]

variable [NeZero n] (v)
open AddMonoidAlgebra (single lsingle)

abbrev Laurent (n : ℕ) := AddMonoidAlgebra A.B (Fin 2 → Fin n → ℚ)

def lift (φ : P → ℝ) : Submodule ℚ (A.Laurent n) := ⨆ e, (A.ge (φ - flat v e)).map (lsingle e)

variable {A v}

theorem single_mem {e a} (m : a ∈ A.ge φ) (l : ψ ≤ φ + flat v e) : single e a ∈ A.lift v ψ :=
  Submodule.mem_iSup_of_mem e ⟨a, A.anti (sub_le_iff_le_add.2 l) m, rfl⟩

theorem lift_le {M : Submodule ℚ (A.Laurent n)} (k : ∀ e, A.ge (φ - flat v e) ≤ M.comap (lsingle e)) : A.lift v φ ≤ M :=
  iSup_le fun e => Submodule.map_le_iff_le_comap.2 (k e)

theorem lift_mul {a b} (x : a ∈ A.lift v φ) (y : b ∈ A.lift v ψ) : a * b ∈ A.lift v (φ + ψ) :=
  lift_le (M := (A.lift v _).comap (.mulRight ℚ b)) (fun e a x => lift_le (M := (A.lift v _).comap (.mulLeft ℚ (single e a)))
    (fun f b y => by simpa using single_mem (e := e + f) (A.mul_mem x y) (le_of_eq (by rw [map_add]; abel))) y) x

variable (A v) (F : ∀ e, flat v e ∈ N)

abbrev laurent : CousinData N where
  B := A.Laurent n
  ge := A.lift v
  anti _ _ l := lift_le fun _ _ m => single_mem m (by simpa)
  one_mem := single_mem (e := 0) A.one_mem (by simp)
  mul_mem := lift_mul
  split {φ ψ} a b c := lift_le fun e => by
    have t {φ} (m : φ ∈ N) : φ - flat v e ∈ N := by simpa [sub_eq_add_neg] using h.add m (F (-e))
    rw [inf_sub]
    exact (A.split (t a) (t b) (sup_sub φ ψ _ ▸ t c)).trans (sup_le (fun _ m => Submodule.mem_sup_left (single_mem m (by simp)))
      fun _ m => Submodule.mem_sup_right (single_mem m (by simp)))

def mono (e : Exp n) : A.Laurent n := single (fun k i => e k i) 1

variable {A v}

theorem order_add_hodge {ι : Type} [Fintype ι] [Nonempty ι] (Q : ι → Exp n) {w : Weight} (l : ∀ j, (Q j).deg ≤ w) :
    (fun y => (order Q (v y) : ℝ)) + hodge v w = univ.inf' univ_nonempty fun j => flat v (fun k i => Q j k i) + hodge v (w - (Q j).deg) := by
  ext y
  rw [Pi.add_apply, order, NNReal.coe_iInf, ciInf_add (Set.finite_range _).bddBelow, Finset.inf'_apply, inf'_univ_eq_ciInf]
  refine iInf_congr fun j => ?_
  conv_lhs => rw [← add_tsub_cancel_of_le (l j), map_add, Pi.add_apply, ← add_assoc]
  have this (x : ℚ≥0) : ((x : ℝ≥0) : ℝ) = x := rfl
  congr 1; simp [flat, hodge, deg, mul_sub, sum_mul, this, NNRat.cast_sum]; ring

include h F

theorem hodge_mem (w) : hodge v w ∈ N := by
  have this (k) : (fun y => -((v y).1 k 0 : ℝ)) ∈ N := by
    have := order_add_hodge (v := v) (Scheme.coord k) fun j => (Scheme.deg_coord k j).le
    convert h.inf' univ_nonempty fun j => F fun l i => Scheme.coord k j l i
    simp only [Scheme.deg_coord, tsub_self, map_zero, add_zero, Scheme.order_coord] at this
    rw [← this]; fin_cases k <;> simp [hodge]
  convert h.add (h.smul (w 0).cast_nonneg (this 0)) (h.smul (w 1).cast_nonneg (this 1))
  ext; simp [hodge, add_comm]

theorem order_mem {ι : Type} [Fintype ι] [Nonempty ι] (Q : ι → Exp n) {w : Weight} (l : ∀ j, (Q j).deg ≤ w) :
    (fun y => (order Q (v y) : ℝ)) + hodge v w ∈ N := order_add_hodge Q l ▸ h.inf' _ fun _ => h.add (F _) (hodge_mem h F _)

omit h F in
theorem exists_mono_mul {e : Exp n} {a} (m : a ∈ A.lift v (flat v (fun k i => e k i) + φ)) : ∃ b ∈ A.lift v φ, A.mono e * b = a :=
  ⟨single (-fun k i => (e k i : ℚ)) 1 * a, by simpa using lift_mul (single_mem (e := -fun k i => (e k i : ℚ)) A.one_mem le_rfl) m,
    by simp [mono, ← mul_assoc, ← AddMonoidAlgebra.one_def]⟩

variable (A v)

theorem exists_sum {ι : Type} [Fintype ι] [Nonempty ι] {f : ι → P → ℝ} (m : ∀ i, f i ∈ N) (k : φ ∈ N) {a}
    (l : a ∈ A.lift v (φ + (Fintype.card ι : ℝ) • univ.inf' univ_nonempty f)) :
    ∃ b : ι → A.Laurent n, (∀ i, b i ∈ A.lift v (f i + (φ + (Fintype.card ι - 1 : ℝ) • univ.inf' univ_nonempty f))) ∧ ∑ i, b i = a :=
  let ⟨b, x, y⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 ((A.laurent v h F).skoda h univ_nonempty m k l)
  ⟨b, x, by rwa [Finsupp.sum_fintype _ _ (by simp)] at y⟩

abbrev scheme : Scheme n where
  B := A.Laurent n
  form w φ := A.lift v ((fun y => (φ (v y) : ℝ)) + hodge v w)
  form_anti _ _ _ l := (A.laurent v h F).anti fun y => by simpa using l (v y)
  mul_mem a b := by convert lift_mul a b using 2; ext; simp; ring
  mono := A.mono
  mono_zero := by simp [mono]; rfl
  mono_add _ _ := by simp [mono]; rfl
  mono_comm _ := AddMonoidAlgebra.single_commute (fun _ => .all ..) .one_left
  mono_mem e := single_mem A.one_mem (by simp [order_add_hodge (fun _ : Unit => e) fun _ => le_rfl])
  generates {M _} P Q d w x y s m := by
    have e := order_add_hodge (v := v) P fun j => (x j).le
    simp only [x, tsub_self, map_zero, add_zero] at e
    obtain ⟨b, k, rfl⟩ := A.exists_sum v h F (a := s) (fun j => F fun k i => P j k i)
      (h.add (order_mem h F Q fun j k => (y j k).le) (order_mem h F P fun j => (x j).le)) (by
        convert m using 2; rw [← e, map_add, map_nsmul]; ext; simp; ring)
    choose t a b using fun j => exists_mono_mul (k j)
    exact ⟨t, fun j => by convert a j using 2; rw [← e, map_add, map_nsmul]; ext; simp; ring, by simp only [b]⟩

omit h F

variable {A v} in
structure Sides (A : CousinData N) (v : P → Val n) (q : ℕ) (S : Bool → Set P) (c : ℝ) (ι : P → ℝ) : Prop where
  cover : S true ∪ S false = .univ
  mem : ι ∈ N
  inf_eq (i) : univ.inf' univ_nonempty (Function.update (fun j => flat v fun k i => term q j k i) i ι) =
    univ.inf' univ_nonempty fun j => flat v fun k i => term q j k i
  split {φ : P → ℝ} {s : ℝ} : φ ∈ N → 0 < s → A.ge (φ + s • ι) ≤ ⨆ p, A.ge (φ + s • hodge v ![q, 1] + (s * c) • (S p).indicator 1)

variable {A v} {q : ℕ} {S : Bool → Set P} {ι : P → ℝ}

theorem Sides.lift_le (k : A.Sides v q S c ι) (h : IsCone N) (F : ∀ e, flat v e ∈ N) {s : ℝ} (m : φ ∈ N) (p : 0 < s) :
    A.lift v (φ + s • ι) ≤ ⨆ p, A.lift v (φ + s • hodge v ![q, 1] + (s * c) • (S p).indicator 1) := CousinData.lift_le fun e =>
  (A.anti (le_of_eq (by rw [map_neg]; abel))).trans ((k.split (h.add m (F (-e))) p).trans (iSup_le fun p _ m =>
    Submodule.mem_iSup_of_mem p (single_mem m (le_of_eq (by rw [map_neg]; abel)))))

def Sides.cut (k : A.Sides v q S c ι) {u : ℝ} (p : 0 ≤ u) (l : q * n * u ≤ c) (ϖ : A.Bˣ) (a : ϖ.1 ∈ A.ge fun _ => u) (b : ϖ⁻¹.1 ∈ A.ge fun _ => -u)
    (z : ∀ s, Commute ϖ.1 s) : (A.scheme v h F).Cut q where
  ϖ := single 0 ϖ.1
  ϖ_mem := single_mem a fun _ => by simpa
  ϖ_comm := AddMonoidAlgebra.single_commute (fun _ => .all ..) z
  ideal p t w := A.lift v (hodge v w + (t * u) • (S p).indicator 1)
  ideal_zero _ _ := congrArg (A.lift v) (by ext; simp)
  ideal_anti _ _ _ _ l := (A.laurent v h F).anti (by gcongr; exact Set.indicator_nonneg (by simp))
  mul_mem a b := by convert lift_mul a b using 2; ext; simp; ring
  cover {r w w' s s'} x y := ⟨single 0 ϖ⁻¹.1 * (s * s'), (A.laurent v h F).anti (fun t => by
    have := k.cover.ge (Set.mem_univ t)
    cases r <;> by_cases t ∈ S true <;> by_cases t ∈ S false <;> simp_all <;> linarith) (lift_mul (single_mem (e := 0) b le_rfl) (lift_mul x y)),
    by simp [← mul_assoc, ← AddMonoidAlgebra.one_def]⟩
  incidence := by
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
    refine ⟨M, fun ε pos => (exists_between pos).imp fun δ ⟨d, le⟩ => ⟨d, le, fun i => ?_⟩⟩
    have δ0 : (0 : ℝ) < δ := by exact_mod_cast d
    have deg (j : Fin (M + 1)) : (term q j).deg = ![(q : ℚ≥0), 1] := by ext k; fin_cases k <;> simp [Exp.deg, term]
    have sm (t : ℚ≥0) (e : Exp (M + 1)) : flat v (fun k i => (t • e) k i) = (t : ℝ) • flat v fun k i => e k i := by
      ext; simp [flat, mul_sum, mul_add, mul_assoc]
    have inf {t : ℝ} (p : 0 ≤ t) (f : Fin (M + 1) → P → ℝ) : univ.inf' univ_nonempty (t • f ·) = t • univ.inf' univ_nonempty f := by
      ext; simp [inf'_univ_eq_ciInf, Real.mul_iInf_of_nonneg p]
    have e (t : ℚ≥0) : (fun y => (order (t • term q ·) (v y) : ℝ)) + hodge v (t • (term q i).deg) =
        (t : ℝ) • univ.inf' univ_nonempty fun j => flat v fun k i => term q j k i := by
      have (j : Fin (M + 1)) : (t • term q j).deg = t • (term q i).deg := by rw [deg i, ← deg j]; ext; simp [Exp.deg, mul_sum]
      rw [order_add_hodge _ fun j => (this j).le]; simp only [this, tsub_self, map_zero, add_zero, sm, inf t.cast_nonneg]
    let f := Function.update (fun j => flat v fun k i => term q j k i) i ι
    obtain ⟨b, m, s⟩ := A.exists_sum v h F (f := ((δ : ℝ) • f ·)) (a := A.mono (((M + 1) * δ) • term q i))
      (fun j => h.smul δ0.le (by by_cases j = i <;> simp_all [f, k.mem])) h.zero
      (single_mem A.one_mem (by rw [inf δ0.le, k.inf_eq, sm]; grw [inf'_le _ (mem_univ i)]; simp [smul_smul]))
    simp only [inf δ0.le, f, k.inf_eq, zero_add, Fintype.card_fin, Nat.cast_succ, add_sub_cancel_right, smul_smul] at m
    rw [show (M * δ : ℝ) = (M * δ : ℚ≥0) by simp, ← e] at m
    have this (j) : ∃ t ∈ (A.scheme v h F).form ((M * δ) • (term q i).deg) (order fun j => (M * δ) • term q j), j ≠ i → A.mono (δ • term q j) * t = b j := by
      obtain rfl | ne := eq_or_ne j i
      · exact ⟨0, zero_mem _, by simp⟩
      · exact (exists_mono_mul (by simpa only [Function.update_of_ne ne, ← sm] using m j)).imp fun _ x => ⟨x.1, fun _ => x.2⟩
    choose t x y using this
    refine ⟨t, x, ?_⟩
    dsimp only
    rw [sum_congr rfl fun j m => y j (by simpa using m), ← s, Fintype.sum_eq_add_sum_compl i, add_sub_cancel_right]
    refine iSup_mono (fun r => (A.laurent v h F).anti fun y => ?_) (k.lift_le h F (hodge_mem h F ((M * δ) • (term q i).deg)) δ0
      ((A.laurent v h F).anti (fun y => by simp [add_comm]) (m i)))
    have : 0 ≤ (S r).indicator (1 : P → ℝ) y := Set.indicator_nonneg (by simp) _
    simp only [map_smul, deg, Pi.add_apply, Pi.smul_apply, NNRat.smul_def, smul_eq_mul]; push_cast at l ⊢
    linear_combination δ * (S r).indicator (1 : P → ℝ) y * l

end CousinData
end SteinbergForms.Filling.Stokes
