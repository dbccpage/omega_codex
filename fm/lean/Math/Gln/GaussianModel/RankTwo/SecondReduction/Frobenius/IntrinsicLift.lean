import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.Formulas

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open GaussianFoundations Maass Planes Filter Topology Finset Polynomial
open scoped Kronecker
open Fintype (card)

variable {τ : Scale} {J : Type} {Q : J → Width τ} {p : ℕ} [Above p] {α β γ : τ → Type} [∀ i, Fintype (β i)] [∀ i, Fintype (γ i)]

structure Bands (M : Width τ) where
  B : τ → Band
  k : ℕ
  small : ∀ᶠ i in τ.𝒰, 25 * (B i).n ≤ M i
  copies : ∀ᶠ i in τ.𝒰, k * (B i).e ≤ M i
  wide : ∃ w, ∀ᶠ i in τ.𝒰, M i ≤ w * (B i).e
  gap (i) : (B i).e ≤ (B i).γ

abbrev Level.room (Λ : Level Q) (𝓑 : Bands Λ.M) (b a : Fld) (x : ℝ) (j i) := Frobenius.room (Λ.q j * (𝓑.B i).e) (Q j i) 𝓑.k ((Q j).len x i) b a

theorem blow_algebraMap {α β : Type} {c d} (R : Room c d) (A : Matrix α β Fld) : blow R.hom (A.map (algebraMap Fld _)) = A ⊗ₖ R.hom 1 := by
  ext; simp [Algebra.algebraMap_eq_smul_one]

theorem blow_submatrix {α β γ δ μ A : Type} (φ : A → Matrix μ μ Fld) (a : Matrix α β A) (e : γ → α) (f : δ → β) :
    (blow φ a).submatrix (.map e id) (.map f id) = blow φ (a.submatrix e f) := rfl

theorem hom_one {c d k r : ℕ} {a b : Fld} (l : k * c ≤ d) (h : r ≤ d) : (room c d k r b a).hom 1 = cut d (k * c) ⊗ₖ centre a (cut d r) := by
  rw [← Matrix.diagonal_one, Room.hom_scalar, room_k l, Room.line, room_f h, taylor_one, C_1, mulMod_one _ h, centre]

theorem Band.lift_const (B : Band) {α : Type} [Fintype α] [DecidableEq α] {q d k r : ℕ} {a b : Fld} (h : r ≤ d) (A : Matrix α α Fld) :
    B.lift (room (q * B.e) d k r b a) (A.map (algebraMap Fld _)) = A ⊗ₖ 1 ⊗ₖ 1 ⊗ₖ (cut d ((room (q * B.e) d k r b a).k * (q * B.e)) ⊗ₖ centre a (cut d r)) := by
  ext u v; refine (B.lift_C _ (A.map C) u v).trans ?_
  rw [Room.line, Matrix.map_apply, taylor_C, ← mul_one (C _), ← smul_eq_C_mul, ← mulModLin_apply, map_smul, mulModLin_apply, room_f h, mulMod_one _ h, ← centre]
  simp [Matrix.one_apply]; grind

theorem Band.step_pow (B : Band) {γ : Type} [Fintype γ] [DecidableEq γ] {q K w : ℕ} (l : K ≤ w * B.γ) :
    let S := (γ × Fin K) × Fin B.e; let T := (γ × Fin K) × Fin B.L; let f := algebraMap Fld (B.Coef q Fld[X])
    ((Matrix.of fun u v : S => if v.1.2 < B.n ∧ u = v then 1 else 0).map f +
      (Matrix.of fun (u : S) (v : T) => if u.1.1 = v.1.1 ∧ u.1.2 = v.1.2 - B.n + (v.2 + (B.e - u.2)) then (lag B.e u.2 (v.2 - (B.L + B.γ : ℕ)) : Fld) else 0).map f *
      Matrix.diagonal (fun u : T => (pseudo (q * B.e) (q * (B.L + B.γ - u.2))).map (Polynomial.map (Int.castRingHom Fld))) *
      (Matrix.of fun (u : T) (v : S) => if u.1 = v.1 ∧ B.n ≤ v.1.2 then (lag B.L u.2 (B.L + B.γ + v.2 : ℕ) : Fld) else 0).map f) ^ w =
    .of fun u v => if u.1.1 = v.1.1 then rem B.n (B.eqn q) u.1.2 v.1.2 u.2 v.2 else 0 := by
  intro S T f
  trans Matrix.compRingEquiv _ _ _ (Matrix.compRingEquiv _ _ _ (.diagonal fun _ : γ => step B.n (B.eqn q) K)) ^ w
  · congr 1; refine Matrix.ext ?_; rintro ⟨⟨c, u⟩, s⟩ ⟨⟨c', v⟩, t⟩
    rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single (c', v) (by simp +contextual [-Prod.forall, -Prod.mk.injEq])]
    obtain e | rfl := ne_or_eq c c'; · simp [e, S]
    obtain h | h := lt_or_ge v.1 B.n
    · by_cases u = v <;> by_cases s = t <;> simp [step, h.not_ge, S, *]
    simp only [Matrix.compRingEquiv_apply, Matrix.comp_apply, Matrix.diagonal_apply_eq, step, Matrix.of_apply, h, h.not_gt, Matrix.map_apply, Matrix.mul_diagonal,
      false_and, true_and, ↓reduceIte, map_zero, zero_add]
    trans ∑ I ∈ range B.n, ∑ k ∈ range B.L, if I = k + (B.e - s) then if u = v - B.n + I then
      (lag B.e s (k - (B.L + B.γ : ℕ)) * lag B.L k (B.L + B.γ + t : ℕ)) • (mapRingHom (Int.castRingHom Fld)).mapMatrix (pseudo (q * B.e) (q * (B.L + B.γ - k))) else 0 else 0
    · rw [sum_comm, sum_range]; refine sum_congr rfl fun k _ => ?_
      rw [sum_ite_eq_of_mem' _ _ _ (by rw [mem_range, n_eq]; omega)]
      split_ifs; swap; · simp
      rw [map_intCast, map_intCast, ← Int.cast_comm, mul_comm (lag ..), mul_smul, zsmul_eq_mul, zsmul_eq_mul]; rfl
    · rw [Matrix.sum_apply]; refine sum_congr rfl fun I _ => ?_
      split_ifs; swap; · simp
      simp only [eqn, RingHom.mapMatrix_apply (RingHom.mapMatrix _), Matrix.map_apply, tail, Matrix.of_apply, map_sum, apply_ite (RingHom.mapMatrix _), map_zsmul, map_zero]
  · rw [← map_pow, ← map_pow, Matrix.diagonal_pow]
    refine Matrix.ext fun u v => ?_
    have := Frobenius.step_pow B.n (B.eqn q) (γ := B.γ) (w := w) (fun I h => by rw [eqn, B.tail_eq_zero (by rw [n_eq] at h; omega), map_zero]) u.1.2 v.1.2 (by omega)
    by_cases u.1.1 = v.1.1 <;> simp [*]

namespace Words
variable (𝓦 : Words Q p) (Λ : Level Q) (𝓑 : Bands Λ.M) {b a : Fld} {x : ℝ} {sz : τ → ℕ} (hb : b ∈ integralSubring₃ p) (ha : a ∈ integralSubring₃ p) (hx : x ∈ Set.Icc 0 (3 / 4))
include ha hx

theorem line_jet : 𝓦.Line a fun j i => cut _ ((Q j).len x i) := 𝓦.line_cut ha (.len hx.1) fun _ => .of_forall (len_le (by linarith [hx.2]))

theorem formula_const {A : ∀ i, Matrix (α i) (β i) Fld} (h : Const p A) : 𝓦.Formula sz fun j i => blow (Λ.room 𝓑 b a x j i).hom ((A i).map (algebraMap Fld _)) :=
  (Exact.base h ((𝓦.line_cut (zero_mem _) (Λ.scaled 𝓑.copies) (Λ.le 𝓑.copies)).kronecker (𝓦.line_jet ha hx))).formula.congr fun j =>
    (Λ.le 𝓑.copies j).mono fun i l => by
      rw [mul_left_comm] at l ⊢; rw [blow_algebraMap, hom_one l (len_le (by linarith [hx.2]) _), centre_zero]

include hb

theorem formula_pseudo [∀ i, DecidableEq (β i)] [Small β] {pos : ∀ i, β i → ℕ} (size : ∃ C : ℕ, ∀ᶠ i in τ.𝒰, card (β i) ≤ C * sz i) (le : ∀ i u, pos i u ≤ (𝓑.B i).n) :
    𝓦.Formula sz fun j i => blow (Λ.room 𝓑 b a x j i).hom (.diagonal fun u => (pseudo _ (Λ.q j * pos i u)).map (Polynomial.map (Int.castRingHom Fld))) := by
  have e : ∀ᶠ i in τ.𝒰, (𝓑.B i).e ≤ Λ.M i := 𝓑.small.mono fun i => by rw [Band.n_eq]; omega
  have fit {w} (l : w < 𝓑.k) (j) : ∀ᶠ i in τ.𝒰, 0 < Λ.q j * (𝓑.B i).e ∧ (w + 1) * (Λ.q j * (𝓑.B i).e) ≤ Q j i := by
    filter_upwards [Λ.le 𝓑.copies j, Λ.eq j, 𝓑.wide.choose_spec] with i a b c
    exact ⟨Nat.mul_pos (Nat.pos_of_mul_pos_right (b ▸ (Q j).pos i)) (Nat.pos_of_mul_pos_left ((Λ.M.pos i).trans_le c)), by grw [← a, mul_left_comm]; gcongr; exact l⟩
  refine (Formula.sum fun w (l : w < 𝓑.k) => ((Formula.word (mul_mem (((𝓦.line_proj (zero_mem _) ((Λ.scaled e).mul w) (Λ.scaled e) fun j => (fit l j).mono fun _ h =>
    add_one_mul w _ ▸ h.2).mul (𝓦.line_cut (zero_mem _) (Λ.scaled e) (Λ.le e))).kronecker (𝓦.line_jet ha hx)) (𝓦.diagAt_mem hb (Λ.scaled e) (Λ.le e)))).mul
    (Formula.diagonal_proj Λ (pos := pos) (c := fun i => 2 * (𝓑.B i).e) size (𝓑.small.mono fun i h => by have := le i; have := (𝓑.B i).n_eq; grind)).1).mul
    (.word (((𝓦.line_proj (zero_mem _) .zero (Λ.scaled e) (by simpa using Λ.le e)).mul (𝓦.line_window (zero_mem _) (Λ.scaled e) w (fit l))).kronecker
      (𝓦.line_jet ha hx)))).congr fun j => ?_
  filter_upwards [Λ.le 𝓑.copies j, Λ.le 𝓑.small j] with i l s
  have r (y : ℝ) (z : 0 ≤ y) : (Q j).len y i ≤ y * Q j i := Nat.floor_le (by positivity)
  have key (u) := hom_pseudo (b := b) (a := a) (v := Λ.q j * pos i u) (r := (Q j).len x i) (s := (Q j).len (1 / 8) i) (t := (Q j).len (3 / 4) i) (mul_left_comm _ 𝓑.k _ ▸ l)
    (Nat.le_floor (by
      have := Nat.mul_le_mul_left (Λ.q j) (show pos i u + 2 * (𝓑.B i).e ≤ 3 * (𝓑.B i).n by have := le i u; have := (𝓑.B i).n_eq; omega)
      rify at this s; push_cast; linarith [(Q j).cast_pos i]))
    (Nat.floor_mono (by grw [hx.2])) (by rify; linarith [r (1 / 8) (by norm_num), r (3 / 4) (by norm_num), (Q j).cast_pos i])
  refine (sum_congr rfl fun _ _ => mul_blow_mul id (.diagonal _) _ _).trans ?_
  ext u v; by_cases h : u.1 = v.1 <;> simp [Matrix.sum_apply, h, key, mul_left_comm (Λ.q j) 2, -one_div]

variable [∀ i, DecidableEq (γ i)] [Small γ] {K : τ → ℕ} (hK : ∃ C, ∀ᶠ i in τ.𝒰, K i ≤ C * Λ.M i)
include hK

theorem formula_rem : 𝓦.Formula (fun i => card (γ i) * Λ.M i ^ 2) fun j i => blow (Λ.room 𝓑 b a x j i).hom
    (.of fun u v : (γ i × Fin (K i)) × Fin (𝓑.B i).e => if u.1.1 = v.1.1 then rem (𝓑.B i).n ((𝓑.B i).eqn (Λ.q j)) u.1.2 v.1.2 u.2 v.2 else 0) := by
  obtain ⟨⟨C, hK⟩, w, wide⟩ := And.intro hK 𝓑.wide
  have := small_fin ((Λ.short.mul C).mono hK)
  have := small_fin (Λ.short.mono (m := fun i => (𝓑.B i).e) (𝓑.small.mono fun i => by rw [Band.n_eq]; omega))
  have := small_fin (Λ.short.mono (m := fun i => (𝓑.B i).L) (𝓑.small.mono fun i => by rw [Band.n_eq]; omega))
  let S (i) := (γ i × Fin (K i)) × Fin (𝓑.B i).e
  let T (i) := (γ i × Fin (K i)) × Fin (𝓑.B i).L
  have low : Const p fun i => .of fun u v : S i => if v.1.2 < (𝓑.B i).n ∧ u = v then 1 else 0 := .of_zero_one fun _ _ _ => (ite_eq_or_eq ..).symm
  have left : Const p fun i => .of fun (u : S i) (v : T i) => if u.1.1 = v.1.1 ∧ u.1.2 = v.1.2 - (𝓑.B i).n + (v.2 + ((𝓑.B i).e - u.2)) then
      lag (𝓑.B i).e u.2 (v.2 - ((𝓑.B i).L + (𝓑.B i).γ : ℕ)) else 0 :=
    ⟨(Digits.lag Λ.short (𝓑.small.mono fun i h _ _ => by rw [Band.n_eq] at h; omega)).ite, fun _ _ _ => by simp [ite_mem]⟩
  have right : Const p fun i => .of fun (u : T i) (v : S i) => if u.1 = v.1 ∧ (𝓑.B i).n ≤ v.1.2 then lag (𝓑.B i).L u.2 ((𝓑.B i).L + (𝓑.B i).γ + v.2 : ℕ) else 0 :=
    ⟨(Digits.lag Λ.short (𝓑.small.mono fun i h _ _ => by rw [Band.n_eq] at h; omega)).ite, fun _ _ _ => by simp [ite_mem]⟩
  have mid := 𝓦.formula_pseudo Λ 𝓑 hb ha hx (β := T) (sz := fun i => card (γ i) * Λ.M i ^ 2) (pos := fun i u => (𝓑.B i).L + (𝓑.B i).γ - u.2)
    ⟨C, (hK.and 𝓑.small).mono fun i h => by
      simp only [T, Fintype.card_prod, Fintype.card_fin]
      grw [h.1, show (𝓑.B i).L ≤ Λ.M i by rw [Band.n_eq] at h; omega]; exact le_of_eq (by ring)⟩ fun i _ => by rw [Band.n_eq]; omega
  refine (((𝓦.formula_const Λ 𝓑 (b := b) ha hx low).add (((𝓦.formula_const Λ 𝓑 (b := b) ha hx left).mul mid).mul
    (𝓦.formula_const Λ 𝓑 (b := b) ha hx right))).pow (C * w + 1)).congr fun j => ?_
  filter_upwards [hK, wide] with i hK wide
  simp only [← blow_mul]
  simp only [← blowHom_apply, ← map_add]
  have pow (y) (n : ℕ) : blowHom (S i) (Λ.room 𝓑 b a x j i).hom y ^ (n + 1) = blowHom (S i) (Λ.room 𝓑 b a x j i).hom (y ^ (n + 1)) :=
    n.rec (by simp) fun n h => by rw [pow_succ, h, ← map_mul, ← pow_succ]
  refine (pow ..).trans (congrArg _ ?_)
  have := 𝓑.gap i
  exact (𝓑.B i).step_pow (by grw [hK, wide, this, ← mul_assoc]; gcongr; simp)

theorem formula_mat {F : ∀ i, Matrix (γ i) (β i) Fld[X]} (le : ∀ i, (𝓑.B i).n ≤ K i) (deg : ∀ i u v, (F i u v).natDegree < K i)
    (const : Const p fun i => .of fun (u : γ i × Fin (K i)) v => (F i u.1 v).coeff u.2) : 𝓦.Formula (fun i => card (γ i) * Λ.M i ^ 2)
      fun j i => blow (Λ.room 𝓑 b a x j i).hom ((𝓑.B i).mat (Λ.q j) ((F i).map (Polynomial.map C))) := by
  have := small_fin ((Λ.short.mul _).mono hK.choose_spec)
  have := small_fin (Λ.short.mono (m := fun i => (𝓑.B i).e) (𝓑.small.mono fun i => by rw [Band.n_eq]; omega))
  refine (((𝓦.formula_rem Λ 𝓑 hb ha hx hK).submatrix (fun i (u : (γ i × Fin (𝓑.B i).n) × Fin (𝓑.B i).e) => ((u.1.1, u.1.2.castLE (le i)), u.2)) fun _ => id).mul
    (𝓦.formula_const Λ 𝓑 (b := b) ha hx (A := fun i => _ ⊗ₖ (1 : Matrix (Fin (𝓑.B i).e) _ Fld)) ⟨const.1.kronecker .one, fun i => (const.2 i).kronecker .one⟩)).congr
    fun j => .of_forall fun i => ?_
  rw [blow_submatrix, ← blow_mul]; refine congrArg _ (Matrix.ext fun u v => ?_)
  conv_rhs => rw [Band.mat, Matrix.of_apply, Matrix.map_apply, as_sum_range' _ _ (deg i _ _), sum_range]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Polynomial.map_sum, Matrix.sum_apply, Algebra.algebraMap_eq_smul_one, Matrix.one_apply, ← algebraMap_eq]

end Words
end RankTwoForms.Integers.Frobenius
