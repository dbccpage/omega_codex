import WitnessedDifference.FiniteHermitianization
import PhaseKernels.CayleyStep
/-!
# Matrices over `ℚ(i)` meet `StarAlg`, and `I + i H` is invertible for self-adjoint `H` (OWE-9504)

`PhaseKernels.CayleyStep` (`DER-11507`) establishes on any `StarAlg` that the Cayley step
`U = (1 + i h)⁻¹ (1 − i h)` is unitary on both sides and conserves `h`, taking the existence of a
two-sided inverse of `1 + i h` as an explicit term. `OWE-9504` asks to construct `n × n` matrices
over `ℚ(i)` with the conjugate transpose as a `StarAlg` in Lean core and to show that `I + i H`
has a two-sided inverse for every self-adjoint `H`.

This module discharges `OWE-9504` in Lean 4.33 core (importing
`WitnessedDifference.FiniteHermitianization` and `PhaseKernels.CayleyStep` only, zero floats,
zero `Classical.choice`):

1. **`qiMatStarAlg n`**: `n × n` matrices `Fin n → Fin n → GaussianRat` with matrix multiplication,
   conjugate transpose `star H i j = conj(H j i)`, and central scalar `i · I_n` satisfy every
   field of `CayleyStep.StarAlg`, for every `n : Nat`.
2. **`one_add_ih_injective`**: for every self-adjoint `H` (`star H = H`) and vector `v`,
   `Re ⟨v, (I + i H) v⟩ = Σ_j |v_j|²` because `⟨v, H v⟩` equals its own conjugate and hence has
   zero imaginary part; thus `(I + i H) v = 0 → v = 0`.
3. **`invert_of_injective` & `one_add_ih_invertible`**: constructive `n`-step Gauss–Jordan
   elimination over `GaussianRat` (using row swap `S`, pivot scaling `D`, and nilpotent column
   sweep `I − U` with `U² = 0` so `(I + U)(I − U) = I`) produces an explicit matrix `Binv` with
   `Binv * B = I` and `B * Binv = I` whenever `B v = 0 → v = 0`. Applied to `B = I + i H`, every
   self-adjoint `H` over `ℚ(i)` has a two-sided inverse of `I + i H`.
4. **`qi_cayley_unitary_and_conserves`**: combining `qiMatStarAlg n` and `one_add_ih_invertible`
   with `CayleyStep.cayley_unitary` and `CayleyStep.cayley_conserves` yields unconditional
   two-sided unitarity and expectation conservation for every `n × n` self-adjoint matrix over
   `ℚ(i)`.
-/

namespace PhaseKernels.QiMatrixCayley

open WitnessedDifference.FiniteHermitianization

/-! ## Field arithmetic and conjugation on `GaussianRat` -/

theorem gadd_assoc (x y z : GaussianRat) : gadd (gadd x y) z = gadd x (gadd y z) := by
  cases x; cases y; cases z
  apply gaussian_ext <;> simp only [gadd] <;> rat_ring

theorem gadd_comm (x y : GaussianRat) : gadd x y = gadd y x := by
  cases x; cases y
  apply gaussian_ext <;> simp only [gadd] <;> rat_ring

theorem gadd_zero (x : GaussianRat) : gadd x gzero = x := by
  cases x
  apply gaussian_ext <;> simp only [gadd, gzero] <;> rat_ring

theorem gzero_add (x : GaussianRat) : gadd gzero x = x := by
  rw [gadd_comm, gadd_zero]

theorem gadd_neg (x : GaussianRat) : gadd x (gneg x) = gzero := by
  cases x
  apply gaussian_ext <;> simp only [gadd, gneg, gzero] <;> rat_ring

theorem gneg_add_cancel (x : GaussianRat) : gadd (gneg x) x = gzero := by
  rw [gadd_comm, gadd_neg]

theorem gmul_comm (x y : GaussianRat) : gmul x y = gmul y x := by
  cases x; cases y
  apply gaussian_ext <;> simp only [gmul] <;> rat_ring

theorem gmul_zero (x : GaussianRat) : gmul x gzero = gzero := by
  cases x
  apply gaussian_ext <;> simp only [gmul, gzero] <;> rat_ring

theorem gzero_mul (x : GaussianRat) : gmul gzero x = gzero := by
  rw [gmul_comm, gmul_zero]

theorem gmul_add (x y z : GaussianRat) : gmul x (gadd y z) = gadd (gmul x y) (gmul x z) := by
  cases x; cases y; cases z
  apply gaussian_ext <;> simp only [gmul, gadd] <;> rat_ring

theorem gadd_mul (x y z : GaussianRat) : gmul (gadd x y) z = gadd (gmul x z) (gmul y z) := by
  rw [gmul_comm, gmul_add, gmul_comm z x, gmul_comm z y]

theorem gmul_neg (x y : GaussianRat) : gmul x (gneg y) = gneg (gmul x y) := by
  cases x; cases y
  apply gaussian_ext <;> simp only [gmul, gneg] <;> rat_ring

theorem gneg_mul (x y : GaussianRat) : gmul (gneg x) y = gneg (gmul x y) := by
  rw [gmul_comm, gmul_neg, gmul_comm]

theorem gneg_neg (x : GaussianRat) : gneg (gneg x) = x := by
  cases x
  apply gaussian_ext <;> simp only [gneg] <;> rat_ring

theorem gneg_zero : gneg gzero = gzero := by decide

theorem gconj_add (x y : GaussianRat) : gconj (gadd x y) = gadd (gconj x) (gconj y) := by
  cases x; cases y
  apply gaussian_ext <;> simp only [gconj, gadd] <;> rat_ring

theorem gconj_zero : gconj gzero = gzero := by decide
theorem gconj_one : gconj gone = gone := by decide
theorem gconj_gi : gconj gi = gneg gi := by decide

theorem gconj_mul_self (z : GaussianRat) : gmul (gconj z) z = ⟨gnorm z, 0⟩ := by
  cases z
  apply gaussian_ext <;> simp only [gconj, gmul, gnorm] <;> rat_ring

theorem im_zero_of_eq_gconj {z : GaussianRat} (h : gconj z = z) : z.im = 0 := by
  have him : -z.im = z.im := congrArg GaussianRat.im h
  have h2 : (2 : Q) * z.im = 0 := by
    calc (2 : Q) * z.im = z.im + z.im := by rat_ring
      _ = -z.im + z.im := by rw [him]
      _ = 0 := by rat_ring
  rcases Q.mul_eq_zero.mp h2 with h20 | hz0
  · exact absurd h20 (by decide)
  · exact hz0

def ginv (z : GaussianRat) : GaussianRat :=
  ⟨z.re / gnorm z, -z.im / gnorm z⟩

theorem gmul_ginv_cancel {z : GaussianRat} (hz : z ≠ gzero) : gmul z (ginv z) = gone := by
  have hn : gnorm z ≠ 0 := fun h0 => hz ((gnorm_eq_zero_iff z).mp h0)
  rcases z with ⟨a, b⟩
  apply gaussian_ext <;> simp only [gmul, ginv, gnorm, gone, Q.div_def]
  · have h1 : a * (a * (a * a + b * b)⁻¹) - b * (-b * (a * a + b * b)⁻¹) =
        (a * a + b * b) * (a * a + b * b)⁻¹ := by rat_ring
    dsimp only [gnorm] at hn
    rw [h1, Q.mul_inv_cancel _ hn]
  · rat_ring

theorem ginv_gmul_cancel {z : GaussianRat} (hz : z ≠ gzero) : gmul (ginv z) z = gone := by
  rw [gmul_comm, gmul_ginv_cancel hz]

theorem gone_ne_gzero : gone ≠ gzero := by decide

/-! ## Finite sums over `Fin n` -/

def sumFin : (n : Nat) → (Fin n → GaussianRat) → GaussianRat
  | 0, _ => gzero
  | m + 1, f =>
      gadd (sumFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨m, Nat.lt_succ_self m⟩)

theorem sumFin_add {n : Nat} (f g : Fin n → GaussianRat) :
    sumFin n (fun i => gadd (f i) (g i)) = gadd (sumFin n f) (sumFin n g) := by
  induction n with
  | zero => simp [sumFin, gadd_zero]
  | succ m ih =>
    simp only [sumFin, ih]
    have : Std.Associative gadd := ⟨gadd_assoc⟩
    have : Std.Commutative gadd := ⟨gadd_comm⟩
    ac_rfl

theorem sumFin_mul_left {n : Nat} (c : GaussianRat) (f : Fin n → GaussianRat) :
    gmul c (sumFin n f) = sumFin n (fun i => gmul c (f i)) := by
  induction n with
  | zero => simp [sumFin, gmul_zero]
  | succ m ih => simp only [sumFin, gmul_add, ih]

theorem sumFin_mul_right {n : Nat} (f : Fin n → GaussianRat) (c : GaussianRat) :
    gmul (sumFin n f) c = sumFin n (fun i => gmul (f i) c) := by
  induction n with
  | zero => simp [sumFin, gzero_mul]
  | succ m ih => simp only [sumFin, gadd_mul, ih]

theorem sumFin_conj {n : Nat} (f : Fin n → GaussianRat) :
    gconj (sumFin n f) = sumFin n (fun i => gconj (f i)) := by
  induction n with
  | zero => exact gconj_zero
  | succ m ih => simp only [sumFin, gconj_add, ih]

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => gzero) = gzero := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumFin, ih, gadd_zero]

theorem sumFin_congr {n : Nat} (f g : Fin n → GaussianRat) (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  congr 1; funext i; exact h i

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → GaussianRat) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
      sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumFin]; exact (sumFin_zero n).symm
  | succ m ih => simp only [sumFin, ih, ← sumFin_add]

theorem sumFin_single {n : Nat} (k : Fin n) (v : GaussianRat) :
    sumFin n (fun i => if i = k then v else gzero) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [sumFin]
    by_cases hkm : k.val = m
    · have hk_eq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = k := Fin.ext hkm.symm
      have hprev : sumFin m (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = k then v else gzero) = gzero := by
        refine (sumFin_congr _ (fun _ => gzero) ?_).trans (sumFin_zero m)
        intro i
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ k := by
          intro e; have := congrArg Fin.val e; dsimp at this; omega
        rw [if_neg hne]
      rw [hprev, if_pos hk_eq, gzero_add]
    · have hk_lt : k.val < m := by omega
      let k' : Fin m := ⟨k.val, hk_lt⟩
      have hlast_ne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ k := by
        intro e; have := congrArg Fin.val e; dsimp at this; omega
      have hprev : (fun i : Fin m => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = k then v else gzero) =
          (fun i : Fin m => if i = k' then v else gzero) := by
        funext i
        by_cases hik : i = k'
        · subst hik
          have heq : (⟨k.val, Nat.lt_succ_of_lt hk_lt⟩ : Fin (m + 1)) = k := Fin.ext rfl
          rw [if_pos heq, if_pos rfl]
        · have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ k := by
            intro e; apply hik; have ev := congrArg Fin.val e; dsimp at ev; exact Fin.ext ev
          rw [if_neg hne, if_neg hik]
      rw [hprev, ih k', if_neg hlast_ne, gadd_zero]

theorem sumFin_single_symm {n : Nat} (k : Fin n) (v : GaussianRat) :
    sumFin n (fun i => if k = i then v else gzero) = v := by
  have heq : (fun i : Fin n => if k = i then v else gzero) = (fun i => if i = k then v else gzero) := by
    funext i; simp [eq_comm]
  rw [heq, sumFin_single]

theorem sumFin_two_spikes {n : Nat} (a b : Fin n) (hab : a ≠ b) (va vb : GaussianRat) :
    sumFin n (fun i => if i = a then va else if i = b then vb else gzero) = gadd va vb := by
  have hsplit : (fun i : Fin n => if i = a then va else if i = b then vb else gzero) =
      (fun i => gadd (if i = a then va else gzero) (if i = b then vb else gzero)) := by
    funext i
    by_cases hia : i = a
    · subst hia; simp [hab, gadd_zero]
    · by_cases hib : i = b
      · subst hib; simp [hia, gzero_add]
      · simp [hia, hib, gadd_zero]
  rw [hsplit, sumFin_add, sumFin_single, sumFin_single]

/-! ## `n × n` matrices over `GaussianRat` as a `CayleyStep.StarAlg` -/

abbrev QiMat (n : Nat) := Fin n → Fin n → GaussianRat
abbrev QiVec (n : Nat) := Fin n → GaussianRat

def mzero (n : Nat) : QiMat n := fun _ _ => gzero
def mone (n : Nat) : QiMat n := fun i j => if i = j then gone else gzero
def madd {n : Nat} (A B : QiMat n) : QiMat n := fun i j => gadd (A i j) (B i j)
def mneg {n : Nat} (A : QiMat n) : QiMat n := fun i j => gneg (A i j)
def mmul {n : Nat} (A B : QiMat n) : QiMat n :=
  fun i j => sumFin n (fun k => gmul (A i k) (B k j))
def mstar {n : Nat} (A : QiMat n) : QiMat n := fun i j => gconj (A j i)
def miu (n : Nat) : QiMat n := fun i j => if i = j then gi else gzero

def vzero (n : Nat) : QiVec n := fun _ => gzero
def matVec {n : Nat} (A : QiMat n) (v : QiVec n) : QiVec n :=
  fun i => sumFin n (fun j => gmul (A i j) (v j))

theorem matVec_mul {n : Nat} (A B : QiMat n) (v : QiVec n) :
    matVec (mmul A B) v = matVec A (matVec B v) := by
  funext i; unfold matVec mmul
  have h1 : sumFin n (fun j => gmul (sumFin n (fun k => gmul (A i k) (B k j))) (v j)) =
      sumFin n (fun j => sumFin n (fun k => gmul (A i k) (gmul (B k j) (v j)))) := by
    apply sumFin_congr; intro j
    rw [sumFin_mul_right]
    apply sumFin_congr; intro k; exact gmul_assoc _ _ _
  rw [h1, sumFin_swap]
  apply sumFin_congr; intro k
  rw [sumFin_mul_left]

theorem matVec_one {n : Nat} (v : QiVec n) : matVec (mone n) v = v := by
  funext i; unfold matVec mone
  have h : (fun j : Fin n => gmul (if i = j then gone else gzero) (v j)) =
      (fun j => if i = j then v i else gzero) := by
    funext j; by_cases hij : i = j
    · subst hij; simp [gone_mul]
    · simp [hij, gzero_mul]
  rw [h, sumFin_single_symm]

theorem matVec_zero {n : Nat} (A : QiMat n) : matVec A (vzero n) = vzero n := by
  funext i; unfold matVec vzero
  refine (sumFin_congr _ (fun _ => gzero) ?_).trans (sumFin_zero n)
  intro j; exact gmul_zero _

theorem mmul_assoc {n : Nat} (A B C : QiMat n) : mmul (mmul A B) C = mmul A (mmul B C) := by
  funext i j; unfold mmul
  have h1 : sumFin n (fun l => gmul (sumFin n (fun k => gmul (A i k) (B k l))) (C l j)) =
      sumFin n (fun l => sumFin n (fun k => gmul (A i k) (gmul (B k l) (C l j)))) := by
    apply sumFin_congr; intro l
    rw [sumFin_mul_right]
    apply sumFin_congr; intro k; exact gmul_assoc _ _ _
  rw [h1, sumFin_swap]
  apply sumFin_congr; intro k
  rw [sumFin_mul_left]

theorem mone_mul {n : Nat} (A : QiMat n) : mmul (mone n) A = A := by
  funext i j; unfold mmul mone
  have h : (fun k : Fin n => gmul (if i = k then gone else gzero) (A k j)) =
      (fun k => if i = k then A i j else gzero) := by
    funext k; by_cases hik : i = k
    · subst hik; simp [gone_mul]
    · simp [hik, gzero_mul]
  rw [h, sumFin_single_symm]

theorem mmul_one {n : Nat} (A : QiMat n) : mmul A (mone n) = A := by
  funext i j; unfold mmul mone
  have h : (fun k : Fin n => gmul (A i k) (if k = j then gone else gzero)) =
      (fun k => if k = j then A i j else gzero) := by
    funext k; by_cases hkj : k = j
    · subst hkj; simp [gmul_one]
    · simp [hkj, gmul_zero]
  rw [h, sumFin_single]

/-- `n × n` matrices over `ℚ(i)` with conjugate transpose form a `CayleyStep.StarAlg`. -/
def qiMatStarAlg (n : Nat) : CayleyStep.StarAlg (QiMat n) where
  zero := mzero n
  one := mone n
  add := madd
  mul := mmul
  neg := mneg
  star := mstar
  iu := miu n
  add_assoc := fun a b c => by funext i j; exact gadd_assoc _ _ _
  add_comm := fun a b => by funext i j; exact gadd_comm _ _
  add_zero := fun a => by funext i j; exact gadd_zero _
  add_neg := fun a => by funext i j; exact gadd_neg _
  mul_assoc := mmul_assoc
  one_mul := mone_mul
  mul_one := mmul_one
  left_distrib := fun a b c => by
    funext i j; unfold mmul madd
    rw [← sumFin_add]
    apply sumFin_congr; intro k; exact gmul_add _ _ _
  right_distrib := fun a b c => by
    funext i j; unfold mmul madd
    rw [← sumFin_add]
    apply sumFin_congr; intro k; exact gadd_mul _ _ _
  star_add := fun a b => by funext i j; exact gconj_add _ _
  star_mul := fun a b => by
    funext i j; unfold mstar mmul
    rw [sumFin_conj]
    apply sumFin_congr; intro k
    rw [gconj_mul, gmul_comm]
  star_star := fun a => by funext i j; exact gconj_involutive _
  star_one := by
    funext i j; unfold mstar mone
    by_cases hij : j = i
    · subst hij; simp [gconj_one]
    · have hji : i ≠ j := Ne.symm hij
      simp [hij, hji, gconj_zero]
  iu_central := fun a => by
    funext i j; unfold mmul miu
    have hl : (fun k : Fin n => gmul (if i = k then gi else gzero) (a k j)) =
        (fun k => if i = k then gmul gi (a i j) else gzero) := by
      funext k; by_cases hik : i = k
      · subst hik; simp
      · simp [hik, gzero_mul]
    have hr : (fun k : Fin n => gmul (a i k) (if k = j then gi else gzero)) =
        (fun k => if k = j then gmul (a i j) gi else gzero) := by
      funext k; by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj, gmul_zero]
    rw [hl, hr, sumFin_single_symm, sumFin_single, gmul_comm]
  iu_sq := by
    funext i j; unfold mmul miu mneg mone
    have h : (fun k : Fin n => gmul (if i = k then gi else gzero) (if k = j then gi else gzero)) =
        (fun k => if k = j then (if i = j then gmul gi gi else gzero) else gzero) := by
      funext k
      by_cases hkj : k = j
      · subst hkj; by_cases hij : i = k <;> simp [hij, gzero_mul]
      · simp [hkj, gmul_zero]
    rw [h, sumFin_single, gi_square]
    by_cases hij : i = j <;> simp [hij, gneg_zero]
  star_iu := by
    funext i j; unfold mstar miu mneg
    by_cases hij : j = i
    · subst hij; simp [gconj_gi]
    · have hji : i ≠ j := Ne.symm hij
      simp [hij, hji, gconj_zero, gneg_zero]

/-! ## Hermitian inner product and injectivity of `I + i H` -/

def hermInner {n : Nat} (u v : QiVec n) : GaussianRat :=
  sumFin n (fun i => gmul (gconj (u i)) (v i))

theorem rat_add_eq_zero_of_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      change 0 * x.den ≤ x.num * 1 at ha
      change 0 * y.den ≤ y.num * 1 at hb
      change Q.mk (RawRat.add x y) = 0 at h
      rw [Q.mk_eq_zero_iff] at h
      dsimp [RawRat.add] at h
      change Q.mk x = 0 ∧ Q.mk y = 0
      rw [Q.mk_eq_zero_iff, Q.mk_eq_zero_iff]
      have hxd := x.den_pos
      have hyd := y.den_pos
      have hx0 : 0 * x.den = 0 := Int.zero_mul _
      have hy0 : 0 * y.den = 0 := Int.zero_mul _
      have h1 : 0 ≤ x.num * y.den := Int.mul_nonneg (by omega) (Int.le_of_lt hyd)
      have h2 : 0 ≤ y.num * x.den := Int.mul_nonneg (by omega) (Int.le_of_lt hxd)
      have hxn0 : x.num * y.den = 0 := by omega
      have hyn0 : y.num * x.den = 0 := by omega
      exact ⟨(int_mul_eq_zero hxn0).resolve_right (by omega),
             (int_mul_eq_zero hyn0).resolve_right (by omega)⟩

theorem hermInner_self_eq_zero {n : Nat} {v : QiVec n} (h : (hermInner v v).re = 0) :
    v = vzero n := by
  unfold hermInner at h
  -- Prove by induction on n: `(sumFin n fun i => gmul (gconj (v i)) (v i)).re ≥ 0`, and `= 0 → ∀ i, v i = gzero`.
  have hgen : ∀ (m : Nat) (w : Fin m → GaussianRat),
      0 ≤ (sumFin m (fun i => gmul (gconj (w i)) (w i))).re ∧
      ((sumFin m (fun i => gmul (gconj (w i)) (w i))).re = 0 → ∀ i : Fin m, w i = gzero) := by
    intro m
    induction m with
    | zero =>
      intro _
      change (0 : Q) ≤ 0 ∧ _
      exact ⟨by decide, fun _ i => Fin.elim0 i⟩
    | succ m ih =>
      intro w
      let w' : Fin m → GaussianRat := fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      obtain ⟨hnn', hz'⟩ := ih w'
      have hre_step : (sumFin (m + 1) (fun i => gmul (gconj (w i)) (w i))).re =
          (sumFin m (fun i => gmul (gconj (w' i)) (w' i))).re + gnorm (w ⟨m, Nat.lt_succ_self m⟩) := by
        simp only [sumFin, gconj_mul_self, gadd]; rfl
      have hgn := gnorm_nonnegative (w ⟨m, Nat.lt_succ_self m⟩)
      refine ⟨hre_step ▸ Q.add_nonneg hnn' hgn, ?_⟩
      intro hsum0
      rw [hre_step] at hsum0
      obtain ⟨hA0, hB0⟩ := rat_add_eq_zero_of_nonneg hnn' hgn hsum0
      intro i
      by_cases him : i.val = m
      · have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
        rw [hieq]
        exact (gnorm_eq_zero_iff _).mp hB0
      · have hilt : i.val < m := by omega
        have hieq : i = ⟨i.val, Nat.lt_succ_of_lt hilt⟩ := Fin.ext rfl
        rw [hieq]
        exact hz' hA0 ⟨i.val, hilt⟩
  funext i
  exact (hgen n v).2 h i

theorem hermInner_selfAdjoint_im_zero {n : Nat} {H : QiMat n} (hH : mstar H = H) (v : QiVec n) :
    (hermInner v (matVec H v)).im = 0 := by
  apply im_zero_of_eq_gconj
  unfold hermInner matVec
  rw [sumFin_conj]
  have h1 : sumFin n (fun i => gconj (gmul (gconj (v i)) (sumFin n (fun j => gmul (H i j) (v j))))) =
      sumFin n (fun i => sumFin n (fun j => gmul (gconj (v j)) (gmul (H j i) (v i)))) := by
    apply sumFin_congr; intro i
    rw [gconj_mul, gconj_involutive, sumFin_conj, sumFin_mul_left]
    apply sumFin_congr; intro j
    have hHji : gconj (H i j) = H j i := congrFun (congrFun hH j) i
    rw [gconj_mul, hHji]
    have : Std.Associative gmul := ⟨gmul_assoc⟩
    have : Std.Commutative gmul := ⟨gmul_comm⟩
    ac_rfl
  rw [h1, sumFin_swap]
  apply sumFin_congr; intro j
  rw [sumFin_mul_left]

/-- For self-adjoint `H`, `(I + i H) v = 0 → v = 0`. -/
theorem one_add_ih_injective {n : Nat} {H : QiMat n} (hH : mstar H = H)
    (v : QiVec n) (hv : matVec (madd (mone n) (mmul (miu n) H)) v = vzero n) :
    v = vzero n := by
  apply hermInner_self_eq_zero
  -- Compute hermInner v (matVec (I + i H) v):
  have h0 : hermInner v (matVec (madd (mone n) (mmul (miu n) H)) v) = gzero := by
    rw [hv]; unfold hermInner vzero
    refine (sumFin_congr _ (fun _ => gzero) ?_).trans (sumFin_zero n)
    intro i; exact gmul_zero _
  have hiu_H : mmul (miu n) H = fun i j => gmul gi (H i j) := by
    funext i j; unfold mmul miu
    have h : (fun k : Fin n => gmul (if i = k then gi else gzero) (H k j)) =
        (fun k => if i = k then gmul gi (H i j) else gzero) := by
      funext k; by_cases hik : i = k
      · subst hik; simp
      · simp [hik, gzero_mul]
    rw [h, sumFin_single_symm]
  have hsplit_vec : matVec (madd (mone n) (mmul (miu n) H)) v =
      fun i => gadd (v i) (gmul gi (matVec H v i)) := by
    funext i
    have hmat : matVec (madd (mone n) (mmul (miu n) H)) v i =
        gadd (matVec (mone n) v i) (matVec (mmul (miu n) H) v i) := by
      unfold matVec madd
      rw [← sumFin_add]
      apply sumFin_congr; intro j; exact gadd_mul _ _ _
    rw [hmat, matVec_one, hiu_H]
    congr 1; unfold matVec
    rw [sumFin_mul_left]
    apply sumFin_congr; intro j; dsimp only; exact gmul_assoc _ _ _
  have hinner_split : hermInner v (matVec (madd (mone n) (mmul (miu n) H)) v) =
      gadd (hermInner v v) (gmul gi (hermInner v (matVec H v))) := by
    rw [hsplit_vec]; unfold hermInner
    dsimp only
    rw [sumFin_mul_left, ← sumFin_add]
    apply sumFin_congr; intro i
    rw [gmul_add]
    congr 1
    rw [← gmul_assoc, gmul_comm (gconj (v i)) gi, gmul_assoc]
  rw [hinner_split] at h0
  have hre0 := congrArg GaussianRat.re h0
  have himH := hermInner_selfAdjoint_im_zero hH v
  dsimp [gadd, gmul, gi, gzero] at hre0
  rw [himH] at hre0
  -- `(hermInner v v).re + (0 * _ - 1 * 0) = 0`
  have hclean : (hermInner v v).re + ((0 : Q) * (hermInner v (matVec H v)).re - 1 * 0) =
      (hermInner v v).re := by rat_ring
  rwa [hclean] at hre0

/-! ## Constructive Gauss–Jordan matrix inversion over `GaussianRat` -/

def swapIdx {n : Nat} (p q i : Fin n) : Fin n :=
  if i = p then q else if i = q then p else i

theorem swapIdx_invol {n : Nat} (p q i : Fin n) : swapIdx p q (swapIdx p q i) = i := by
  unfold swapIdx
  by_cases hip : i = p
  · subst hip
    by_cases hqp : q = i
    · subst hqp; simp
    · simp [hqp]
  · by_cases hiq : i = q
    · subst hiq; simp
    · simp [hip, hiq]

def swapMat {n : Nat} (p q : Fin n) : QiMat n :=
  fun i j => mone n (swapIdx p q i) j

theorem swapMat_mul {n : Nat} (p q : Fin n) (A : QiMat n) :
    mmul (swapMat p q) A = fun i j => A (swapIdx p q i) j := by
  funext i j; unfold mmul swapMat mone
  have h : (fun k : Fin n => gmul (if swapIdx p q i = k then gone else gzero) (A k j)) =
      (fun k => if swapIdx p q i = k then A (swapIdx p q i) j else gzero) := by
    funext k; by_cases hk : swapIdx p q i = k
    · subst hk; simp [gone_mul]
    · simp [hk, gzero_mul]
  rw [h, sumFin_single_symm]

theorem swapMat_self_inv {n : Nat} (p q : Fin n) :
    mmul (swapMat p q) (swapMat p q) = mone n := by
  rw [swapMat_mul]
  funext i j; unfold swapMat
  rw [swapIdx_invol]

def scaleRowMat {n : Nat} (p : Fin n) (c : GaussianRat) : QiMat n :=
  fun i j => if i = j then (if i = p then c else gone) else gzero

theorem scaleRowMat_mul {n : Nat} (p : Fin n) (c : GaussianRat) (A : QiMat n) :
    mmul (scaleRowMat p c) A = fun i j => if i = p then gmul c (A p j) else A i j := by
  funext i j; unfold mmul scaleRowMat
  have h : (fun k : Fin n => gmul (if i = k then (if i = p then c else gone) else gzero) (A k j)) =
      (fun k => if i = k then (if i = p then gmul c (A p j) else A i j) else gzero) := by
    funext k; by_cases hik : i = k
    · subst hik
      by_cases hip : i = p
      · subst hip; simp
      · simp [hip, gone_mul]
    · simp [hik, gzero_mul]
  rw [h, sumFin_single_symm]

theorem scaleRowMat_inv {n : Nat} (p : Fin n) {c d : GaussianRat} (hcd : gmul c d = gone) :
    mmul (scaleRowMat p c) (scaleRowMat p d) = mone n := by
  rw [scaleRowMat_mul]
  funext i j; unfold scaleRowMat mone
  by_cases hip : i = p
  · subst hip
    by_cases hij : i = j
    · subst hij; simp [hcd]
    · simp [hij, gmul_zero]
  · simp [hip]

def colSpike {n : Nat} (p : Fin n) (u : Fin n → GaussianRat) : QiMat n :=
  fun i j => if j = p then u i else gzero

theorem colSpike_mul {n : Nat} (p : Fin n) (u : Fin n → GaussianRat) (A : QiMat n) :
    mmul (colSpike p u) A = fun i j => gmul (u i) (A p j) := by
  funext i j; unfold mmul colSpike
  have h : (fun k : Fin n => gmul (if k = p then u i else gzero) (A k j)) =
      (fun k => if k = p then gmul (u i) (A p j) else gzero) := by
    funext k; by_cases hkp : k = p
    · subst hkp; simp
    · simp [hkp, gzero_mul]
  rw [h, sumFin_single]

theorem colSpike_sq_zero {n : Nat} (p : Fin n) (u : Fin n → GaussianRat) (hu : u p = gzero) :
    mmul (colSpike p u) (colSpike p u) = mzero n := by
  rw [colSpike_mul]
  funext i j; unfold colSpike mzero
  by_cases hjp : j = p
  · subst hjp; simp [hu, gmul_zero]
  · simp [hjp, gmul_zero]

theorem elimCol_inv {n : Nat} (p : Fin n) (u : Fin n → GaussianRat) (hu : u p = gzero) :
    mmul (madd (mone n) (colSpike p u)) (madd (mone n) (mneg (colSpike p u))) = mone n ∧
    mmul (madd (mone n) (mneg (colSpike p u))) (madd (mone n) (colSpike p u)) = mone n := by
  let S := qiMatStarAlg n
  have h1 := CayleyStep.one_add_mul_one_sub S (colSpike p u)
  have h2 := CayleyStep.one_sub_mul_one_add S (colSpike p u)
  change mmul (madd (mone n) (colSpike p u)) (madd (mone n) (mneg (colSpike p u))) =
      madd (mone n) (mneg (mmul (colSpike p u) (colSpike p u))) at h1
  change mmul (madd (mone n) (mneg (colSpike p u))) (madd (mone n) (colSpike p u)) =
      madd (mone n) (mneg (mmul (colSpike p u) (colSpike p u))) at h2
  have hz : madd (mone n) (mneg (mzero n)) = mone n := by
    funext i j; simp [madd, mneg, mzero, gneg_zero, gadd_zero]
  rw [colSpike_sq_zero p u hu, hz] at h1 h2
  exact ⟨h1, h2⟩

/-- Search for a row `r : Fin n` with `k ≤ r.val` and `A r col ≠ gzero`. -/
def findPivot {n : Nat} (A : QiMat n) (col : Fin n) (k : Nat) : (m : Nat) → m ≤ n → Option (Fin n)
  | 0, _ => none
  | m + 1, hm =>
      if k ≤ m ∧ A ⟨m, hm⟩ col ≠ gzero then some ⟨m, hm⟩
      else findPivot A col k m (Nat.le_of_lt hm)

theorem findPivot_spec {n : Nat} (A : QiMat n) (col : Fin n) (k : Nat) :
    ∀ (m : Nat) (hm : m ≤ n),
      (match findPivot A col k m hm with
       | some r => k ≤ r.val ∧ A r col ≠ gzero
       | none => ∀ r : Fin n, r.val < m → k ≤ r.val → A r col = gzero)
  | 0, _ => fun r hr => absurd hr (Nat.not_lt_zero _)
  | m + 1, hm => by
      unfold findPivot
      by_cases hc : k ≤ m ∧ A ⟨m, hm⟩ col ≠ gzero
      · rw [if_pos hc]; exact hc
      · rw [if_neg hc]
        have ih := findPivot_spec A col k m (Nat.le_of_lt hm)
        cases hfp : findPivot A col k m (Nat.le_of_lt hm) with
        | some r => rw [hfp] at ih; exact ih
        | none =>
          rw [hfp] at ih
          intro r hr hkr
          by_cases hrm : r.val = m
          · have hreq : r = ⟨m, hm⟩ := Fin.ext hrm
            rw [hreq]
            by_cases hnz : A ⟨m, hm⟩ col = gzero
            · exact hnz
            · exact absurd ⟨hrm ▸ hkr, hnz⟩ hc
          · exact ih r (by omega) hkr

/-- Every injective `n × n` matrix over `ℚ(i)` has a constructive two-sided inverse. -/
theorem invert_of_injective {n : Nat} (B : QiMat n)
    (hinj : ∀ v : QiVec n, matVec B v = vzero n → v = vzero n) :
    ∃ Binv : QiMat n, mmul B Binv = mone n ∧ mmul Binv B = mone n := by
  -- Prove by induction on `k ≤ n` that columns `< k` can be reduced to `mone n`:
  have hsteps : ∀ (k : Nat), k ≤ n →
      ∃ E F : QiMat n, mmul F E = mone n ∧ mmul E F = mone n ∧
        ∀ (i j : Fin n), j.val < k → mmul E B i j = mone n i j := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨mone n, mone n, mone_mul _, mone_mul _, fun _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨E, F, hFE, hEF, hcols⟩ := ih (Nat.le_of_lt hk)
      let col : Fin n := ⟨k, hk⟩
      let A : QiMat n := mmul E B
      have hfp_spec := findPivot_spec A col k n (Nat.le_refl n)
      cases hfp : findPivot A col k n (Nat.le_refl n) with
      | none =>
        rw [hfp] at hfp_spec
        exfalso
        -- Construct nonzero kernel vector `v` of `A`, hence of `B`!
        let v : QiVec n := fun c =>
          if c.val < k then gneg (A c col)
          else if c = col then gone
          else gzero
        have hAv : matVec A v = vzero n := by
          funext i; unfold matVec vzero
          by_cases hik : i.val < k
          · -- Only c = i and c = col survive!
            have hne_ic : i ≠ col := by intro e; have := congrArg Fin.val e; dsimp [col] at this; omega
            have hterms : (fun c : Fin n => gmul (A i c) (v c)) =
                (fun c => if c = i then gneg (A i col) else if c = col then A i col else gzero) := by
              funext c
              by_cases hck : c.val < k
              · have hAic : A i c = mone n i c := hcols i c hck
                dsimp [v]; rw [if_pos hck, hAic]; unfold mone
                by_cases hic : i = c
                · subst hic; rw [if_pos rfl, if_pos rfl, gone_mul]
                · have hci : c ≠ i := Ne.symm hic
                  have hccol : c ≠ col := by intro e; have := congrArg Fin.val e; dsimp [col] at this; omega
                  rw [if_neg hic, if_neg hci, if_neg hccol, gzero_mul]
              · by_cases hccol : c = col
                · subst hccol
                  have hnci : col ≠ i := Ne.symm hne_ic
                  dsimp [v]; rw [if_neg hck, if_pos rfl, gmul_one, if_neg hnci, if_pos rfl]
                · have hci : c ≠ i := by intro e; subst e; exact hck hik
                  dsimp [v]; rw [if_neg hck, if_neg hccol, gmul_zero, if_neg hci, if_neg hccol]
            rw [hterms, sumFin_two_spikes i col hne_ic, gneg_add_cancel]
          · -- k ≤ i.val: every term is gzero!
            have hk_le_i : k ≤ i.val := by omega
            refine (sumFin_congr _ (fun _ => gzero) ?_).trans (sumFin_zero n)
            intro c
            by_cases hck : c.val < k
            · have hAic : A i c = mone n i c := hcols i c hck
              have hic : i ≠ c := by intro e; subst e; omega
              rw [hAic]; unfold mone; rw [if_neg hic, gzero_mul]
            · by_cases hccol : c = col
              · subst hccol
                rw [hfp_spec i i.isLt hk_le_i, gzero_mul]
              · dsimp [v]; rw [if_neg hck, if_neg hccol, gmul_zero]
        have hBv : matVec B v = vzero n := by
          have h1 : matVec F (matVec A v) = matVec F (vzero n) := congrArg (matVec F) hAv
          dsimp [A] at h1
          rw [← matVec_mul, ← mmul_assoc, hFE, mone_mul, matVec_zero] at h1
          exact h1
        have hv0 := hinj v hBv
        have hvcol := congrFun hv0 col
        dsimp [v, vzero] at hvcol
        have hnotlt : ¬ col.val < k := by dsimp [col]; omega
        rw [if_neg hnotlt, if_pos rfl] at hvcol
        exact gone_ne_gzero hvcol
      | some p =>
        rw [hfp] at hfp_spec
        obtain ⟨hkp, hp_nz⟩ := hfp_spec
        -- Step 1: swap p and col
        let S := swapMat p col
        let A1 := mmul S A
        have hA1_piv : A1 col col = A p col := by
          dsimp [A1, S]; rw [swapMat_mul]; dsimp only
          have : swapIdx p col col = p := by
            unfold swapIdx
            by_cases hcp : col = p
            · rw [if_pos hcp]; exact hcp
            · simp [hcp]
          rw [this]
        have hA1_cols : ∀ (i j : Fin n), j.val < k → A1 i j = mone n i j := by
          intro i j hj
          dsimp [A1, S]; rw [swapMat_mul]; dsimp only [A]
          rw [hcols (swapIdx p col i) j hj]
          unfold mone swapIdx
          have hjp : j ≠ p := by intro e; subst e; omega
          have hjc : j ≠ col := by intro e; have := congrArg Fin.val e; dsimp [col] at this; omega
          by_cases hip : i = p
          · subst hip
            rw [if_pos rfl, if_neg (Ne.symm hjc), if_neg (Ne.symm hjp)]
          · by_cases hic : i = col
            · subst hic
              rw [if_neg hip, if_pos rfl, if_neg (Ne.symm hjp), if_neg (Ne.symm hjc)]
            · rw [if_neg hip, if_neg hic]
        -- Step 2: scale row `col` by `ginv (A1 col col)`
        let piv := A1 col col
        have hpiv_nz : piv ≠ gzero := by dsimp [piv]; rw [hA1_piv]; exact hp_nz
        let D := scaleRowMat col (ginv piv)
        let Dinv := scaleRowMat col piv
        have hDDinv : mmul D Dinv = mone n := scaleRowMat_inv col (ginv_gmul_cancel hpiv_nz)
        have hDinvD : mmul Dinv D = mone n := scaleRowMat_inv col (gmul_ginv_cancel hpiv_nz)
        let A2 := mmul D A1
        have hA2_piv : A2 col col = gone := by
          dsimp [A2, D]; rw [scaleRowMat_mul]
          simp [piv, ginv_gmul_cancel hpiv_nz]
        have hA2_cols : ∀ (i j : Fin n), j.val < k → A2 i j = mone n i j := by
          intro i j hj
          dsimp [A2, D]; rw [scaleRowMat_mul]; dsimp only
          by_cases hic : i = col
          · subst hic
            have hcol_j : col ≠ j := by intro e; have := congrArg Fin.val e; dsimp [col] at this; omega
            rw [if_pos rfl, hA1_cols col j hj]; unfold mone
            rw [if_neg hcol_j, gmul_zero]
          · rw [if_neg hic, hA1_cols i j hj]
        -- Step 3: eliminate off-diagonal entries of column `col`
        let u : Fin n → GaussianRat := fun i => if i = col then gzero else A2 i col
        have hu_col : u col = gzero := by simp [u]
        let L := madd (mone n) (mneg (colSpike col u))
        let Linv := madd (mone n) (colSpike col u)
        obtain ⟨hLinvL, hLLinv⟩ := elimCol_inv col u hu_col
        let A3 := mmul L A2
        have hA3_eval : ∀ (i j : Fin n), A3 i j = gadd (A2 i j) (gneg (gmul (u i) (A2 col j))) := by
          intro i j
          dsimp [A3, L]
          have hdist : mmul (madd (mone n) (mneg (colSpike col u))) A2 =
              madd (mmul (mone n) A2) (mmul (mneg (colSpike col u)) A2) :=
            (qiMatStarAlg n).right_distrib _ _ _
          have hneg_m : mmul (mneg (colSpike col u)) A2 = mneg (mmul (colSpike col u) A2) :=
            CayleyStep.neg_mul (qiMatStarAlg n) _ _
          rw [hdist, mone_mul, hneg_m, colSpike_mul]; rfl
        have hA3_cols : ∀ (i j : Fin n), j.val < k + 1 → A3 i j = mone n i j := by
          intro i j hj
          rw [hA3_eval]
          by_cases hjk : j.val < k
          · have hcol_j : A2 col j = gzero := by
              rw [hA2_cols col j hjk]; unfold mone
              have hne : col ≠ j := by intro e; have := congrArg Fin.val e; dsimp [col] at this; omega
              rw [if_neg hne]
            rw [hcol_j, gmul_zero, gneg_zero, gadd_zero, hA2_cols i j hjk]
          · have hjeq : j = col := Fin.ext (by dsimp [col]; omega)
            subst hjeq
            rw [hA2_piv, gmul_one]
            by_cases hic : i = col
            · subst hic
              dsimp [u]; rw [if_pos rfl, gneg_zero, gadd_zero, hA2_piv]; unfold mone; simp
            · dsimp [u]; rw [if_neg hic, gadd_neg]; unfold mone; rw [if_neg hic]
        -- Assemble updated E' = L * (D * (S * E)) and F' = F * (S * (Dinv * Linv)):
        let E' := mmul L (mmul D (mmul S E))
        let F' := mmul F (mmul S (mmul Dinv Linv))
        have hSS : mmul S S = mone n := swapMat_self_inv p col
        have hF'E' : mmul F' E' = mone n := by
          dsimp [E', F']
          calc mmul (mmul F (mmul S (mmul Dinv Linv))) (mmul L (mmul D (mmul S E)))
              = mmul F (mmul S (mmul Dinv (mmul (mmul Linv L) (mmul D (mmul S E))))) := by
                  simp only [mmul_assoc]
            _ = mmul F (mmul S (mmul (mmul Dinv D) (mmul S E))) := by
                  rw [hLinvL, mone_mul]; simp only [mmul_assoc]
            _ = mmul F (mmul (mmul S S) E) := by
                  rw [hDinvD, mone_mul]; simp only [mmul_assoc]
            _ = mone n := by rw [hSS, mone_mul, hFE]
        have hE'F' : mmul E' F' = mone n := by
          dsimp [E', F']
          calc mmul (mmul L (mmul D (mmul S E))) (mmul F (mmul S (mmul Dinv Linv)))
              = mmul L (mmul D (mmul S (mmul (mmul E F) (mmul S (mmul Dinv Linv))))) := by
                  simp only [mmul_assoc]
            _ = mmul L (mmul D (mmul (mmul S S) (mmul Dinv Linv))) := by
                  rw [hEF, mone_mul]; simp only [mmul_assoc]
            _ = mmul L (mmul (mmul D Dinv) Linv) := by
                  rw [hSS, mone_mul]; simp only [mmul_assoc]
            _ = mone n := by rw [hDDinv, mone_mul, hLLinv]
        have hE'B : mmul E' B = A3 := by
          dsimp [E', A3, A2, A1, A]
          simp only [mmul_assoc]
        refine ⟨E', F', hF'E', hE'F', ?_⟩
        rw [hE'B]
        exact hA3_cols
  obtain ⟨E, F, hFE, _, hcols⟩ := hsteps n (Nat.le_refl n)
  have hEB : mmul E B = mone n := by
    funext i j; exact hcols i j j.isLt
  have hBE_eq_F : B = F := by
    calc B = mmul (mone n) B := (mone_mul B).symm
      _ = mmul (mmul F E) B := by rw [hFE]
      _ = mmul F (mmul E B) := mmul_assoc F E B
      _ = mmul F (mone n) := by rw [hEB]
      _ = F := mmul_one F
  exact ⟨E, hBE_eq_F ▸ hFE, hEB⟩

/-- Main invertibility theorem (`OWE-9504`): for every `n : Nat` and every self-adjoint `n × n`
matrix `H` over `ℚ(i)`, `I + i H` has a constructive two-sided inverse over `ℚ(i)`. -/
theorem one_add_ih_invertible {n : Nat} (H : QiMat n) (hH : mstar H = H) :
    ∃ Binv : QiMat n,
      mmul (madd (mone n) (mmul (miu n) H)) Binv = mone n ∧
      mmul Binv (madd (mone n) (mmul (miu n) H)) = mone n :=
  invert_of_injective (madd (mone n) (mmul (miu n) H)) (one_add_ih_injective hH)

/-- Unconditional Cayley step unitarity and expectation conservation on `n × n` matrices over
`ℚ(i)`: no external inverse hypothesis is needed. -/
theorem qi_cayley_unitary_and_conserves {n : Nat} (H : QiMat n) (hH : mstar H = H) :
    ∃ U : QiMat n,
      mmul (mstar U) U = mone n ∧
      mmul U (mstar U) = mone n ∧
      mmul (mmul (mstar U) H) U = H := by
  let S := qiMatStarAlg n
  obtain ⟨Binv, h1, h2⟩ := one_add_ih_invertible H hH
  let U := S.mul Binv (S.add S.one (S.neg (S.mul S.iu H)))
  have hunit := CayleyStep.cayley_unitary S H Binv hH h1 h2
  have hcons := CayleyStep.cayley_conserves S H Binv hH h1 h2
  exact ⟨U, hunit.1, hunit.2, hcons⟩

end PhaseKernels.QiMatrixCayley
