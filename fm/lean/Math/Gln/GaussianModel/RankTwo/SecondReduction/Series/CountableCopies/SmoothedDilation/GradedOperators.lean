import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Dilation
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.ExplicitKernels
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.PolynomialOperators

noncomputable section
namespace RankTwoForms.Integers.Series.Smooth
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Polynomial Gauss Finset
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker

variable {τ : Scale} {Q Q' : Width τ} {R : (τ → Qbar) → Prop} {L L' : Lin} {κ κ' κ'' : Type} [Finite κ] [Finite κ'] [Finite κ'']
  {𝒜 : Acts Q R L} {ℬ : Acts Q' R L} {𝒥 : Acts (Q.mul Q') R L} {T T' : τ → ℕ → Qbar[X] → Qbar[X]} {n : τ → ℕ}

variable (𝒜 ℬ 𝒥) in
structure Kron : Prop where
  kronecker {a b} : Entries R a → Entries R b → (𝒥.act fun i => (a i ⊗ₖ b i).submatrix (Q.split Q' i) (Q.split Q' i)) = 𝒜.act a * ℬ.act b

theorem Kron.map (j : Kron 𝒜 ℬ 𝒥) (φ : Hom L L') : Kron (𝒜.map φ) (ℬ.map φ) (𝒥.map φ) :=
  ⟨fun a b => by simp only [Acts.map_act, j.kronecker a b, Hom.onMap_mul]⟩

theorem Kron.op [RingClosed R] (h : Kron 𝒜 ℬ 𝒥) {ι ι' : τ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] (A : Space Q ι κ) (B : Space Q' ι' Unit) {a b}
    (p : Entries R a) (q : Entries R b) : (𝒥.op (Gauss.product A B) (Gauss.product A B) fun i => a i ⊗ₖ b i) = 𝒜.op A A a * each κ (ℬ.op B B b) := by
  have := Fintype.ofFinite κ
  have e (k' k) : Space.part (Gauss.product A B) (Gauss.product A B) (fun i => a i ⊗ₖ b i) k' k =
      fun i => (A.part A a k' k i ⊗ₖ B.part B b () () i).submatrix (Q.split Q' i) (Q.split Q' i) := by
    ext i u v
    obtain ⟨u, rfl⟩ := (Q.split Q' i).symm.surjective u; obtain ⟨v, rfl⟩ := (Q.split Q' i).symm.surjective v
    simp only [Space.part, Matrix.of_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, sum_mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    rw [ite_zero_mul_ite_zero]; congr 1; simp [Prod.ext_iff]; tauto
  ext x k
  simp [Acts.op_apply, e, h.kronecker (p.part A A _ _) (q.part B B _ _), each_apply]

theorem Kron.each_weight [RingClosed R] [Ranked L] (j : Kron 𝒜 ℬ 𝒥) {w} (h : IsWeight R w) : each κ (weight ℬ w) = Gauss.diag κ 𝒥 fun i _ => w i := by
  have := j.op (.monomials Q κ) (.block Q') .one h.entries
  rw [op_monomials_one, one_mul, Acts.op_block] at this
  exact this.symm.trans (by simp only [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal, one_mul]; rfl)

variable (κ κ' 𝒥) in
@[irreducible] def graded (T : τ → ℕ → Qbar[X] → Qbar[X]) : L.Map κ κ' :=
  𝒥.op (plane Q Q' κ) (plane Q Q' κ') fun i => .blockDiagonal fun l : Fin (Q' i) =>
    operMatrix (Nat.card κ' * Q ·) (Nat.card κ * Q ·) (T · l) i

variable (R) in
def IsGraded (T : τ → ℕ → Qbar[X] → Qbar[X]) : Prop := ∀ l, Short l → IsOper R fun i => T i (l i)

theorem graded_map [RingClosed R] (φ : Hom L L') : graded κ κ' (𝒥.map φ) T = φ.onMap (graded κ κ' 𝒥 T) := by unfold graded; exact Acts.map_op ..

theorem graded_eq_diag {w : τ → ℕ → ℕ → Qbar} (e : ∀ i l u v, (T i l (X ^ v)).coeff u = if u = v then w i u l else 0) :
    graded κ κ 𝒥 T = Gauss.diag κ 𝒥 w := by
  unfold graded Gauss.diag; refine congrArg (𝒥.op (plane Q Q' κ) (plane Q Q' κ)) ?_
  ext i ⟨u, l⟩ ⟨v, l'⟩
  by_cases h : l = l' <;> simp [Matrix.blockDiagonal_apply, operMatrix, Matrix.diagonal_apply, e, h, Fin.val_inj]

variable [PolyClosed R] [Q.Linear]

omit [Q.Linear] in
theorem widens (j : Kron 𝒜 ℬ 𝒥) : 𝒜.Widens 𝒥 := fun _ h => (j.kronecker h .one).trans (by rw [ℬ.act_one, mul_one])

theorem graded_const (j : Kron 𝒜 ℬ 𝒥) {T} (h : IsOper R T) : 𝒜.oper κ κ' T = graded κ κ' 𝒥 fun i _ => T i :=
  ((widens j).op_eq _ _ h.block).trans (by unfold graded; exact congrArg (𝒥.op _ _) (funext fun _ => Matrix.kronecker_one _))

theorem rem_eq_diag (j : Kron 𝒜 ℬ 𝒥) (n : τ → ℕ) : (𝒜.rem κ fun i => X ^ n i) = Gauss.diag κ 𝒥 fun i u _ => if u < n i then 1 else 0 :=
  (graded_const j (.cut n)).trans (graded_eq_diag fun _ _ _ _ => by rw [coeff_modByMonic_X_pow, coeff_X_pow]; grind)

variable [Q'.Linear]

theorem IsGraded.entries (h : IsGraded R T) {k : τ → ℕ} {c : ℕ} :
    Entries R fun i => Matrix.blockDiagonal fun l : Fin (Q' i) => operMatrix k (fun i => c * Q i) (T · l) i := fun x e => by
  obtain ⟨p, e⟩ := (e.mono fun _ ⟨u, v, e⟩ => ⟨(u.1, v.1, u.2, v.2), v.1.2.le, u.2.2.le, by simpa [Matrix.blockDiagonal_apply, operMatrix, Fin.val_inj] using e⟩ :
    ∀ᶠ i in τ.𝒰, ∃ p : ℕ × ℕ × ℕ × ℕ, p.2.1 ≤ c * Q i ∧ p.2.2.1 ≤ Q' i ∧ (if p.2.2.1 = p.2.2.2 then (T i p.2.2.1 (X ^ p.2.1)).coeff p.1 else 0) = x i).choice
  refine SumClosed.congr (SumClosed.ite (fun _ => ?_) fun _ => SumClosed.zero) (e.mono fun _ e => e.2.2)
  exact ((h _ ((Width.Linear.short (Q := Q')).mono (e.mono fun _ e => e.2.1))).poly
    (.X_pow (((Width.Linear.short (Q := Q)).mul c).mono (e.mono fun _ e => e.1)))).coeffs _

theorem graded_congr (h : IsGraded R T) (e : ∀ᶠ i in τ.𝒰, ∀ l < Q' i, ∀ v < Nat.card κ * Q i,
    T i l (X ^ v) %ₘ X ^ (Nat.card κ' * Q i) = T' i l (X ^ v) %ₘ X ^ (Nat.card κ' * Q i)) : graded κ κ' 𝒥 T = graded κ κ' 𝒥 T' := by
  unfold graded
  exact 𝒥.op_congr _ _ h.entries <| e.mono fun i e => congrArg _ <| by
    ext l u v
    simpa [coeff_modByMonic_X_pow, operMatrix] using congrArg (coeff · u) (e l l.2 v v.2)

theorem graded_comp {U} (h : IsGraded R T) (h' : IsGraded R T') (u : IsGraded R U) (e : ∀ᶠ i in τ.𝒰, ∀ l < Q' i, ∀ v < Nat.card κ * Q i,
    U i l (X ^ v) %ₘ X ^ (Nat.card κ'' * Q i) = T i l (T' i l (X ^ v) %ₘ X ^ (Nat.card κ' * Q i)) %ₘ X ^ (Nat.card κ'' * Q i)) (x) :
    graded κ' κ'' 𝒥 T (graded κ κ' 𝒥 T' x) = graded κ κ'' 𝒥 U x := by
  rw [graded_congr (T' := fun i l p => T i l (T' i l p %ₘ X ^ (Nat.card κ' * Q i))) u e]
  unfold graded; refine (𝒥.op_op _ _ _ h.entries h'.entries x).trans (congrArg (𝒥.op _ _ · x) (funext fun i => ?_))
  rw [← Matrix.blockDiagonal_mul]
  exact congrArg _ (funext fun l => operMatrix_mul ((h (fun _ => l) (.const _)).linear i))

omit [Q'.Linear] in
theorem commute_slant [Ranked L] (j : Kron 𝒜 ℬ 𝒥) {G : L.Map κ κ} {c : ℕ} (le : ∀ᶠ i in τ.𝒰, Q' i ≤ c * Q i)
    (a : ∀ n : τ → ℕ, Commute G (𝒜.rem κ fun i => X ^ n i)) (b : ∀ w, IsWeight R w → Commute G (each κ (weight ℬ w))) (n : τ → ℕ) :
    Commute G (Gauss.diag κ 𝒥 fun i u l => if u < n i + l then 1 else 0) := by
  set E := Gauss.diag κ 𝒥 fun i u l => if u < n i + l then 1 else 0
  suffices h : ∀ m : ℕ, rk (G * E - E * G).range ≤ 2 * (1 / (m + 1)) by
    have := rk_eq_zero.1 ((rk_nonneg _).antisymm' (ge_of_tendsto' (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)) h))
    exact Lin.Map.ext fun x => sub_eq_zero.1 (Lin.Sub.mem_bot.1 (this ▸ Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩))
  intro m
  let e (i) := Q.len (1 / (m + 1)) i + 1
  have r : Q.Ratio e (1 / (m + 1)) := by simpa only [add_zero] using Q.ratio_add (Q.ratio_len (t := 1 / (m + 1)) (by positivity)) (Q.ratio_const 1)
  set Z := Gauss.diag κ 𝒥 fun i u l => if n i + l / e i * e i ≤ u ∧ u < n i + l then 1 else 0
  have small : rk Z.range ≤ 1 / (m + 1) := le_of_tendsto_of_tendsto'
      (ratio_indicator 𝒥 (plane Q Q' κ) fun i p => n i + p.2 / e i * e i ≤ p.1 ∧ p.1.1 < n i + p.2) r fun i => by
    have := Fintype.card_le_of_injective (β := Fin (e i) × Fin (Q' i))
      (fun p : {p : Fin (Nat.card κ * Q i) × Fin (Q' i) // n i + p.2 / e i * e i ≤ p.1 ∧ p.1.1 < n i + p.2} =>
        (⟨p.1.1 - (n i + p.1.2 / e i * e i), by have := Nat.lt_div_mul_add (a := p.1.2) (b := e i) (Nat.succ_pos _); omega⟩, p.1.2)) <| by
      rintro ⟨⟨u, l⟩, h⟩ ⟨⟨v, l'⟩, h'⟩ k
      simp only [Prod.mk.injEq, Fin.mk.injEq] at k h h'
      obtain ⟨k, rfl⟩ := k
      simp; omega
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    refine (div_le_div_of_nonneg_right (Nat.cast_le.2 this) (Nat.cast_nonneg _)).trans_eq ?_
    rw [Width.mul_val, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (mod_cast (Q'.pos i).ne')]
  have steps : E - Z = ∑ k ∈ range (c * (m + 1)), each κ (Gauss.proj ℬ fun i l => l / e i = k) * 𝒜.rem κ fun i => X ^ (n i + k * e i) := by
    simp only [j.each_weight (isWeight_ite _), rem_eq_diag j, diag_mul (isDiag_ite _) (isDiag_ite _)]
    simp only [E, Z, Gauss.diag, ite_zero_mul_ite_zero, mul_one]
    rw [← 𝒥.op_sub _ _ (entries_indicator _) (entries_indicator _), ← 𝒥.op_sum _ _ fun _ _ => entries_indicator _]
    refine 𝒥.op_congr _ _ ((entries_indicator _).sub (entries_indicator _)) (le.mono fun i le => ?_)
    ext p p'
    have q : Q i ≤ (m + 1) * e i := by
      have := (Nat.lt_floor_add_one (1 / (m + 1) * Q i : ℝ)).le
      rw [← Width.len, one_div_mul_eq_div, div_le_iff₀' (by positivity)] at this
      exact Nat.cast_le (α := ℝ).1 (by push_cast [e]; exact this)
    have : p.2 / e i < c * (m + 1) := Nat.div_lt_of_lt_mul (by nlinarith [p.2.2])
    have := Nat.div_mul_le_self p.2 (e i)
    by_cases h : p = p'
    · subst h; simp [Matrix.sum_apply, ite_and, *]; grind
    · simp [Matrix.sum_apply, h]
  have k : Commute G (E - Z) := steps ▸ .sum_right _ _ _ fun _ _ => (b _ (isWeight_ite _)).mul_right (a _)
  rw [show G * E - E * G = G * Z - Z * G by rw [sub_eq_sub_iff_sub_eq_sub, ← mul_sub, ← sub_mul, k]]
  have l : (G * Z - Z * G).range ≤ G.image Z.range ⊔ Z.range := Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 <|
    sub_mem (le_sup_left (a := G.image Z.range) (Lin.Map.mem_image.2 ⟨Z x, by simp, rfl⟩)) (le_sup_right (b := Z.range) (Lin.Map.mem_image.2 ⟨G x, trivial, rfl⟩))
  linarith [rk_mono l, rk_sup_le (G.image Z.range) Z.range, G.rk_image_le Z.range]

end RankTwoForms.Integers.Series.Smooth
