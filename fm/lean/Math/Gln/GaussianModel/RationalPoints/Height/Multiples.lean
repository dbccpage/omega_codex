import Gln.GaussianModel.RationalPoints.Height.Basic
import Gln.GaussianModel.RationalPoints.Elliptic.GroupLaw.AdditionLaws

noncomputable section
namespace GaussianFoundations.Points.Height
open Polynomial
variable {k : Type} [Field k] [Ground k] {φ : M k → M k} {S T g : k[X]} {n : ℕ}

def Gives (φ : M k → M k) (S T g : k[X]) : Prop :=
  ∀ a b h, ∃ c ≠ 0, S.eval a = c * s (φ (.mk a b h)) ∧ T.eval a = c * t (φ (.mk a b h)) ∧ b * g.eval a = c ^ 2 * y (φ (.mk a b h))

theorem Gives.coprime (h : Gives φ S T g) : IsCoprime S T := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k ..).2 fun a => by
  obtain ⟨b, e⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 3 - a) two_pos
  obtain ⟨c, n, e₁, e₂, -⟩ := h a b e
  simpa [e₁, e₂, n] using s_or_t _

theorem poly_ext (h : ∀ a b : k, b ^ 2 = a ^ 3 - a → S.eval a = T.eval a) : S = T :=
  Polynomial.funext fun a => (IsAlgClosed.exists_pow_nat_eq _ two_pos).elim (h a)

omit [Ground k] in
theorem natDegree_factor (n : T ≠ 0) : S.natDegree ≤ (S * T).natDegree - T.natDegree := by
  by_cases z : S = 0 <;> simp [natDegree_mul, *]

theorem Gives.natDegree_le (h : Gives φ S T g) (hS : S.natDegree ≤ n) (hT : T.natDegree ≤ n + 1) : g.natDegree ≤ 2 * n := by
  have e : g ^ 2 * (X ^ 3 - X) = S * T ^ 3 - S ^ 3 * T := poly_ext fun a b e => by
    obtain ⟨c, -, e₁, e₂, e₃⟩ := h a b e
    have := congrFun y_sq (φ (.mk a b e)); simp at this ⊢; grind
  have d : (X ^ 3 - X : k[X]).natDegree = 3 := by compute_degree!
  have l := natDegree_factor (S := g ^ 2) (ne_zero_of_natDegree_gt d.ge)
  have : (S * T ^ 3 - S ^ 3 * T).natDegree ≤ 4 * n + 3 := by compute_degree; omega
  rw [e, d, natDegree_pow] at l; omega

theorem exists_gives (m : ℕ) : ∃ S T g : k[X], Gives (m • ·) S T g ∧ T ≠ 0 ∧ T.natDegree = m ^ 2 ∧ S.natDegree ≤ m ^ 2 - 1 := by
  induction m using Nat.twoStepInduction with
  | zero => exact ⟨0, 1, 0, fun _ _ _ => ⟨1, by simp; exact ⟨rfl, rfl, rfl⟩⟩, by simp⟩
  | one => exact ⟨1, X, 1, fun _ _ _ => ⟨1, by simp; exact ⟨rfl, rfl, rfl⟩⟩, by simp [X_ne_zero]⟩
  | more m h₀ h₁ =>
    obtain ⟨S₀, T₀, _, h₀, n₀, d₀, -⟩ := h₀; obtain ⟨S, T, g, h, n, dT, dS⟩ := h₁
    let z : Fin 4 → k[X] := ![S ^ 2, S * T, T ^ 2, g]
    let w : Fin 4 → k[X] := ![1, X, X ^ 2, X ^ 3 - X]
    let A := M.pencilProducts₂ fun i j => z i * w j
    let G b := M.half (fun i j l => g * z i * (w j * w l)) b + M.half (fun i j l => w i * (z j * z l)) b
    have key a b e : ∃ c ≠ 0, ∀ i, (∀ j, (A i j).eval a = (![S₀, T₀] i).eval a * c * pen ((m + 2) • M.mk a b e) j) ∧
        b * (G i).eval a = ((![S₀, T₀] i).eval a * c) ^ 2 * y ((m + 2) • M.mk a b e) := by
      obtain ⟨c₀, n₀, f₁, f₂, -⟩ := h₀ a b e; obtain ⟨c₁, n₁, e₁, e₂, e₃⟩ := h a b e
      obtain ⟨c, n, q⟩ := M.pencilProductsAt_eq ((m + 1) • M.mk a b e) (.mk a b e)
      refine ⟨c * c₁ ^ 2 / c₀, by simp [n, n₀, n₁], fun i => ?_⟩
      obtain ⟨c', q', r⟩ := M.exists_factor ((m + 1) • M.mk a b e) (.mk a b e) i
      rw [show (m + 1) • M.mk a b e - _ = m • M.mk a b e by module] at q; rw [← succ_nsmul] at q q' r
      have : (![S₀, T₀] i).eval a * (c * c₁ ^ 2 / c₀) = c₁ ^ 2 * c' := by
        obtain ⟨j, nj⟩ : ∃ j, pen ((m + 2) • M.mk a b e) j ≠ 0 := by simpa [pencil_eq₂] using s_or_t _
        rw [← mul_right_cancel₀ nj ((q i j).symm.trans (q' j))]; fin_cases i <;> simp [f₁, f₂, pencil_eq₂] <;> field_simp
      rw [show coord _ 3 = y ((m + 2) • M.mk a b e) from congrFun (coord_eq _) 3] at r
      simp only [this, mul_pow, mul_assoc, ← q', ← r, M.pencilProductsAt, M.halfAt, M.coord_mk, coord_eq (_ • _)]
      dsimp only at e₁ e₂ e₃; generalize (m + 1) • M.mk a b e = p at e₁ e₂ e₃ ⊢
      have e₄ : y p = b * g.eval a / c₁ ^ 2 := by rw [e₃]; field_simp
      fin_cases i <;> simp [A, G, z, w, M.pencilProducts₂, M.half, e₁, e₂, e₄, ← e] <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> field_simp
    obtain ⟨u, v, uv⟩ := h₀.coprime; obtain ⟨u', v', uv'⟩ := h₀.coprime.pow (m := 2) (n := 2)
    have div j : (u * A 0 j + v * A 1 j) * T₀ = A 1 j := poly_ext fun a b e => by
      obtain ⟨c, -, q⟩ := key a b e
      have := congrArg (eval a) uv; simp [(q _).1] at this ⊢; linear_combination T₀.eval a * c * pen ((m + 2) • M.mk a b e) j * this
    rw [show (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 by ring] at dT dS
    have dg := h.natDegree_le dS dT.le
    have d₁ : (A 1 1).natDegree = 2 * (m ^ 2 + 2 * m + 2) := by
      rw [show A 1 1 = (T * X + S) ^ 2 by simp [A, z, w, M.pencilProducts₂]; ring, natDegree_pow, natDegree_add_eq_left_of_natDegree_lt] <;> rw [natDegree_mul_X n] <;> omega
    have d₂ : (A 1 0).natDegree ≤ 2 * (m ^ 2 + 2 * m) + 3 := by simp [A, z, w, M.pencilProducts₂]; compute_degree; omega
    have n' := left_ne_zero_of_mul ((div 1).trans_ne (ne_zero_of_natDegree_gt (n := 0) (by omega)))
    have l := natDegree_factor (S := u * A 0 0 + v * A 1 0) n₀; have l' := natDegree_mul n' n₀
    rw [div] at l l'; rw [show (m + 2) ^ 2 = m ^ 2 + 4 * m + 4 by ring]
    refine ⟨u * A 0 0 + v * A 1 0, _, u' * G 0 + v' * G 1, fun a b e => ?_, n', by omega, by omega⟩
    obtain ⟨c, n, q⟩ := key a b e
    have e₁ := congrArg (eval a) uv; have e₂ := congrArg (eval a) uv'; have q₀ := (q 0).2; have q₁ := (q 1).2
    simp [(q _).1, pencil_eq₂] at e₁ e₂ q₀ q₁ ⊢
    generalize (m + 2) • M.mk a b e = p at q₀ q₁ ⊢
    exact ⟨c, n, by linear_combination c * s p * e₁, by linear_combination c * t p * e₁, by linear_combination c ^ 2 * y p * e₂ + u'.eval a * q₀ + v'.eval a * q₁⟩

theorem exists_binary (h : S.natDegree ≤ n) : ∃ f ∈ binary k n, f 0 = S.coeff n ∧ ∀ a b e, f (.mk a b e) = S.eval a := by
  refine ⟨∑ i ∈ .range (n + 1), S.coeff i • (s ^ (n - i) * t ^ i), sum_mem fun i m => Submodule.smul_mem _ _
    (binary_mul (s_pow_mem _) (t_pow_mem _) (by grind)), ?_, fun a b e => ?_⟩
  · rw [Finset.sum_apply, Finset.sum_range_succ, Finset.sum_eq_zero] <;> simp +contextual [show s (0 : M k) = 0 from rfl, show t (0 : M k) = 1 from rfl, Nat.sub_eq_zero_iff_le]
  · simp [eval_eq_sum_range' (Nat.lt_succ_of_le h), show s (.mk a b e) = 1 from rfl, show t (.mk a b e) = a from rfl]

theorem hasForms_nsmul {m : ℕ} (e : m ^ 2 = n + 1) : HasForms (fun p : M k => m • p) n := by
  obtain ⟨S, T, g, h, z, dT, dS⟩ := exists_gives (k := k) m
  rw [e] at dT dS
  obtain ⟨S', mS, zS, eS⟩ := exists_binary (dS.trans n.le_succ)
  obtain ⟨T', mT, zT, eT⟩ := exists_binary dT.le
  obtain ⟨g', mg, -, eg⟩ := exists_binary (h.natDegree_le dS dT.le)
  refine ⟨S', mS, T', mT, g', mg, M.cases ⟨T.leadingCoeff, by simpa, ?_⟩ fun a b e => by simpa only [eS, eT, eg, show y (.mk a b e) = b from rfl] using h a b e⟩
  simp [zS, zT, leadingCoeff, dT, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (m := n) dS), show s (0 : M k) = 0 from rfl, show t (0 : M k) = 1 from rfl,
    show y (0 : M k) = 0 from rfl]

theorem naive_nsmul_le {L : Lin} [World L] [Module k L.M] [Scalars k L] {P : Point k L} (h : Bdl (P line)) {m : ℕ} (pos : m ≠ 0) :
    (m • P).naive ≤ m ^ 2 * ht (P pencil) + P.naive := by
  obtain ⟨n, e⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_ne_zero 2 pos)
  have l := (isImage_nsmul P m).naive_le h (hasForms_nsmul e)
  rify at e; rw [← e, show delta P 1 = ht (P pencil) from Point.system_pencil h _] at l
  linarith [show 0 ≤ delta P 2 from system_nonneg h _]

end GaussianFoundations.Points.Height
