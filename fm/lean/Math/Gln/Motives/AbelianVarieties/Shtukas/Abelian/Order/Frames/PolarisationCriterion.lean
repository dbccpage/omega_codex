import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Frames.Basic

noncomputable section
namespace ShtukaTheory.Abelian.Order.WeilPolynomialFrames
open Matrix Polynomial Filter Finset
open scoped ComplexConjugate

variable {h : ℕ} {c₀ : ℝ} (w : Weil h c₀) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

set_option linter.unusedSectionVars false

theorem intMat_mul (R : Type) [Ring R] (A : Matrix ι κ ℤ) (B : Matrix κ μ ℤ) :
    intMat R (A * B) = intMat R A * intMat R B := Matrix.map_mul (f := Int.castRingHom R)

def act (A : Matrix ι κ ℤ) : (κ → ℂ) →ₗ[ℂ] ι → ℂ := (intMat ℂ A).mulVecLin

theorem act_apply (A : Matrix ι κ ℤ) (t a) : act A t a = ∑ b, A a b * t b := rfl

theorem act_mul (A : Matrix ι κ ℤ) (B : Matrix κ μ ℤ) (t) : act (A * B) t = act A (act B t) := by
  simp [act, intMat_mul]

def form (ψ : Matrix ι κ ℤ) (s : ι → ℂ) (t : κ → ℂ) : ℂ := star s ⬝ᵥ act ψ t

section
variable (ψ ψ' : Matrix ι κ ℤ) (s : ι → ℂ) (t : κ → ℂ)

theorem form_eq : form ψ s t = ∑ a, ∑ b, conj (s a) * (ψ a b * t b) := by
  simp [form, dotProduct, act_apply, Finset.mul_sum]

theorem form_transpose : form ψᵀ t s = conj (form ψ s t) := by
  rw [form_eq, form_eq, sum_comm]
  simp only [map_sum, map_mul, Complex.conj_conj, map_intCast, transpose_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem form_mul_right (A : Matrix κ μ ℤ) (t) : form (ψ * A) s t = form ψ s (act A t) := by rw [form, act_mul, form]

theorem form_mul_left (A : Matrix ι μ ℤ) (s) : form (Aᵀ * ψ) s t = form ψ (act A s) t := by
  rw [← transpose_transpose ψ, ← transpose_mul, form_transpose, form_mul_right, ← form_transpose]

theorem form_smul_right (c : ℂ) : form ψ s (c • t) = c * form ψ s t := by simp [form]

theorem form_smul_left (c : ℂ) : form ψ (c • s) t = conj c * form ψ s t := by simp [form]

theorem form_add : form (ψ + ψ') s t = form ψ s t + form ψ' s t := by simp [form_eq, add_mul, mul_add, sum_add_distrib]

theorem form_sub : form (ψ - ψ') s t = form ψ s t - form ψ' s t := by simp [form_eq, sub_mul, mul_sub]

theorem form_zsmul (c : ℤ) : form (c • ψ) s t = c * form ψ s t := by
  simp [form_eq, Finset.mul_sum, mul_assoc, mul_left_comm]

end

theorem dvd_of_roots {Q : ℂ[X]} (e : ∀ k, Q.eval (ζ w k) = 0) : w.P.map (algebraMap ℤ ℂ) ∣ Q := by
  have m := w.ordinary.monic.map (algebraMap ℤ ℂ)
  refine (modByMonic_eq_zero_iff_dvd m).1 <|
    eq_zero_of_degree_lt_of_eval_index_eq_zero univ (ζ_injective w).injOn ?_ fun k _ => ?_
  · simpa [degree_eq_natDegree w.ordinary.monic.ne_zero, w.ordinary.monic.degree_map, w.degree]
      using degree_modByMonic_lt Q m
  · rw [modByMonic_eq_sub_mul_div, eval_sub, eval_mul, eval_map_algebraMap, root_ζ, e]; simp

theorem exists_eigen {M : Type} [AddCommGroup M] [Module ℂ M] {A : Module.End ℂ M} (root : aeval A w.P = 0)
    {C : Submodule ℂ M} (stable : C ≤ C.comap A) {x} (hx : x ∈ C) :
    ∃ t : Fin (2 * h) → M, (∀ k, t k ∈ C ∧ A (t k) = ζ w k • t k) ∧ ∑ k, t k = x := by
  have kill {Q : ℂ[X]} (e : ∀ k, Q.eval (ζ w k) = 0) : aeval A Q x = 0 := by
    obtain ⟨R, rfl⟩ := dvd_of_roots w e
    rw [map_mul, aeval_map_algebraMap, root, zero_mul]; rfl
  have ev (k l) : (Lagrange.basis univ (ζ w) k).eval (ζ w l) = if k = l then 1 else 0 := by
    split_ifs with e
    exacts [e ▸ Lagrange.eval_basis_self (ζ_injective w).injOn (mem_univ _), Lagrange.eval_basis_of_ne e (mem_univ _)]
  refine ⟨fun k => aeval A (Lagrange.basis univ (ζ w) k) x, fun k => ⟨aeval_apply_smul_mem_of_le_comap hx _ _ stable, ?_⟩, ?_⟩
  · have := kill (Q := (X - Polynomial.C (ζ w k)) * Lagrange.basis univ (ζ w) k) fun l => by simp +contextual [ev]
    rwa [map_mul, map_sub, aeval_X, aeval_C, Module.End.mul_apply, LinearMap.sub_apply, sub_eq_zero] at this
  · simpa [sub_eq_zero] using kill (Q := ∑ k, Lagrange.basis univ (ζ w) k - 1) fun l => by simp [eval_finsetSum, ev]

variable [DecidableEq ι] [DecidableEq κ]

theorem act_root {A : Matrix ι ι ℤ} (root : aeval A w.P = 0) : aeval (act A) w.P = 0 := by
  have := aeval_algHom_apply
    ((toLinAlgEquiv' (R := ℂ) (n := ι)).toRingHom.comp (Int.castRingHom ℂ).mapMatrix).toIntAlgHom A w.P
  refine this.trans ((congrArg _ ?_).trans (map_zero _))
  convert root

theorem pos_of_eigen {A ψ : Matrix ι ι ℤ} (root : aeval A w.P = 0) (sim : Aᵀ * ψ * A = w.p • ψ)
    (J : Module.End ℂ (ι → ℂ)) (comm : ∀ z t, act A t = (z : ℂ) • t → act A (J t) = z • J t)
    {C : Submodule ℂ (ι → ℂ)} (stable : C ≤ C.comap (act A))
    (pos : ∀ z : ℂ, aeval z w.P = 0 → ∀ t ∈ C, t ≠ 0 → act A t = z • t → 0 < (form ψ (J t) t).re) {x} (hx : x ∈ C)
    (ne : x ≠ 0) : 0 < (form ψ (J x) x).re := by
  obtain ⟨t, ht, rfl⟩ := exists_eigen w (act_root w root) stable hx
  have orth (k l) (ne : k ≠ l) : form ψ (J (t k)) (t l) = 0 := by
    have := congrArg (form · (J (t k)) (t l)) sim
    simp only [form_mul_right, form_mul_left, (ht l).2, comm _ _ (ht k).2, form_smul_left, form_smul_right] at this
    rw [← natCast_zsmul, form_zsmul, Int.cast_natCast, ← mul_conj w (root_ζ w k), ← form_mul_right, form_mul_left,
      comm _ _ (ht k).2, form_smul_left] at this
    exact mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.2 ((ζ_injective w).ne ne.symm))
      (root_ne_zero w (root_conj w (root_ζ w k)))) (by linear_combination this)
  have : form ψ (J (∑ k, t k)) (∑ k, t k) = ∑ k, form ψ (J (t k)) (t k) := by
    simp only [form, map_sum, star_sum, dotProduct_sum, sum_dotProduct]
    exact sum_congr rfl fun l _ => sum_eq_single_of_mem l (mem_univ _) fun k _ => orth k l
  rw [this, Complex.re_sum]
  have p (k) (ne) := pos _ (root_ζ w k) _ (ht k).1 ne (ht k).2
  obtain ⟨k, m, hk⟩ := exists_ne_zero_of_sum_ne_zero ne
  refine sum_pos' (fun l _ => ?_) ⟨k, m, p k hk⟩
  by_cases e : t l = 0
  exacts [by simp [e, form], (p l e).le]

def Pos (F ψ : Matrix ι ι ℤ) : Prop :=
  ∀ z : ℂ, aeval z w.P = 0 → ∀ t ≠ 0, act F t = z • t → 0 < (form ψ (aeval z w.j • t) t).re

theorem aeval_eigen {F : Matrix ι ι ℤ} {z : ℂ} {t} (e : act F t = z • t) (j : ℝ[X]) :
    (aeval (intMat ℝ F) j).map ((↑) : ℝ → ℂ) *ᵥ t = aeval z j • t := by
  have : (aeval (intMat ℝ F) j).map ((↑) : ℝ → ℂ) = aeval (intMat ℂ F) j :=
    (aeval_algHom_apply (Algebra.ofId ℝ ℂ).mapMatrix (intMat ℝ F) j).symm
  rw [this]
  clear this
  induction j using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
  | add p q a b => simp [add_mulVec, add_smul, a, b]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval z), aeval_X, aeval_X, ← mulVec_mulVec,
      show intMat ℂ F *ᵥ t = _ from e, mulVec_smul, ih, smul_smul, mul_comm]

theorem re_form (ψ : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (t : ι → ℂ) : (form ψ (J.map ((↑) : ℝ → ℂ) *ᵥ t) t).re =
    (J *ᵥ fun a => (t a).re) ⬝ᵥ intMat ℝ ψ *ᵥ (fun a => (t a).re) +
      (J *ᵥ fun a => (t a).im) ⬝ᵥ intMat ℝ ψ *ᵥ fun a => (t a).im := by
  simp [form, act_apply, dotProduct, mulVec, sum_add_distrib]

variable {w}

theorem Pos.real {F ψ : Matrix ι ι ℤ} (pos : Pos w F ψ) (root : aeval F w.P = 0) (sim : Fᵀ * ψ * F = w.p • ψ)
    (a : ι → ℝ) (ne : a ≠ 0) : 0 < (aeval (intMat ℝ F) w.j *ᵥ a) ⬝ᵥ intMat ℝ ψ *ᵥ a := by
  have := pos_of_eigen w root sim ((aeval (intMat ℝ F) w.j).map ((↑) : ℝ → ℂ)).mulVecLin
    (fun z t e => by rw [mulVecLin_apply, aeval_eigen e, map_smul, e, smul_comm]) (C := ⊤) le_top
    (fun z hz t _ ne e => by rw [mulVecLin_apply, aeval_eigen e]; exact pos z hz t ne e) (x := fun k => a k) trivial
    (by simpa [funext_iff] using ne)
  rw [mulVecLin_apply, re_form] at this
  simpa [← Pi.zero_def] using this

theorem pos_deligne {g : ℕ} (D : DeligneModule g w.p w.P w.j) : Pos w D.F D.ψ := fun z _ t ne e => by
  rw [← aeval_eigen e, re_form]
  have nn (a) : 0 ≤ (aeval (intMat ℝ D.F) w.j *ᵥ a) ⬝ᵥ intMat ℝ D.ψ *ᵥ a := by
    by_cases e : a = 0
    exacts [by simp [e], (D.positive a e).le]
  by_cases re : (fun a => (t a).re) = 0
  · exact add_pos_of_nonneg_of_pos (nn _) (D.positive _ fun im =>
      ne (funext fun a => Complex.ext (congrFun re a) (congrFun im a)))
  · exact add_pos_of_pos_of_nonneg (D.positive _ re) (nn _)

theorem Pos.det_ne_zero {F ψ : Matrix ι ι ℤ} (pos : Pos w F ψ) (root : aeval F w.P = 0) (sim : Fᵀ * ψ * F = w.p • ψ) :
    ψ.det ≠ 0 := fun e => by
  obtain ⟨a, ne, k⟩ := exists_mulVec_eq_zero_iff.2 (show (intMat ℝ ψ).det = 0 by rw [← Int.cast_det, e, Int.cast_zero])
  simpa [k] using pos.real root sim a ne

theorem Pos.pull {F ψ : Matrix ι ι ℤ} (pos : Pos w F ψ) {F' ψ' : Matrix κ κ ℤ} (Z : μ → Matrix ι κ ℤ)
    (comm : ∀ k, F * Z k = Z k * F') {c : ℤ} (hc : 0 < c) (eq : c • ψ' = ∑ k, (Z k)ᵀ * ψ * Z k) (det : ψ'.det ≠ 0) :
    Pos w F' ψ' := fun z hz t ne e => by
  have key (s) : c * form ψ' s t = ∑ k, form ψ (act (Z k) s) (act (Z k) t) := by
    rw [← form_zsmul, eq]
    refine (map_sum (AddMonoidHom.mk' (form · s t) fun a b => form_add a b s t) _ _).trans (sum_congr rfl fun k _ => ?_)
    rw [AddMonoidHom.mk'_apply, form_mul_right, form_mul_left]
  have p (k) (ne) := pos z hz (act (Z k) t) ne (by rw [← act_mul, comm, act_mul, e, map_smul])
  obtain ⟨k, hk⟩ : ∃ k, act (Z k) t ≠ 0 := by
    by_contra! all
    refine ne (eq_zero_of_mulVec_eq_zero (M := intMat ℂ ψ') (by rw [← Int.cast_det]; exact_mod_cast det) (funext fun a => ?_))
    have := key (Pi.single a 1)
    simp only [all, form, map_zero, dotProduct_zero, sum_const_zero] at this
    simpa [hc.ne', act] using this
  have : 0 < (c * form ψ' (aeval z w.j • t) t).re := by
    simp only [key, Complex.re_sum, map_smul]
    refine sum_pos' (fun l _ => ?_) ⟨k, mem_univ _, p k hk⟩
    by_cases e : act (Z l) t = 0
    exacts [by simp [e, form], (p l e).le]
  simpa [hc] using this

theorem re_form_alt (X : Matrix ι ι ℤ) (j : ℂ) (t) : (form (X - Xᵀ) (j • t) t).re = 2 * (j.im * (form X t t).im) := by
  simp [form_smul_left, form_sub X Xᵀ t t, form_transpose]; ring

def poly {n : ℕ} (η : Fin n → ℤ) (A : Matrix ι ι ℤ) : Matrix ι ι ℤ := ∑ k, η k • A ^ k.val

theorem commute_poly {n : ℕ} (η : Fin n → ℤ) {A B : Matrix ι ι ℤ} (c : Commute B A) : Commute B (poly η A) :=
  .sum_right _ _ _ fun _ _ => (c.pow_right _).smul_right _

theorem act_poly {n : ℕ} (η : Fin n → ℤ) {A : Matrix ι ι ℤ} {z : ℂ} {t} (e : act A t = z • t) :
    act (poly η A) t = (∑ k, η k * z ^ k.val) • t := by
  have pow (k : ℕ) : act (A ^ k) t = z ^ k • t := by
    induction k with
    | zero => simp [act, intMat]
    | succ k ih => rw [pow_succ, act_mul, e, map_smul, ih, smul_smul, pow_succ']
  let f : Matrix ι ι ℤ →+ ι → ℂ := .mk' (act · t) fun a b => by ext; simp [act_apply, add_mul, sum_add_distrib]
  change f _ = _
  rw [poly, map_sum, Finset.sum_smul]
  exact sum_congr rfl fun k _ => by rw [map_zsmul, mul_smul, ← pow, Int.cast_smul_eq_zsmul]; rfl

theorem alt_adj {X A B : Matrix ι ι ℤ} (a : Aᵀ * X = X * B) (b : Bᵀ * X = X * A) : Aᵀ * (X - Xᵀ) = (X - Xᵀ) * B := by
  have := congrArg transpose b
  simp only [transpose_mul, transpose_transpose] at this
  rw [mul_sub, sub_mul, a, this]

theorem sim_of_adj {ψ F V : Matrix ι ι ℤ} {p : ℕ} (a : Fᵀ * ψ = ψ * V) (b : V * F = p) : Fᵀ * ψ * F = p • ψ := by
  rw [a, mul_assoc, b, nsmul_eq_mul']

theorem regular {p : ℕ} (ne : p ≠ 0) : IsLeftRegular (p : Matrix ι ι ℤ) := fun a b e => by
  simp only [← nsmul_eq_mul] at e
  ext i j
  exact nsmul_right_injective ne (congrFun₂ e i j)

theorem commute_V {F V A : Matrix ι ι ℤ} {p : ℕ} (ne : p ≠ 0) (e : F * V = p) (c : A * F = F * A) : A * V = V * A := by
  have : F.det ≠ 0 := left_ne_zero_of_mul (b := V.det) (by rw [← det_mul, e, ← diagonal_natCast, det_diagonal]; simp [ne])
  refine (isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero this).left).left ?_
  simp only [← mul_assoc, ← c, e]
  rw [mul_assoc, e, Nat.cast_comm]

theorem det_alt_nonneg {ψ : Matrix ι ι ℤ} (alt : ψᵀ = -ψ) : 0 ≤ ψ.det := by
  by_contra! neg
  have c : Continuous fun t : ℝ => (t • 1 + (1 - t) • intMat ℝ ψ).det := by fun_prop
  obtain ⟨t, ⟨pos, -⟩, e⟩ := intermediate_value_Ioo zero_le_one c.continuousOn (a := 0) (b := 1)
    (show (0 : ℝ) ∈ _ by simpa [← Int.cast_det] using neg)
  obtain ⟨a, ne, k⟩ := exists_mulVec_eq_zero_iff.2 e
  have : a ⬝ᵥ intMat ℝ ψ *ᵥ a = 0 := by
    have : (intMat ℝ ψ)ᵀ = -intMat ℝ ψ := by ext i j; simpa using congrArg (Int.cast (R := ℝ)) (congrFun₂ alt i j)
    have e := dotProduct_mulVec a (intMat ℝ ψ) a
    rw [← mulVec_transpose, this, neg_mulVec, neg_dotProduct, dotProduct_comm _ a] at e
    linarith
  simpa [add_mulVec, smul_mulVec, this, pos.ne', ne] using congrArg (a ⬝ᵥ ·) k

end ShtukaTheory.Abelian.Order.WeilPolynomialFrames
