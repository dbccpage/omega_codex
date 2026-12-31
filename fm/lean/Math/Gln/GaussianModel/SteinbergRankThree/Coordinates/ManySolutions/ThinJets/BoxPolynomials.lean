import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MarkedTests
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.HasseDerivative
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.GridBounds

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Thin
open Half MvPolynomial Matrix IsUltrametricDist

variable [Datum] {ν ι κ : Type} {n L : ℕ} {c : Cl} {s t : ℝ} {f g : MvPolynomial ν Cl} {𝕜 : Coef}

def polys (𝕜 : Coef) : Subalgebra ℚ_[ℓ] (MvPolynomial ν Cl) where
  carrier := {f | ∀ e, f.coeff e ∈ 𝕜}
  mul_mem' a b e := by classical rw [coeff_mul]; exact sum_mem fun _ _ => mul_mem (a _) (b _)
  add_mem' a b e := by simpa using add_mem (a e) (b e)
  algebraMap_mem' a e := by classical rw [MvPolynomial.algebraMap_apply, coeff_C]; split_ifs; exacts [𝕜.algebraMap_mem a, zero_mem _]

theorem C_mem_polys (h : c ∈ 𝕜) : C c ∈ polys (ν := ν) 𝕜 := fun e => by classical rw [coeff_C]; split_ifs <;> simp [h]

theorem X_mem_polys (k : ν) : X k ∈ polys 𝕜 := fun e => by classical rw [X, coeff_monomial]; split_ifs <;> simp

theorem mem_idealOfVars (h : eval 0 f = 0) : f ∈ idealOfVars ν Cl := by
  rw [← pow_one (idealOfVars ν Cl), mem_pow_idealOfVars_iff']
  simpa [Finsupp.degree_eq_zero_iff, constantCoeff_eq] using h

theorem exists_inverse (k : f ∈ polys 𝕜) (p : t ≠ 0) (h : ∀ ε, (∀ j, ‖ε j‖ ≤ ‖c‖) → ‖eval ε f‖ = t) (L : ℕ) :
    ∃ g ∈ polys 𝕜, 1 - f * g ∈ idealOfVars ν Cl ^ L ∧ ∀ ε, (∀ j, ‖ε j‖ ≤ ‖c‖) → ‖eval ε g‖ ≤ t⁻¹ := by
  have o := h 0 (by simp)
  have a : C (eval 0 f)⁻¹ ∈ polys (ν := ν) 𝕜 := C_mem_polys (inv_mem (by simpa [constantCoeff_eq] using k 0))
  refine ⟨C (eval 0 f)⁻¹ * ∑ s ∈ .range L, (1 - f * C (eval 0 f)⁻¹) ^ s,
    mul_mem a (sum_mem fun _ _ => pow_mem (sub_mem (one_mem _) (mul_mem k a)) _), ?_, fun ε l => ?_⟩
  · have := mul_neg_geom_sum (1 - f * C (eval 0 f)⁻¹) L
    rw [sub_sub_cancel] at this
    rw [← mul_assoc, this, sub_sub_cancel]
    refine Ideal.pow_mem_pow (mem_idealOfVars ?_) _
    rw [map_sub, map_mul, eval_C, mul_inv_cancel₀ (norm_ne_zero_iff.1 (o ▸ p)), map_one, sub_self]
  · rw [map_mul, eval_C, norm_mul, norm_inv, o, map_sum]
    refine mul_le_of_le_one_right (inv_nonneg.2 (o ▸ norm_nonneg _)) (norm_sum_le_of_forall_le_of_nonneg zero_le_one fun s _ => ?_)
    rw [map_pow, norm_pow, map_sub, sub_eq_add_neg]
    refine pow_le_one₀ (norm_nonneg _) ((norm_add_le_max ..).trans ?_)
    rw [norm_neg, map_mul, eval_C, norm_mul, norm_inv, o, h ε l]; simp [p]

variable [Fintype ν]

theorem cauchy (h : ∀ ε, (∀ j, ‖ε j‖ ≤ ‖c‖) → ‖eval ε f‖ ≤ t) (e : ν →₀ ℕ) : ‖f.coeff e * c ^ e.degree‖ ≤ t := by
  lift t to NNReal using (norm_nonneg _).trans (h 0 (by simp))
  obtain ⟨x, a, b⟩ := exists_nodes
  have := coeff_le_of_nodes (x := x) (k := e.degree + f.totalDegree + 1) (W := 1) (B := t) (c := fun e => f.coeff e * c ^ e.degree) (α := e)
    (fun i j e => by_contra fun n => by simpa [e] using b i j n) a
    (fun i _ => (Finset.prod_eq_one fun j m => by rw [b i j (Finset.ne_of_mem_erase m).symm, inv_one]).le)
    (fun i => ⟨eval (fun j => c * x (i j)) f, ?_, h _ fun j => by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (a _)⟩)
    (fun d l => ?_) (by omega)
  · rwa [one_pow, one_mul] at this
  · rw [eval_eq']
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum, mul_assoc]
    exact hasSum_sum_of_ne_finset_zero fun d m => by rw [notMem_support_iff.1 m, zero_mul]
  · rw [coeff_eq_zero_of_totalDegree_lt (show f.totalDegree < d.degree by omega)]; simp

theorem degree_le_of_box {e : ν →₀ ℕ} (h : ∀ k, e k < n) : e.degree ≤ Fintype.card ν * n := by
  rw [Finsupp.degree_eq_sum]; exact Finset.sum_le_card_nsmul _ _ _ fun k _ => (h k).le

def Under (n : ℕ) (c : Cl) (t : ℝ) (f : MvPolynomial ν Cl) : Prop := ∀ e : ν →₀ ℕ, (∀ k, e k < n) → ‖f.coeff e * c ^ e.degree‖ ≤ t

namespace Under

theorem of_eval (h : ∀ ε, (∀ j, ‖ε j‖ ≤ ‖c‖) → ‖eval ε f‖ ≤ t) : Under n c t f := fun e _ => cauchy h e

theorem of_mem (p : 0 ≤ t) (l : Fintype.card ν * n < L) (h : f ∈ idealOfVars ν Cl ^ L) : Under n c t f := fun e b => by
  simpa [(mem_pow_idealOfVars_iff' _ _).1 h e ((degree_le_of_box b).trans_lt l)]

omit [Fintype ν]

theorem add (a : Under n c t f) (b : Under n c t g) : Under n c t (f + g) := fun e l => by
  simpa [add_mul] using (norm_add_le_max ..).trans (max_le (a e l) (b e l))

theorem sum {S : Finset ι} {f : ι → MvPolynomial ν Cl} (p : 0 ≤ t) (h : ∀ i, Under n c t (f i)) : Under n c t (∑ i ∈ S, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) (fun _ _ => by simpa) fun i _ => h i

theorem mul (p : 0 ≤ t) (a : Under n c t f) (b : Under n c 1 g) : Under n c t (f * g) := fun e l => by
  classical
  rw [coeff_mul, Finset.sum_mul]
  refine norm_sum_le_of_forall_le_of_nonneg p fun d m => ?_
  obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 m
  rw [map_add, pow_add, mul_mul_mul_comm, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (b _ fun k => le_add_self.trans_lt (l k))).trans (a _ fun k => le_self_add.trans_lt (l k))

theorem shifted [Fintype ν] {δ : Fin 3 → MvPolynomial ν Cl} {F : Pol (MvPolynomial ν Cl)} {d : Fin 3 →₀ ℕ} (p : 0 ≤ t) (o : ∀ j, eval 0 (δ j) = 0)
    (b : ∀ ε, (∀ k, ‖ε k‖ ≤ ‖c‖) → ∀ j, ‖eval ε (δ j)‖ ≤ 1) (h : ∀ e : Fin 3 →₀ ℕ, e.degree ≤ d.degree + Fintype.card ν * n → Under n c t (F.coeff e)) :
    Under n c t ((shifted δ F).coeff d) := by
  rw [← eval_hasse, eval_eq']
  refine .sum p fun e => ?_
  rcases lt_or_ge (Fintype.card ν * n) e.degree with l | l
  · refine .of_mem p l (Ideal.mul_mem_left _ _ ?_)
    rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (mem_idealOfVars (o j)) _
  · rw [coeff_hasse, Nat.cast_comm]
    refine ((h _ (by rw [map_add]; omega)).mul p (.of_eval fun ε _ => ?_)).mul p (.of_eval fun ε l => ?_)
    · rw [map_natCast]; exact norm_natCast_le_one _ _
    · simp only [map_prod, map_pow, norm_prod, norm_pow]
      exact Finset.prod_le_one₀ (fun _ _ => by positivity) fun j _ => pow_le_one₀ (norm_nonneg _) (b ε l j)

end Under

omit [Datum] in
@[simp] theorem boxExponent_apply_eq (e : ν → Fin n) (k) : expo e k = e k := rfl

def onBox (n : ℕ) (b : Matrix κ ι (MvPolynomial ν Cl)) : Matrix ((ν → Fin n) × κ) ((ν → Fin n) × ι) Cl :=
  .of fun r u => (monomial (expo u.1) 1 * b r.2 u.2).coeff (expo r.1)

def cut (n : ℕ) (x : ι → MvPolynomial ν Cl) (u : (ν → Fin n) × ι) : Cl := (x u.2).coeff (expo u.1)

theorem onBox_mem {b : Matrix κ ι (MvPolynomial ν Cl)} (h : ∀ r k, b r k ∈ polys 𝕜) (r u) : onBox n b r u ∈ 𝕜 := by
  rw [onBox, of_apply, coeff_monomial_mul']; split_ifs; exacts [mul_mem (one_mem _) (h _ _ _), zero_mem _]

theorem Under.coeff_le (h : Under n c t f) (p : c ≠ 0) (l : ‖c‖ ≤ 1) {e : ν →₀ ℕ} (b : ∀ k, e k < n) :
    ‖f.coeff e‖ ≤ t * ‖c‖⁻¹ ^ (Fintype.card ν * n) := by
  rw [inv_pow, le_mul_inv_iff₀ (by positivity)]
  refine le_trans ?_ (h e b)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) l (degree_le_of_box b)) (norm_nonneg _)

theorem Under.of_coeff (l : ‖c‖ ≤ 1) (h : ∀ e : ν → Fin n, ‖f.coeff (expo e)‖ ≤ t) : Under n c t f := fun e b => by
  rw [norm_mul, norm_pow]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) l)).trans ?_
  rw [show e = expo fun k => ⟨e k, b k⟩ by ext; rfl]; exact h _

theorem norm_onBox_le {b : Matrix κ ι (MvPolynomial ν Cl)} (q : 0 ≤ t) (p : c ≠ 0) (l : ‖c‖ ≤ 1) (h : ∀ r k, Under n c t (b r k)) (r u) :
    ‖onBox n b r u‖ ≤ t * ‖c‖⁻¹ ^ (Fintype.card ν * n) := by
  rw [onBox, of_apply, coeff_monomial_mul']; split_ifs
  · rw [one_mul]; exact (h _ _).coeff_le p l fun k => (Nat.sub_le ..).trans_lt (r.1 k).2
  · rw [norm_zero]; positivity

variable [DecidableEq ν]

omit [Datum] [DecidableEq ν] in
theorem boxExponent_inj₂ {e d : ν → Fin n} : expo e = expo d ↔ e = d := by simp [Finsupp.ext_iff, funext_iff, Fin.ext_iff]

theorem exists_cut (x : (ν → Fin n) × ι → Cl) : ∃ y, cut n y = x :=
  ⟨fun k => ∑ e, monomial (expo e) (x (e, k)), by ext u; simp [cut, coeff_sum, boxExponent_inj₂]⟩

theorem onBox_mulVec [Fintype ι] (b : Matrix κ ι (MvPolynomial ν Cl)) (x) : onBox n b *ᵥ cut n x = cut n (b *ᵥ x) := by
  ext ⟨e, r⟩
  simp only [mulVec, dotProduct, onBox, cut, of_apply, Fintype.sum_prod_type_right, coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  induction x k using induction_on' with
  | add f g a b => simp [mul_add, Finset.sum_add_distrib, a, b]
  | monomial d c =>
    rw [mul_comm (b r k)]
    by_cases h : ∀ k, d k < n
    · obtain ⟨d, rfl⟩ : ∃ e : ν → Fin n, d = expo e := ⟨fun k => ⟨d k, h k⟩, by ext; rfl⟩
      simp only [coeff_monomial, boxExponent_inj₂, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, coeff_monomial_mul']
      split_ifs <;> ring
    · rw [coeff_monomial_mul', ite_eq_right fun l => h fun k => (l k).trans_lt (e k).2]
      exact Finset.sum_eq_zero fun e _ => by rw [coeff_monomial, ite_eq_right (by rintro rfl; simp at h), mul_zero]

end SteinbergRankThree.Coordinates.Many.Thin
