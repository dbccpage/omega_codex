import Gln.Reciprocity.FontaineMazur.Local.Parameters.Basic

noncomputable section

open Filter Topology Complex Asymptotics
open LaurentPolynomial (T)
open scoped LaurentPolynomial

namespace FontaineMazurTheory.Local.Parameters.Arch

abbrev Class := ℂ[T;T⁻¹] × ℂ

def typeClass (A : RealType) : Class := ((A.angles.map T).sum, A.sign)

@[simp] theorem typeClass_character (b : Bool) : typeClass (.character b) = (1, if b then -1 else 1) := by
  simp [typeClass, RealType.angles, RealType.sign]

@[simp] theorem typeClass_induced (k : ℕ) : typeClass (.induced k) = (T k + T (-k), 0) := by
  simp [typeClass, RealType.angles, RealType.sign]

theorem typeClass_tensor (A B : RealType) : ((A.tensor B).map typeClass).sum = typeClass A * typeClass B := by
  rcases A with a | k <;> rcases B with b | l
  · cases a <;> cases b <;> simp [RealType.tensor]
  · simp [RealType.tensor]
  · simp [RealType.tensor]
  have : (T (k.dist l) + T (-(k.dist l)) : ℂ[T;T⁻¹]) = T (k + -l) + T (-k + l) := by
    unfold Nat.dist
    rcases le_total k l with h | h
    · rw [add_comm]; congr 2 <;> omega
    · congr 2 <;> omega
  simp only [RealType.tensor, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton, typeClass_induced, this, Prod.mk_add_mk, Prod.mk_mul_mk, Nat.cast_add, neg_add, LaurentPolynomial.T_add]
  congr 1 <;> ring

abbrev Rep := Multiset (RealType × ℂ)

variable (R S : Rep)

def gammaOf : Multiset ℂ := R.bind fun a => a.1.gamma.map (· + a.2)

def tensorOf : Rep := R.bind fun a => S.bind fun b => (a.1.tensor b.1).map (·, a.2 + b.2)

def classOf (u : ℝ) : Class := (R.map fun a => exp (-a.2 * u) • typeClass a.1).sum

def Tempered : Prop := ∀ a ∈ R, a.2.re = 0

theorem classOf_tensor : classOf (tensorOf R S) = classOf R * classOf S := by
  ext1 u
  simp only [classOf, tensorOf, Pi.mul_apply, Multiset.map_bind, Multiset.sum_bind, ← Multiset.sum_map_mul_right]
  simp only [← Multiset.sum_map_mul_left, smul_mul_smul_comm, ← typeClass_tensor, Multiset.smul_sum, Multiset.map_map,
    Function.comp_def, neg_add, add_mul, exp_add]

@[simp] theorem classOf_singleton (A : RealType) : classOf {(A, 0)} = fun _ => typeClass A := by ext1; simp [classOf]

theorem tempered_singleton (A : RealType) : Tempered {(A, 0)} := by simp [Tempered]

variable {R S}

theorem mem_tensorOf {c} : c ∈ tensorOf R S ↔ ∃ a ∈ R, ∃ b ∈ S, ∃ A ∈ a.1.tensor b.1, (A, a.2 + b.2) = c := by
  simp only [tensorOf, Multiset.mem_bind, Multiset.mem_map]

theorem mem_gammaOf {μ} : μ ∈ gammaOf R ↔ ∃ a ∈ R, ∃ ν ∈ a.1.gamma, ν + a.2 = μ := by
  simp only [gammaOf, Multiset.mem_bind, Multiset.mem_map]

theorem Tempered.tensor (h : Tempered R) (k : Tempered S) : Tempered (tensorOf R S) := fun c m => by
  obtain ⟨a, ha, b, hb, A, -, rfl⟩ := mem_tensorOf.1 m
  simp [h a ha, k b hb]

def doubled : RealType → Multiset ℕ
  | .character odd => {if odd then 2 else 0}
  | .induced k => {k, k + 2}

theorem gamma_eq_doubled (A : RealType) : A.gamma = (doubled A).map fun n : ℕ => (n : ℂ) / 2 := by
  rcases A with (_ | _) | k <;> simp [doubled, RealType.gamma, add_div]

theorem exists_re_eq {μ} (m : μ ∈ gammaOf R) : ∃ a ∈ R, ∃ n : ℕ, μ.re = n / 2 + a.2.re := by
  obtain ⟨a, ha, ν, hν, rfl⟩ := mem_gammaOf.1 m
  obtain ⟨n, -, rfl⟩ := Multiset.mem_map.1 (gamma_eq_doubled a.1 ▸ hν)
  exact ⟨a, ha, n, by simp⟩

theorem lt_re_of_mem (h : ∀ a ∈ R, |a.2.re| < 1 / 2) {μ} (m : μ ∈ gammaOf R) : -(1 / 2) < μ.re := by
  obtain ⟨a, ha, n, e⟩ := exists_re_eq m
  linarith [(abs_lt.1 (h a ha)).1, n.cast_nonneg (α := ℝ)]

theorem Tempered.of_gamma (h : Tempered S) (lt : ∀ a ∈ R, |a.2.re| < 1 / 2) (eq : gammaOf R = gammaOf S) : Tempered R := fun a ha => by
  obtain ⟨n, m⟩ : ∃ n, n ∈ doubled a.1 := by rcases a.1 with _ | _ <;> simp [doubled]
  obtain ⟨b, hb, k, e⟩ := exists_re_eq (eq ▸ mem_gammaOf.2 ⟨a, ha, _, gamma_eq_doubled _ ▸ Multiset.mem_map_of_mem _ m, rfl⟩)
  simp only [h b hb, add_re, div_ofNat_re, natCast_re, add_zero] at e
  have ⟨l, r⟩ := abs_lt.1 (lt a ha)
  have : n < k + 1 := by rify; linarith
  have : k < n + 1 := by rify; linarith
  obtain rfl : n = k := by omega
  linarith

def piece : ℕ → Class
  | 0 => 1
  | 1 => 0
  | k + 2 => typeClass (.induced k) - piece k

theorem sum_piece (A : RealType) : ((doubled A).map piece).sum = typeClass A := by
  rcases A with (_ | _) | k <;> simp [doubled, piece, Prod.ext_iff]

theorem Tempered.classOf_eq_sum (h : Tempered R) (u : ℝ) :
    classOf R u = ((gammaOf R).map fun μ => exp (-(μ.im * I) * u) • piece ⌊2 * μ.re⌋₊).sum := by
  simp only [classOf, gammaOf, Multiset.map_bind, Multiset.sum_bind, gamma_eq_doubled, Multiset.map_map, ← sum_piece, Multiset.smul_sum]
  congr! 4 with a ha n
  have : (a.2.im : ℂ) * I = a.2 := by simpa [h a ha] using re_add_im a.2
  simp [h a ha, this, mul_div_cancel₀]

theorem Tempered.classOf_eq (h : Tempered R) (k : Tempered S) (eq : gammaOf R = gammaOf S) : classOf R = classOf S :=
  funext fun u => by rw [h.classOf_eq_sum, k.classOf_eq_sum, eq]

def expSum (g : Multiset ℂ) (u : ℝ) : ℂ := (g.map fun μ => exp (-μ * u)).sum

@[fun_prop] theorem continuous_expSum (g : Multiset ℂ) : Continuous (expSum g) := continuous_multiset_sum _ fun _ _ => by fun_prop

theorem exists_poisson (u : ℝ) : ∃ L : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ, ∀ k, L (T k) = exp (-(k.natAbs / 2) * u) :=
  ⟨(AddMonoidAlgebra.basis ℤ ℂ).constr ℂ fun k => exp (-(k.natAbs / 2) * u), (AddMonoidAlgebra.basis ℤ ℂ).constr_basis ℂ _⟩

def term (u : ℝ) : Class →ₗ[ℂ] ℂ := (((1 + exp (-u)) / 2 : ℂ) • (exists_poisson u).choose).coprod (((1 - exp (-u)) / 2 : ℂ) • .id)

theorem term_typeClass (u : ℝ) (A : RealType) : term u (typeClass A) = expSum A.gamma u := by
  have e := (exists_poisson u).choose_spec
  unfold term
  generalize (exists_poisson u).choose = L at e
  have one : L 1 = 1 := by simpa using e 0
  rcases A with (_ | _) | k <;> simp [expSum, RealType.gamma, one, e, add_mul, exp_add] <;> ring

theorem term_classOf (R : Rep) (u : ℝ) : term u (classOf R u) = expSum (gammaOf R) u := by
  simp only [classOf, map_multiset_sum, Multiset.map_map, Function.comp_def, map_smul, term_typeClass, expSum, gammaOf,
    Multiset.map_bind, Multiset.sum_bind, smul_eq_mul, ← Multiset.sum_map_mul_left, ← exp_add]
  congr! 5; ring

theorem isBigO_term {c : ℝ} {μ : ℂ} (s : Finset ℂ) (a : ℂ → ℂ) (out : μ ∉ s)
    (h : (fun u : ℝ => a μ * exp (-μ * u) + ∑ ν ∈ s, a ν * exp (-ν * u)) =O[atTop] fun _ => c) :
    (fun u : ℝ => a μ * exp (-μ * u)) =O[atTop] fun _ => c := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simpa using h
  | insert ν s new ih =>
    rw [Finset.mem_insert, not_or] at out
    obtain ⟨t, ne⟩ : ∃ t : ℝ, exp (-μ * t) ≠ exp (-ν * t) := by
      by_contra! e
      have d (z : ℂ) : HasDerivAt (fun t : ℝ => exp (z * t)) z 0 := by
        simpa using ((hasDerivAt_id ((0 : ℝ) : ℂ)).const_mul z).cexp.comp_ofReal
      exact out.1 (neg_injective ((d (-μ)).unique (by simpa only [e] using d (-ν))))
    have := ih (fun z => (exp (-z * t) - exp (-ν * t)) * a z) out.2 <|
      ((h.comp_tendsto (tendsto_atTop_add_const_right _ t tendsto_id)).sub (h.const_mul_left (exp (-ν * t)))).congr_left fun u => by
        have e z : (exp (-z * t) - exp (-ν * t)) * a z * exp (-z * u) =
            a z * exp (-z * (u + t : ℝ)) - exp (-ν * t) * (a z * exp (-z * u)) := by rw [ofReal_add, mul_add, exp_add]; ring
        simp only [e, Function.comp_apply, id, Finset.sum_insert new, Finset.sum_sub_distrib, ← Finset.mul_sum]
        linear_combination -e ν
    simp only [mul_assoc] at this
    exact (isBigO_const_mul_left_iff (sub_ne_zero.2 ne)).1 this

open Classical in
theorem isBigO_count {g g' : Multiset ℂ} {c : ℝ} (h : ∀ u > 0, ‖expSum g u - expSum g' u‖ ≤ c) (μ : ℂ) :
    (fun u : ℝ => (g.count μ - g'.count μ) * exp (-μ * u)) =O[atTop] fun _ => c := by
  let s := insert μ (g.toFinset ∪ g'.toFinset)
  have e (m : Multiset ℂ) (sub : m.toFinset ⊆ s) (u : ℝ) : ∑ ν ∈ s, m.count ν * exp (-ν * u) = expSum m u := by
    rw [expSum, Finset.sum_multiset_map_count, Finset.sum_subset sub (by simp +contextual)]; simp
  refine isBigO_term (s.erase μ) (fun ν => g.count ν - g'.count ν) (by simp) (.of_bound' ((eventually_gt_atTop 0).mono fun u pos => ?_))
  rw [Finset.add_sum_erase s (fun ν => (g.count ν - g'.count ν) * exp (-ν * u)) (by simp [s])]
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [e g (by grind), e g' (by grind)]
  exact (h u pos).trans (le_abs_self c)

theorem eq_of_expSum {g g' : Multiset ℂ} (h : ∀ u > 0, expSum g u = expSum g' u) : g = g' := by
  classical
  ext μ
  obtain ⟨u, e⟩ := (isBigO_zero_right_iff.1 (isBigO_count (g := g) (g' := g') (c := 0) (fun u pos => by simp [h u pos]) μ)).exists
  simpa [sub_eq_zero] using e

theorem re_nonneg_of_expSum {g : Multiset ℂ} {c : ℝ} (h : ∀ u > 0, ‖expSum g u‖ ≤ c) {μ : ℂ} (m : μ ∈ g) : 0 ≤ μ.re := by
  have := (isBigO_const_mul_left_iff (by simpa using m)).1 (isBigO_count (g := g) (g' := 0) (c := c) (by simpa [expSum] using h) μ)
  by_contra! lt
  refine not_isBoundedUnder_of_tendsto_atTop ?_ this.isBoundedUnder_le
  simpa [Function.comp_def, norm_exp] using Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (neg_pos.2 lt))

def curvePower : ℕ → Rep
  | 0 => {(.character false, 0)}
  | k + 1 => tensorOf (curvePower k) {(.induced 1, 0)}

theorem exists_mem_curvePower (k : ℕ) : ∃ n, (.induced k, 0) ∈ curvePower n := by
  induction k with
  | zero => exact ⟨2, by simp [curvePower, tensorOf, RealType.tensor]⟩
  | succ k ih =>
    obtain ⟨n, m⟩ := ih
    exact ⟨n + 1, mem_tensorOf.2 ⟨_, m, _, Multiset.mem_singleton_self _, .induced (k + 1), by simp [RealType.tensor], by simp⟩⟩

theorem exists_shift_mem {a} (m : a ∈ R) : ∃ n, a.2 ∈ gammaOf (tensorOf R (curvePower n)) := by
  obtain ⟨k, hk⟩ : ∃ k, .induced 0 ∈ a.1.tensor (.induced k) := by
    rcases a.1 with _ | k
    exacts [⟨0, by simp [RealType.tensor]⟩, ⟨k, by simp [RealType.tensor]⟩]
  exact (exists_mem_curvePower k).imp fun n hn =>
    mem_gammaOf.2 ⟨_, mem_tensorOf.2 ⟨a, m, _, hn, _, hk, rfl⟩, 0, by simp [RealType.gamma], by simp⟩

end FontaineMazurTheory.Local.Parameters.Arch
