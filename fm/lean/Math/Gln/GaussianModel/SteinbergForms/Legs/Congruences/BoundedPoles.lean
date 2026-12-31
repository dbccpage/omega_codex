import Gln.GaussianModel.SteinbergForms.Legs.Congruences.IntegralAutomorphisms

noncomputable section

namespace SteinbergForms.Legs.Congr
open Abelian MvPowerSeries IsLocalRing
open scoped Polynomial

variable {α ι R : Type} [CommRing R] [Fintype ι] {vol a b c n L : ℕ}

variable (α ι R) in
structure Tower (vol : ℕ) where
  T : ℕ → Submodule R (α → MvPowerSeries ι R)
  one (j) : 1 ∈ T j
  mul {i j : ℕ} {f g : α → MvPowerSeries ι R} : f ∈ T i → g ∈ T j → f * g ∈ T (i + j)
  sat {j : ℕ} {f : α → MvPowerSeries ι R} : f ∈ T j → ∀ (r : R) a, C r ∣ f a → ∃ g ∈ T j, f = r • g
  dim {j : ℕ} : 0 < j → ∃ b : Fin (vol * j ^ Fintype.card ι) → α → MvPowerSeries ι R, T j = .span R (Set.range b)
  separates (a b : α) : a ≠ b → ∃ f ∈ T 1, constantCoeff (f a) = 0 ∧ constantCoeff (f b) = 1
  coords (a : α) (i : ι) : ∃ f ∈ T 1, f a - X i ∈ deep ι R 2

def funs (y : α → Germ ι ι R) (i : ι) (a : α) : MvPowerSeries ι R := y a i

theorem aeval_germFunctions_eq_pull (y : α → Germ ι ι R) (Q : MvPolynomial ι R) (a) : MvPolynomial.aeval (funs y) Q a = (y a).pull Q := by
  induction Q using MvPolynomial.induction_on <;> simp [*, funs, MvPowerSeries.algebraMap_apply]

namespace Tower
variable (Y : Tower α ι R vol) {f : α → MvPowerSeries ι R}

theorem up (h : f ∈ Y.T a) (l : a ≤ b) : f ∈ Y.T b := by simpa [l] using Y.mul h (Y.one (b - a))

theorem prod {β} (s : Finset β) {f : β → α → MvPowerSeries ι R} {c : β → ℕ} (h : ∀ i, f i ∈ Y.T (c i)) : ∏ i ∈ s, f i ∈ Y.T (∑ i ∈ s, c i) := by
  induction s using Finset.cons_induction with
  | empty => exact Y.one _
  | cons i s m ih => simpa only [Finset.prod_cons, Finset.sum_cons] using Y.mul (h i) ih

theorem pow (h : f ∈ Y.T c) (n : ℕ) : f ^ n ∈ Y.T (n * c) := by simpa using Y.prod (.range n) fun _ => h

theorem aeval_mem {y : ι → α → MvPowerSeries ι R} (h : ∀ i, y i ∈ Y.T c) {Q : MvPolynomial ι R} (d : Q.totalDegree ≤ n) :
    MvPolynomial.aeval y Q ∈ Y.T (n * c) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine sum_mem fun e m => ?_
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Y.up (Y.prod _ fun i => Y.pow (h i) _) (by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right c ((MvPolynomial.le_totalDegree m).trans d)))

theorem eval_mem {P : (α → MvPowerSeries ι R)[X]} (m : ∀ j, P.coeff j ∈ Y.T a) (d : P.natDegree ≤ n) (h : f ∈ Y.T c) : P.eval f ∈ Y.T (a + n * c) :=
  P.eval_eq_sum (x := f) ▸ sum_mem fun j s => Y.mul (m j) (Y.up (Y.pow h j) (Nat.mul_le_mul_right c ((P.le_natDegree_of_mem_supp j s).trans d)))

theorem derivative_mem {P : (α → MvPowerSeries ι R)[X]} (m : ∀ j, P.coeff j ∈ Y.T a) (d : P.natDegree ≤ n) (h : f ∈ Y.T c) :
    P.derivative.eval f ∈ Y.T (a + n * c) :=
  Y.eval_mem (fun j => by simpa [Polynomial.coeff_derivative, mul_comm] using nsmul_mem (m (j + 1)) (j + 1)) (P.natDegree_derivative_le.trans (by omega)) h

section
variable [Fintype α]

theorem exists_values (r : α → R) : ∃ f ∈ Y.T (Fintype.card α), ∀ a, constantCoeff (f a) = r a := by
  classical
  have H (a b) : ∃ f ∈ Y.T 1, (a ≠ b → constantCoeff (f a) = 0) ∧ constantCoeff (f b) = 1 :=
    if h : a = b then ⟨1, Y.one _, by simp [h]⟩ else by simpa [h] using Y.separates a b h
  choose f m z o using H
  refine ⟨∑ b, r b • ∏ a, f a b, sum_mem fun b _ => Submodule.smul_mem _ _ (by simpa using Y.prod .univ (m · b)), fun a => ?_⟩
  rw [Finset.sum_apply, map_sum, Fintype.sum_eq_single a]
  · simp [o]
  · exact fun b n => by simp [Finset.prod_eq_zero (f := fun x => constantCoeff (f x b a)) (Finset.mem_univ a) (z a b n.symm)]

theorem exists_coords : ∃ y : α → Germ ι ι R, (∀ i, funs y i ∈ Y.T (2 * Fintype.card α + 1)) ∧ ∀ a i, y a i - X i ∈ deep ι R 2 := by
  classical
  choose E m e using fun b : α => Y.exists_values fun a => if a = b then 1 else 0
  choose f m' d using Y.coords
  have X1 (i) : X i ∈ deep ι R 1 := by simp
  have H (a i) : (∑ b, E b ^ 2 * f b i) a - X i ∈ deep ι R 2 := by
    rw [Finset.sum_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ a), add_sub_assoc]
    refine add_mem (sum_mem fun b n => Ideal.mul_mem_right _ _ (pow_mem_deep (n := 1) (by simp [e, (Finset.ne_of_mem_erase n).symm]) 2)) ?_
    convert add_mem (Ideal.mul_mem_left _ (E a a ^ 2) (d a i)) (mul_mem_deep (mem_deep_one (f := E a a ^ 2 - 1).2 (by simp [e])) (X1 i)) using 1
    simp only [Pi.mul_apply, Pi.pow_apply]; ring
  exact ⟨fun a => ⟨fun i => (∑ b, E b ^ 2 * f b i) a, fun i => mem_deep_one.1 ((Submodule.sub_mem_iff_left _ (X1 i)).1 (deep_anti one_le_two (H a i)))⟩,
    fun i => sum_mem (t := .univ) (f := fun b => E b ^ 2 * f b i) fun b _ => Y.mul (Y.pow (m b) 2) (m' b i), H⟩

theorem exists_jets (F : α → MvPowerSeries ι R) (n) : ∃ c, ∃ f ∈ Y.T c, ∀ a, F a - f a ∈ deep ι R n := by
  classical
  choose E m e using fun b : α => Y.exists_values fun a => if a = b then 1 else 0
  obtain ⟨y, my, dy⟩ := Y.exists_coords
  induction n with
  | zero => exact ⟨0, 0, zero_mem _, by simp⟩
  | succ n ih =>
    obtain ⟨c, f, mf, d⟩ := ih
    choose Q h using fun a => (⟨_, sub_trunc_mem (F a - f a) (n + 1)⟩ : ∃ Q : MvPolynomial ι R, F a - f a - Q ∈ deep ι R (n + 1))
    have q (a) := (Submodule.sub_mem_iff_right _ (d a)).1 (deep_anti n.le_succ (h a))
    obtain ⟨N, hN⟩ := Finite.exists_le fun a => (Q a).totalDegree
    refine ⟨_, _, add_mem (Y.up mf (le_max_left ..)) (Y.up (sum_mem (t := .univ) fun b _ => Y.mul (Y.aeval_mem my (hN b)) (m b)) (le_max_right ..)), fun a => ?_⟩
    convert sub_mem (sub_mem (h a) (add_comm 1 n ▸ Germ.pull_sub_mem (y := .id) (dy a) (q a))) (sum_mem (t := .univ) fun b _ =>
      mul_mem_deep ((y a).pull_deep (q b)) (mem_deep_one (f := E b a - if a = b then 1 else 0).2 (by simp [e]))) using 1
    simp [aeval_germFunctions_eq_pull, mul_sub]; ring

end

variable [IsLocalRing R]

def red (a : α) : (α → MvPowerSeries ι R) →+* MvPowerSeries ι (ResidueField R) := (map (residue R)).comp (Pi.evalRingHom _ a)

omit [Fintype ι] in
theorem red_apply (a : α) : red a f = (f a).map (residue R) := rfl

omit [Fintype ι] in
theorem red_smul (a : α) (r : R) : red a (r • f) = residue R r • red a f := by ext; simp [red_apply]

variable {y : α → Germ ι ι R} {s : α}

theorem jacobian_eq_one [DecidableEq ι] {R : Type} [CommRing R] {y : Germ ι ι R} (h : ∀ i, y i - X i ∈ deep ι R 2) : jacobian y = 1 := by
  rw [← Germ.jacobian_id]; ext i j; exact sub_eq_zero.1 ((mem_deep_two.1 (h i)).2 j)

theorem order_aeval (d : ∀ i, y s i - X i ∈ deep ι R 2) {Q : MvPolynomial ι R} (h : Q.map (residue R) ≠ 0) :
    (red s (MvPolynomial.aeval (funs y) Q)).order ≤ Q.totalDegree := by
  classical
  refine le_of_not_gt fun l => h ?_
  have u : IsUnit (jacobian ((y s).map (residue R))) := by simp [jacobian_eq_one d]
  have := ((y s).map (residue R)).inv.pull_deep (m := Q.totalDegree + 1) (mem_deep_iff.2 (Order.add_one_le_of_lt l))
  rw [red_apply, aeval_germFunctions_eq_pull, Germ.map_pull, ← Germ.comp_pull, Germ.comp_inv u, Germ.id_pull] at this
  ext e
  by_cases m : e ∈ Q.support
  · simpa [MvPolynomial.coeff_map] using mem_deep.1 this e (Nat.lt_succ_of_le (MvPolynomial.le_totalDegree m))
  · simp [MvPolynomial.coeff_map, MvPolynomial.notMem_support_iff.1 m]

variable (my : ∀ i, funs y i ∈ Y.T c) (dy : ∀ i, y s i - X i ∈ deep ι R 2) (h : f ∈ Y.T c) (c0 : 0 < c)
  (l : vol * ((Fintype.card ι + 1) * c) ^ Fintype.card ι < L)
include my dy h c0 l

theorem exists_relation : ∃ P : (MvPolynomial ι R)[X], P.natDegree ≤ L ∧ (∀ j, (P.coeff j).totalDegree ≤ Fintype.card ι * L) ∧
    let Q := P.map ((red s).comp (MvPolynomial.aeval (R := R) (funs y)).toRingHom); Q ≠ 0 ∧ Q.IsRoot (red s f) := by
  classical
  obtain ⟨b, e⟩ := Y.dim (j := L * ((Fintype.card ι + 1) * c)) (by have := l.pos; positivity)
  let ex (d : ι → Fin L) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => d i
  have inj : Function.Injective ex := fun d e k => funext fun i => Fin.ext congr($k i)
  have deg (d) (r : R) : (MvPolynomial.monomial (ex d) r).totalDegree ≤ Fintype.card ι * L :=
    (MvPolynomial.totalDegree_monomial_le ..).trans ((Finsupp.degree_eq_sum (ex d)).trans_le (Finset.sum_le_card_nsmul _ _ L fun i _ => (d i).2.le))
  let z (j : Fin L × (ι → Fin L)) := MvPolynomial.aeval (funs y) (MvPolynomial.monomial (ex j.2) (1 : R)) * f ^ j.1.1
  have sp {g} (m : g ∈ Submodule.span R (Set.range b)) : red s g ∈ Submodule.span (ResidueField R) (Set.range fun i => red s (b i)) := by
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 m
    exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => residue R (r i), by simp only [map_sum, red_smul]⟩
  obtain ⟨r, S, j, ne⟩ := Fintype.not_linearIndependent_iff.1 fun k : LinearIndependent (ResidueField R) fun j => red s (z j) => by
    have := (linearIndependent_le_span_aux' _ k (Set.range fun i => red s (b i)) (Set.range_subset_iff.2 fun j =>
      sp (e ▸ Y.up (Y.mul (Y.aeval_mem my (deg ..)) (Y.pow h j.1)) (by nlinarith [j.1.2])))).trans (Fintype.card_range_le _)
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, mul_pow L] at this
    nlinarith [pow_pos l.pos (Fintype.card ι)]
  obtain ⟨r, rfl⟩ := (residue_surjective (R := R)).comp_left r
  let Q (j : Fin L) := ∑ d, MvPolynomial.monomial (ex d) (r (j, d))
  refine ⟨∑ j : Fin L, .monomial j (Q j), Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => (Polynomial.natDegree_monomial_le _).trans j.2.le, fun k => ?_, fun k => ?_, ?_⟩
  · rw [Polynomial.finsetSum_coeff]
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
    rw [Polynomial.coeff_monomial]; split_ifs
    exacts [MvPolynomial.totalDegree_finsetSum_le fun d _ => deg .., by simp]
  · have k : red s (MvPolynomial.aeval (funs y) (Q j.1)) = 0 := by
      simpa [Polynomial.coeff_monomial, Fin.val_inj] using congr(Polynomial.coeff $k j.1.1)
    simpa [k] using order_aeval dy (Q := Q j.1) fun k => ne (by simpa [Q, MvPolynomial.coeff_sum, inj.eq_iff] using congr(($k).coeff (ex j.2)))
  · simp only [← red_smul, Function.comp_apply, Fintype.sum_prod_type, z, ← smul_mul_assoc, ← map_smul, smul_eq_mul, mul_one] at S
    simpa [Polynomial.map_sum, Polynomial.eval_finsetSum, Q] using S

theorem order_le (n : red s f ≠ 0) : (red s f).order ≤ (Fintype.card ι * L : ℕ) := by
  obtain ⟨P, -, d, p, r⟩ := Y.exists_relation my dy h c0 l
  generalize e : P.map ((red s).comp (MvPolynomial.aeval (R := R) (funs y)).toRingHom) = Q at p r
  obtain ⟨G, g, nd⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p 0
  generalize Q.rootMultiplicity 0 = m at g
  rw [map_zero, sub_zero] at g nd
  have k : G.coeff 0 = red s (MvPolynomial.aeval (funs y) (P.coeff m)) := by simpa [Polynomial.coeff_X_pow_mul'] using congr(Polynomial.coeff $(e.trans g) m).symm
  obtain ⟨u, hu⟩ := Polynomial.IsRoot.dvd_coeff_zero (show G.IsRoot (red s f) by simpa [g, n] using r)
  refine le_trans (by rw [← k, hu]; exact le_self_add.trans le_order_mul) ((order_aeval dy fun z => nd (Polynomial.X_dvd_iff.2 ?_)).trans (Nat.cast_le.2 (d m)))
  have : (P.coeff m : MvPowerSeries ι R).map (residue R) = 0 := by ext d; simpa [MvPolynomial.coeff_map] using congr(($z).coeff d)
  rw [k, red_apply, aeval_germFunctions_eq_pull, Germ.map_pull, this, map_zero]

theorem exists_separable (ch : (L.factorial : ResidueField R) ≠ 0) :
    ∃ P : (MvPolynomial ι R)[X], P.natDegree ≤ L ∧ (∀ j, (P.coeff j).totalDegree ≤ Fintype.card ι * L) ∧
      let Q := P.map (MvPolynomial.aeval (R := R) (funs y)).toRingHom; red s (Q.eval f) = 0 ∧ red s (Q.derivative.eval f) ≠ 0 := by
  obtain ⟨P, n, d, p, r⟩ := Y.exists_relation my dy h c0 l
  generalize e : P.map ((red s).comp (MvPolynomial.aeval (R := R) (funs y)).toRingHom) = Q at p r
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero ((Polynomial.rootMultiplicity_pos p).2 r).ne'
  refine ⟨Polynomial.derivative^[m] P, (P.natDegree_iterate_derivative m).trans (by omega), fun j => ?_, ?_⟩
  · rw [Polynomial.coeff_iterate_derivative]; exact (MvPolynomial.totalDegree_smul_le ..).trans (d _)
  simp only [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, ← Polynomial.derivative_map, Polynomial.map_map, ← Polynomial.iterate_derivative_map, e]
  refine ⟨Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega), ?_⟩
  rw [← Function.iterate_succ_apply' Polynomial.derivative, Nat.succ_eq_add_one, ← hm, Polynomial.eval_iterate_derivative_rootMultiplicity,
    ← Nat.cast_smul_eq_nsmul (ResidueField R)]
  refine smul_ne_zero (ne_zero_of_dvd_ne_zero ch (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial ?_))) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero _ p)
  simpa using (Polynomial.natDegree_le_of_dvd (Q.pow_rootMultiplicity_dvd (red s f)) p).trans ((e ▸ Polynomial.natDegree_map_le).trans n)

end Tower
end SteinbergForms.Legs.Congr
