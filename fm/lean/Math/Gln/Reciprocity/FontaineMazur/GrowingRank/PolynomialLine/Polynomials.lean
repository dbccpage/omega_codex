import Gln.Reciprocity.FontaineMazur.GrowingRank.PolynomialLine.VanishingOrder
import Gln.Reciprocity.FontaineMazur.GrowingRank.PolynomialLine.Defs
import Gln.Reciprocity.FontaineMazur.GrowingRank.Colength

noncomputable section

open NumberField IsDedekindDomain Polynomial Finset ParabolicBundle

namespace FontaineMazurTheory.Format.Orders

variable {F T : Type} [Field F] [NumberField F] [Fintype T] {N : ℕ} (c : T → OnePoint (𝓞 F)) (e e' : T → ℕ)

def equation (z : OnePoint (𝓞 F)) : (𝓞 F)[X] := z.elim 1 (X - C ·)

def finitePart : (𝓞 F)[X] := ∏ t, equation (c t) ^ e t

def atInfinity : ℕ := ∑ t, (c t).elim (e t) 0

theorem monic_equation (z : OnePoint (𝓞 F)) : (equation z).Monic := by cases z; exacts [monic_one, monic_X_sub_C _]

theorem monic_finitePart : (finitePart c e).Monic := monic_prod_of_monic _ _ fun _ _ => (monic_equation _).pow _

theorem natDegree_finitePart : (finitePart c e).natDegree + atInfinity c e = ∑ t, e t := by
  rw [finitePart, natDegree_prod_of_monic _ _ fun _ _ => (monic_equation _).pow _, atInfinity, ← sum_add_distrib]
  exact sum_congr rfl fun t _ => by cases c t <;> simp [equation]

theorem finitePart_add : finitePart c (e + e') = finitePart c e * finitePart c e' := by simp [finitePart, pow_add, prod_mul_distrib]

variable {c e e'}

theorem finitePart_dvd (le : e ≤ e') : finitePart c e ∣ finitePart c e' := prod_dvd_prod_of_dvd _ _ fun t _ => pow_dvd_pow _ (le t)

theorem atInfinity_cases (inj : c.Injective) : (∀ e, atInfinity c e = 0) ∨ ∃ t, ∀ e, atInfinity c e = (c t).elim (e t) 0 ∧ atInfinity c e = e t := by
  have zero {t} (ne : c t ≠ .infty) (k : ℕ) : (c t).elim k 0 = 0 := by cases h : c t <;> simp_all
  by_cases! h : ∃ t, c t = .infty
  · obtain ⟨t, ht⟩ := h
    refine .inr ⟨t, fun e => ?_⟩
    rw [atInfinity, Fintype.sum_eq_single t fun u ne => zero (ht ▸ inj.ne ne) _]
    simp [ht]
  · exact .inl fun e => sum_eq_zero fun t _ => zero (h t) _

theorem exists_toFn {R : Type} [CommRing R] (x : Fin (N + 1) → R) : ∃ p : R[X], p.degree < (N + 1 : ℕ) ∧ toFn _ p = x := by
  classical exact ⟨_, ofFn_degree_lt x, toFn_comp_ofFn_eq_id _ x⟩

theorem toFn_mem_vanishing {p : F[X]} (hp : p.degree < (N + 1 : ℕ)) (z : OnePoint (𝓞 F)) (k : ℕ) :
    toFn _ p ∈ vanishing N z k ↔ (equation z).map (algebraMap _ F) ^ k ∣ p ∧ p.degree < (N + 1 - z.elim k 0 : ℕ) := by
  have high := (degree_lt_iff_coeff_zero ..).1 hp
  have lt : p.natDegree < N + 1 := Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 high)
  rw [mem_vanishing, show toFn (N + 1) p = (p.coeff ·.1) from rfl]
  cases z with
  | infty =>
    simp only [degree_lt_iff_coeff_zero, equation, OnePoint.elim_infty, Polynomial.map_one, one_pow, one_dvd, true_and,
      OnePoint.map_infty, Matrix.mulVec, dotProduct, jetMatrix_infty_apply, boole_mul, sum_ite_eq', mem_univ, ite_true]
    refine ⟨fun h m le => (le_or_gt (N + 1) m).elim (high m) fun lt => ?_, fun h j lt => h _ (by simp; omega)⟩
    simpa only [Fin.rev_rev] using h (Fin.rev ⟨m, lt⟩) (by simp; omega)
  | coe z =>
    simp only [equation, OnePoint.elim_some, OnePoint.map_some, jetMatrix_coe_mulVec _ lt, Pi.zero_apply, Nat.sub_zero, hp, and_true,
      Polynomial.map_sub, map_X, map_C, X_sub_C_pow_dvd_iff, X_pow_dvd_iff, ← taylor_apply]
    exact ⟨fun h m hm => (lt_or_ge m (N + 1)).elim (fun lt => h ⟨m, lt⟩ hm) fun le =>
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega), fun h j => h j⟩

theorem toFn_mem_inf (inj : c.Injective) {p : F[X]} (hp : p.degree < (N + 1 : ℕ)) :
    toFn _ p ∈ univ.inf (fun t => vanishing N (c t) (e t)) ↔
      (finitePart c e).map (algebraMap _ F) ∣ p ∧ p.degree < (N + 1 - atInfinity c e : ℕ) := by
  simp only [Submodule.mem_finsetInf, mem_univ, true_imp_iff, toFn_mem_vanishing hp, forall_and, finitePart,
    Polynomial.map_prod, Polynomial.map_pow]
  refine and_congr ⟨Fintype.prod_dvd_of_coprime fun t u ne => .pow ?_, fun h t =>
    (dvd_prod_of_mem (fun t => (equation (c t)).map (algebraMap _ F) ^ e t) (mem_univ t)).trans h⟩
    ⟨fun h => ?_, fun h t => h.trans_le (Nat.cast_le.2 (Nat.sub_le_sub_left
      (single_le_sum (f := fun t => (c t).elim (e t) 0) (fun _ _ => Nat.zero_le _) (mem_univ t)) _))⟩
  · have := inj.ne ne
    revert this
    cases c t <;> cases c u <;> simp [equation, isCoprime_one_left, isCoprime_one_right]
    exact pairwise_coprime_X_sub_C RingOfIntegers.coe_injective (i := _) (j := _)
  · obtain eq | ⟨t, eq⟩ := atInfinity_cases inj
    exacts [eq e ▸ hp, (eq e).1 ▸ h t]

theorem comp_toFn (p : (𝓞 F)[X]) : algebraMap _ F ∘ toFn N p = toFn N (p.map (algebraMap _ F)) := funext fun _ => (coeff_map ..).symm

theorem toFn_mem_points (inj : c.Injective) {p : (𝓞 F)[X]} (hp : p.degree < (N + 1 : ℕ)) :
    toFn _ p ∈ points (univ.inf fun t => vanishing N (c t) (e t)) ↔ finitePart c e ∣ p ∧ p.degree < (N + 1 - atInfinity c e : ℕ) := by
  rw [mem_points, comp_toFn, toFn_mem_inf inj (degree_map_le.trans_lt hp),
    map_dvd_map _ RingOfIntegers.coe_injective (monic_finitePart ..), degree_map_eq_of_injective RingOfIntegers.coe_injective]

theorem finrank_inf (inj : c.Injective) : Module.finrank F ↥(univ.inf fun t => vanishing N (c t) (e t)) = N + 1 - ∑ t, e t := by
  classical
  have monic := (monic_finitePart c e).map (algebraMap _ F)
  let φ := toFn (N + 1) ∘ₗ LinearMap.mulLeft F ((finitePart c e).map (algebraMap _ F)) ∘ₗ (degreeLT F (N + 1 - ∑ t, e t)).subtype
  have deg (q : F[X]) : q ∈ degreeLT F (N + 1 - ∑ t, e t) ↔
      ((finitePart c e).map (algebraMap _ F) * q).degree < (N + 1 - atInfinity c e : ℕ) := by
    obtain rfl | ne := eq_or_ne q 0
    · simp
    rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt ne, ← natDegree_lt_iff_degree_lt (mul_ne_zero monic.ne_zero ne),
      monic.natDegree_mul' ne, (monic_finitePart c e).natDegree_map, ← natDegree_finitePart c e]
    omega
  have small (q hq) := ((deg q).1 hq).trans_le (Nat.cast_le.2 (Nat.sub_le ..))
  have eq : (univ.inf fun t => vanishing N (c t) (e t)) = LinearMap.range φ := by
    refine le_antisymm (fun x hx => ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := exists_toFn x
      obtain ⟨⟨q, rfl⟩, lt⟩ := (toFn_mem_inf inj hp).1 hx
      exact ⟨⟨q, (deg q).2 lt⟩, rfl⟩
    · rintro _ ⟨⟨q, hq⟩, rfl⟩
      exact (toFn_mem_inf inj (small q hq)).2 ⟨dvd_mul_right .., (deg q).1 hq⟩
  rw [eq, LinearMap.finrank_range_of_inj, (degreeLTEquiv ..).finrank_eq, Module.finrank_fin_fun]
  refine (injective_iff_map_eq_zero φ).2 fun ⟨q, hq⟩ zero => Subtype.ext ((mul_eq_zero_iff_left monic.ne_zero).1 (ext fun m => ?_))
  exact (lt_or_ge m (N + 1)).elim (fun lt => congrFun zero ⟨m, lt⟩) ((degree_lt_iff_coeff_zero ..).1 (small q hq) m)

variable (𝔭 : HeightOneSpectrum (𝓞 F)) {f f' g : (𝓞 F)[X]} {b b' : ℝ}

def Bezout (f g : (𝓞 F)[X]) (b : ℝ) : Prop := ∃ (ρ : 𝓞 F) (u v : _), ρ ≠ 0 ∧ (𝔭.ord (ρ : F) : ℝ) ≤ b ∧ u * f + v * g = C ρ

variable {𝔭}

theorem Bezout.symm : Bezout 𝔭 f g b → Bezout 𝔭 g f b := fun ⟨ρ, u, v, ne, le, eq⟩ => ⟨ρ, v, u, ne, le, by rwa [add_comm]⟩

theorem Bezout.one : Bezout 𝔭 1 g 0 := ⟨1, 1, 0, by simp⟩

omit [Fintype T] in
theorem Bezout.prod {s : Finset T} {f : T → (𝓞 F)[X]} {b : T → ℝ} (h : ∀ t ∈ s, Bezout 𝔭 (f t) g (b t)) :
    Bezout 𝔭 (∏ t ∈ s, f t) g (∑ t ∈ s, b t) := by
  induction s using cons_induction with
  | empty => exact .one
  | cons t s out ih =>
    rw [forall_mem_cons] at h
    obtain ⟨ρ, u, v, ne, le, eq⟩ := h.1
    obtain ⟨ρ', u', v', ne', le', eq'⟩ := ih h.2
    refine ⟨ρ * ρ', u * u', v * C ρ' + u * f t * v', mul_ne_zero ne ne', ?_, by rw [C_mul, prod_cons, ← eq, ← eq']; ring⟩
    simpa [HeightOneSpectrum.ord_mul, ne, ne'] using add_le_add le le'

theorem exists_binomial (z z' : 𝓞 F) (k k' : ℕ) : ∃ u v, u * (X - C z) ^ k + v * (X - C z') ^ k' = C ((z - z') ^ (k + k')) := by
  rw [← Ideal.mem_span_pair, C_pow, show C (z - z') = -1 * (X - C z) + (X - C z') by simp]
  exact Ideal.add_pow_mem_of_pow_mem_of_le _ (m := k) (n := k') (by rw [mul_pow]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.subset_span (by simp)) (by omega)

theorem bezout_equation {z z' : OnePoint (𝓞 F)} (ne : z ≠ z') (k k' : ℕ) :
    Bezout 𝔭 (equation z ^ k) (equation z' ^ k') ((k + k') * Line.closeness 𝔭 z z') := by
  cases z with
  | infty => simpa [equation, show Line.closeness 𝔭 .infty z' = 0 from rfl] using Bezout.one
  | coe z => cases z' with
    | infty => simpa [equation, show Line.closeness 𝔭 z .infty = 0 from rfl] using Bezout.one.symm
    | coe z' =>
      obtain ⟨u, v, eq⟩ := exists_binomial z z' k k'
      exact ⟨_, u, v, pow_ne_zero _ (sub_ne_zero.2 (by simpa using ne)), by simp [Line.closeness, HeightOneSpectrum.ord_pow], eq⟩

theorem smul_mem_sup (inj : c.Injective) (room : ∑ t, max (e t) (e' t) ≤ N + 1) {ρ u v}
    (eq : u * finitePart c (e - e') + v * finitePart c (e' - e) = C ρ) {x}
    (hx : x ∈ points (univ.inf fun t => vanishing N (c t) (min (e t) (e' t)))) :
    ρ • x ∈ points (univ.inf fun t => vanishing N (c t) (e t)) ⊔ points (univ.inf fun t => vanishing N (c t) (e' t)) := by
  wlog le : atInfinity c e' ≤ atInfinity c e generalizing e e' u v
  · rw [sup_comm]
    exact this (by simpa only [max_comm] using room) ((add_comm ..).trans eq) (by simpa only [min_comm] using hx) (not_le.1 le).le
  have ends : atInfinity c (e ⊓ e') = atInfinity c e' ∧ atInfinity c (e ⊔ e') = atInfinity c e := by
    obtain h | ⟨t, h⟩ := atInfinity_cases inj
    · simp [h]
    · simpa [(h _).2] using le
  obtain ⟨p, hp, rfl⟩ := exists_toFn x
  obtain ⟨⟨q, hq⟩, lt⟩ := (toFn_mem_points (e := e ⊓ e') inj hp).1 hx
  have mem {e p} (dvd : finitePart c e ∣ p) (lt : p.degree < (N + 1 - atInfinity c e : ℕ)) :=
    (toFn_mem_points inj (lt.trans_le (Nat.cast_le.2 (Nat.sub_le ..)))).2 ⟨dvd, lt⟩
  have split (e e' : T → ℕ) : finitePart c e = finitePart c (e ⊓ e') * finitePart c (e - e') := by
    rw [← finitePart_add]; congr; ext; simp; omega
  let r := u * q * finitePart c e %ₘ finitePart c (e ⊔ e')
  have short : r.degree < (N + 1 - atInfinity c e : ℕ) := (degree_modByMonic_lt _ (monic_finitePart ..)).trans_le <|
    degree_le_of_natDegree_le (by have := (natDegree_finitePart c (e ⊔ e')).trans_le room; omega)
  have rest : finitePart c (e ⊔ e') ∣ r - u * q * finitePart c e := dvd_modByMonic_sub ..
  refine Submodule.mem_sup.2 ⟨_, mem ((dvd_sub_left (dvd_mul_left ..)).1 ((finitePart_dvd le_sup_left).trans rest)) short,
    _, mem (p := ρ • p - r) ?_ ((degree_sub_le ..).trans_lt (max_lt ((degree_smul_le ..).trans_lt (ends.1 ▸ lt))
      (short.trans_le (Nat.cast_le.2 (by omega))))), by simp⟩
  convert (dvd_mul_left _ (v * q)).sub ((finitePart_dvd le_sup_right).trans rest) using 1
  rw [smul_eq_C_mul, ← eq, hq, split e e', split e' e, inf_comm]
  ring

theorem mem_reduce_of_near {z z' : 𝓞 F} {k k' j d : ℕ} (le : k + j ≤ k') (near : (z - z') ^ (j + 1) ∈ 𝔭.asIdeal ^ d) :
    points (vanishing N z' k') ≤ reduce 𝔭 d (vanishing N z k) := fun x hx => by
  have iff {p : (𝓞 F)[X]} (hp : p.degree < (N + 1 : ℕ)) (z : 𝓞 F) (k) : toFn _ p ∈ points (vanishing N z k) ↔ (X - C z) ^ k ∣ p := by
    have := toFn_mem_points (c := fun _ : Unit => .some z) (e := fun _ => k) (Function.injective_of_subsingleton _) hp
    simpa [finitePart, atInfinity, equation, hp, -Nat.cast_add] using this
  obtain ⟨p, hp, rfl⟩ := exists_toFn x
  obtain ⟨u, v, eq⟩ : ∃ u v, u * (X - C z) ^ k + v * C (z - z') ^ (j + 1) = p := by
    refine Ideal.mem_span_pair.1 (Ideal.mem_of_dvd _ ((iff hp ..).1 hx) ?_)
    rw [show X - C z' = X - C z + C (z - z') by simp]
    exact Ideal.add_pow_mem_of_pow_mem_of_le _ (m := k) (n := j + 1) (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)) (by omega)
  refine Submodule.mem_sup.2 ⟨_, (iff (p := p - p %ₘ (X - C z) ^ k) ((degree_sub_le ..).trans_lt
    (max_lt hp (degree_modByMonic_le_left.trans_lt hp))) ..).2 (dvd_sub_comm.1 (dvd_modByMonic_sub ..)), toFn _ (p %ₘ (X - C z) ^ k), ?_, by simp⟩
  rw [← eq, add_modByMonic, mul_self_modByMonic ((monic_X_sub_C z).pow k), zero_add, ← C_pow, mul_comm, ← smul_eq_C_mul, smul_modByMonic, map_smul]
  exact Submodule.smul_mem_smul near trivial

end FontaineMazurTheory.Format.Orders
