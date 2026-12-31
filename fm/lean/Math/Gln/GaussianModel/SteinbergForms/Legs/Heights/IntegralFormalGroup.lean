import Gln.GaussianModel.SteinbergForms.Legs.Heights.DifferentialOperators
import Gln.GaussianModel.SteinbergForms.Legs.Heights.ReductionsAtInfinity
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.Main
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.Main

noncomputable section
namespace SteinbergForms.Legs.Heights
open Abelian MvPowerSeries Finsupp Filter
open scoped Classical

section
variable {σ ι k : Type} [Fintype ι] [Field k] {O O' : Subring k} {f g : MvPowerSeries σ k}

theorem series_mono (l : O ≤ O') (m : f ∈ series σ O) : f ∈ series σ O' := fun d => l (m d)
theorem mem_series_iff : f ∈ series σ O ↔ ∃ g : MvPowerSeries σ O, g.map O.subtype = f := ⟨fun h => ⟨fun d => ⟨_, h d⟩, rfl⟩, fun ⟨g, e⟩ d => e ▸ (g d).2⟩

theorem inv_mem_series (m : f ∈ series σ O) (i : (constantCoeff f)⁻¹ ∈ O) : f⁻¹ ∈ series σ O := by
  by_cases z : constantCoeff f = 0
  · rw [MvPowerSeries.inv_eq_zero.2 z]; exact zero_mem _
  obtain ⟨g, rfl⟩ := mem_series_iff.1 m
  obtain ⟨h, e⟩ := ((isUnit_iff_constantCoeff (φ := g)).2 (.of_mul_eq_one ⟨_, i⟩ (Subtype.ext (mul_inv_cancel₀ z)))).exists_left_inv
  exact mem_series_iff.2 ⟨h, by rw [MvPowerSeries.eq_inv_iff_mul_eq_one z, ← map_mul, e, map_one]⟩

theorem coeff_diagonal (c : ι → k) (f d) : coeff d ((Germ.ofMatrix (.diagonal c)).pull f) = (∏ i, c i ^ d i) * coeff d f := by
  rw [← prod_pow, ← coeff_rescale, rescale_eq_subst, Germ.pull_eq]; congr 2; ext1; simp [Germ.ofMatrix_apply, Matrix.diagonal_apply]

def dilate (q : k) : Germ ι ι k := .ofMatrix (.diagonal fun _ => q)

@[simp] theorem dilate_apply (q : k) (i : ι) : dilate q i = q • X i := by simp [dilate, Germ.ofMatrix_apply, Matrix.diagonal_apply]

theorem coeff_dilate (q : k) (f) (d : ι →₀ ℕ) : coeff d ((dilate q).pull f) = q ^ d.degree * coeff d f := by
  rw [dilate, coeff_diagonal, Finset.prod_pow_eq_pow_sum, degree_eq_sum]

theorem ofMatrix_smul (q : k) (P : Matrix σ ι k) : Germ.ofMatrix (q • P) = (Germ.ofMatrix P).comp (dilate q) := by
  rw [dilate, Germ.ofMatrix_comp, Matrix.smul_eq_mul_diagonal]
end

variable {V σ ι J : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Finite J] {A : Torus V ι} {K : Finset Qbar}

theorem _root_.SteinbergForms.Abelian.OverNumberField.eventually_series {f : MvPowerSeries σ Qbar} (h : OverNumberField f) :
    ∀ᶠ K in atTop, f ∈ series σ (fld K).toSubring := h.elim fun K h => (eventually_ge_atTop K).mono fun _ l d => fld_mono l (h d)

def divisible : Filter ℕ := ⨅ N : ℕ+, 𝓟 {q | 0 < q ∧ N.1 ∣ q}

instance : divisible.NeBot := iInf_neBot_of_directed' (fun a b => ⟨a * b, principal_mono.2 fun _ h => ⟨h.1, dvd_of_mul_right_dvd h.2⟩,
  principal_mono.2 fun _ h => ⟨h.1, dvd_of_mul_left_dvd h.2⟩⟩) fun N => principal_neBot_iff.2 ⟨N, N.2, dvd_rfl⟩

theorem eventually_dvd {N : ℕ} (h : 0 < N) : ∀ᶠ q in divisible, 0 < q ∧ N ∣ q := mem_iInf_of_mem ⟨N, h⟩ (mem_principal_self _)

theorem eventually_isIntegral (x : Qbar) : ∀ᶠ q : ℕ in divisible, IsIntegral ℤ (q * x) := by
  obtain ⟨N, p, h⟩ := exists_den fun _ : Unit => x
  filter_upwards [eventually_dvd p]
  rintro _ ⟨-, c, rfl⟩
  convert (h ()).nsmul c using 1; push_cast; ring

theorem _root_.SteinbergForms.Abelian.Eisenstein.eventually_integral {f : MvPowerSeries σ Qbar} (h : Eisenstein f) :
    ∀ᶠ q : ℕ in divisible, ∀ (d : σ →₀ ℕ) (n : ℕ), 0 < n → d.degree ≤ n + 1 → IsIntegral ℤ (q ^ n * coeff d f) := by
  obtain ⟨N, p, h⟩ := h.integral
  filter_upwards [eventually_dvd (pow_pos p 3)]
  rintro _ ⟨-, c, rfl⟩ d n a b
  obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le (show d.degree + 1 ≤ 3 * n by omega)
  convert (h d).nsmul (N ^ j * c ^ n) using 1; push_cast; rw [mul_pow, ← pow_mul, e]; ring

theorem exists_formal' (t : A.Coords) {P : Matrix ι ι Qbar} (inj : P.mulVec.Injective) {u : J → MvPowerSeries ι Qbar} (h : ∀ j, Eisenstein (t.log.pull (u j))) :
    ∃ (K : Finset Qbar) (G : Formal ι (fieldIntegers K)) (Q : ℕ), (Q : Qbar) ≠ 0 ∧ (∀ i j, ((Q : Qbar) • P) i j ∈ fld K) ∧
      ∀ (N : ℕ) j, IsIntegral ℤ (N * constantCoeff (u j)) → (N : Qbar) • (Germ.ofMatrix ((Q : Qbar) • P)).pull (u j) ∈ G.ring := by
  obtain ⟨q, ⟨q0, -⟩, add, int⟩ := ((eventually_dvd one_pos).and ((eventually_all.2 fun i => (t.add i).eventually_integral).and
    (eventually_all.2 fun j => (h j).eventually_integral))).exists
  obtain ⟨Q, ⟨Q0, -⟩, jac⟩ := ((eventually_dvd one_pos).and
    (eventually_all.2 fun i => eventually_all.2 fun j => eventually_isIntegral ((q : Qbar)⁻¹ * (jacobian t.exp * P) i j))).exists
  obtain ⟨K, a, b, c⟩ := ((eventually_all.2 fun i => (t.add i).field.eventually_series).and ((eventually_all.2 fun j => (h j).field.eventually_series).and
    (eventually_all.2 fun i => eventually_all.2 fun j => (eventually_mem (P i j)).and (eventually_mem ((jacobian t.exp * P) i j))))).exists
  have q0 : (q : Qbar) ≠ 0 := mod_cast q0.ne'
  have Q0 : (Q : Qbar) ≠ 0 := mod_cast Q0.ne'
  set R := (Q : Qbar) • P with hR
  have unit : IsUnit R.det := by simpa [R, Q0, Matrix.isUnit_iff_isUnit_det] using Matrix.mulVec_injective_iff_isUnit.1 inj
  have r : (Germ.ofMatrix R).comp (.ofMatrix R⁻¹) = .id := by rw [Germ.ofMatrix_comp, R.mul_nonsing_inv unit, Germ.ofMatrix_one]
  have s {x y : Qbar} (e : x * y = 1) : (dilate x).comp (dilate y) = (.id : Germ ι ι Qbar) := by ext1; simp [smul_smul, e]
  have lin (i s) : jacobian t.law.add i s = (1 : Matrix ι ι Qbar) i (s.elim id id) := by
    have e : jacobian t.log * jacobian t.law.add = (jacobian t.log).submatrix id (Sum.elim id id) := by
      ext j s
      rw [← Germ.jacobian_comp, Germ.jacobian_apply, Germ.comp_apply, t.log_add, map_add, coeff_single_pull, coeff_single_pull]
      cases s <;> simp [Germ.jacobian_proj] <;> rfl
    have o : jacobian t.exp * jacobian t.log = 1 := by rw [← Germ.jacobian_comp, t.exp_log, Germ.jacobian_id]
    rw [← Matrix.one_mul (jacobian t.law.add), ← o, Matrix.mul_assoc, e]; rfl
  refine ⟨K, ⟨(Germ.ofMatrix R⁻¹).comp (t.log.comp (dilate q)), (dilate (q : Qbar)⁻¹).comp (t.exp.comp (.ofMatrix R)), ?_, ?_,
    (dilate (q : Qbar)⁻¹).comp (t.law.add.comp (dilate q)), fun i d => ?_, fun i => ?_, fun i j => ?_⟩, Q, Q0, fun i j => mul_mem (natCast_mem ..) (c i j).1, ?_⟩
  · rw [Germ.comp_assoc, Germ.comp_assoc, ← Germ.comp_assoc (dilate _), s (mul_inv_cancel₀ q0), Germ.id_comp, ← t.log.comp_assoc, t.log_exp, Germ.id_comp,
      Germ.ofMatrix_comp, R.nonsing_inv_mul unit, Germ.ofMatrix_one]
  · rw [Germ.comp_assoc, Germ.comp_assoc, ← Germ.comp_assoc (.ofMatrix R), r, Germ.id_comp, ← t.exp.comp_assoc, t.exp_log, Germ.id_comp, s (inv_mul_cancel₀ q0)]
  · simp only [Germ.comp_apply, dilate_apply, map_smul, Germ.pull_X, coeff_dilate, smul_eq_mul]
    refine mem_fieldIntegers.2 ⟨mul_mem (inv_mem (natCast_mem ..)) (mul_mem (pow_mem (natCast_mem ..) _) (a i d)), ?_⟩
    obtain l | l := lt_or_ge d.degree 2
    · obtain rfl | ⟨s, rfl⟩ := degree_lt_two l
      · simpa using isIntegral_zero
      rw [← Germ.jacobian_apply, lin, degree_single, pow_one, inv_mul_cancel_left₀ q0, Matrix.one_apply]; split_ifs; exacts [isIntegral_one, isIntegral_zero]
    obtain ⟨n, e⟩ := Nat.exists_eq_add_of_le' l
    rw [e, pow_succ', mul_assoc, inv_mul_cancel_left₀ q0]; exact add i d _ n.succ_pos e.le
  · have e (p : ι → ι ⊕ ι) : (dilate (q : Qbar)).comp (.proj p) = (Germ.proj p).comp (dilate (q : Qbar)) := by ext1; simp
    simp only [Germ.ofMatrix_comp_apply, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add]
    refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
    simp only [Germ.comp_apply, ← Germ.comp_pull, e]
    rw [← Germ.comp_assoc, s (mul_inv_cancel₀ q0)]; simp [Germ.comp_pull, t.log_add]
  · rw [Germ.jacobian_comp, Germ.jacobian_comp, dilate, Germ.jacobian_ofMatrix, Germ.jacobian_ofMatrix, Matrix.diagonal_mul, hR, Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul, mul_left_comm]
    exact mem_fieldIntegers.2 ⟨mul_mem (natCast_mem ..) (mul_mem (inv_mem (natCast_mem ..)) (c i j).2), jac i j⟩
  intro N j n
  rw [Formal.mem_ring, map_smul, ← Germ.comp_pull, ← Germ.comp_assoc, r, Germ.id_comp, Germ.comp_pull]
  intro d
  rw [coeff_smul, coeff_dilate]
  refine mem_fieldIntegers.2 ⟨mul_mem (natCast_mem ..) (mul_mem (pow_mem (natCast_mem ..) _) (b j d)), ?_⟩
  obtain rfl | z := eq_or_ne d 0
  · simpa using n
  exact nsmul_eq_mul N (_ : Qbar) ▸ (int j d _ (Nat.pos_of_ne_zero (by simpa [degree_eq_zero_iff])) (Nat.le_succ _)).nsmul N

theorem exists_formal (t : A.Coords) {P : Matrix ι ι Qbar} (inj : P.mulVec.Injective) {u : J → MvPowerSeries ι Qbar} (h : ∀ j, Eisenstein (t.log.pull (u j))) :
    ∃ (K : Finset Qbar) (G : Formal ι (fieldIntegers K)) (Q : ℕ), (Q : Qbar) ≠ 0 ∧ (∀ i j, ((Q : Qbar) • P) i j ∈ fld K) ∧
      ∀ᶠ N : ℕ in divisible, ∀ j, (N : Qbar) • (Germ.ofMatrix ((Q : Qbar) • P)).pull (u j) ∈ G.ring :=
  let ⟨K, G, Q, a, b, c⟩ := exists_formal' t inj h
  ⟨K, G, Q, a, b, eventually_all.2 fun j => (eventually_isIntegral _).mono (c · j)⟩

abbrev large : Filter QPlace := comap QPlace.p atTop

theorem large_iff {Q : QPlace → Prop} : (∀ᶠ P in large, Q P) ↔ ∃ N, ∀ P : QPlace, N < P.p → Q P := by simpa using (atTop_basis_Ioi.comap QPlace.p).eventually_iff

theorem eventually_v_le (x : Qbar) : ∀ᶠ P in large, P.v x ≤ 1 := (large_iff.2 (QPlace.eventually_mem_ring x)).mono fun _ h => h.1

theorem eventually_v_eq {x : Qbar} (n : x ≠ 0) : ∀ᶠ P in large, P.v x = 1 := by
  filter_upwards [eventually_v_le x, eventually_v_le x⁻¹] with P a b
  exact a.antisymm ((P.v.one_le_val_iff n).2 b)

variable {Λ : Submodule ℤ V} [Λ.IsLattice ℚ] {H : Matrix ι ι ℂ} {F E : V → MvPowerSeries ι Qbar}

variable (Λ) in
theorem exists_nsmul_mem (a : V) : ∃ k : ℕ, 0 < k ∧ k • a ∈ Λ := by
  obtain ⟨k, h⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ (Λ : Set V) a (by simp [Submodule.IsLattice.span_eq_top])
  rw [Submodule.span_eq] at h
  exact ⟨k.1.natAbs, by simp, by rw [← natCast_zsmul, ← Int.sign_mul_self_eq_natAbs, mul_smul]; exact Λ.smul_mem _ h⟩

variable (Λ) in
theorem eventually_tame (a : V) : ∀ᶠ P in large, Λ.mkQ a ∈ tame Λ P.p :=
  let ⟨k, p, h⟩ := exists_nsmul_mem Λ a
  large_iff.2 ⟨k, fun P l => ⟨k, (Nat.coprime_of_lt_prime p.ne' l P.prime).symm, by rwa [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]⟩⟩

variable [A.Algebraic] (h : A.Ample Λ H) (m : E ∈ A.Θ Λ H)
include h m

theorem eventually_trivial {a} (n : constantCoeff (E a) ≠ 0) : ∀ᶠ P in large, ∀ X : Abelian.Model A Λ P,
    ∃ u ∈ series ι P.v.integer, X.log.pull (E a)⁻¹ = u * X.triv H a := by
  obtain ⟨N, p, i⟩ := h.exists_denominator m
  filter_upwards [eventually_v_eq n, eventually_v_eq (x := N) (mod_cast p.ne'), eventually_tame Λ a] with P x y t X
  obtain ⟨u, e⟩ := X.triv_unit H a
  have o : P.v (constantCoeff (X.triv H a * X.log.pull (E a))) = 1 := by simp [e, x, P.isUnit_iff.1 u.isUnit]
  refine ⟨_, inv_mem_series (X.v_coeff_le h m (c := 1) (fun b _ => by simpa [y] using P.v_le_of_isIntegral (i b)) t)
    (by rw [Valuation.mem_integer_iff, map_inv₀, o, inv_one]), left_inv_eq_right_inv (a := X.log.pull (E a)) ?_ ?_⟩
  · rw [← map_mul, MvPowerSeries.inv_mul_cancel _ n, map_one]
  rw [mul_comm, mul_assoc, MvPowerSeries.inv_mul_cancel _ fun z => by simp only [z] at o; simp at o]

theorem eventually_generate (b : Module.Basis J Qbar (A.Θ Λ H)) (n : constantCoeff (E 0) ≠ 0) : ∀ᶠ P in large, ∀ (X : Abelian.Model A Λ P) (x : Germ σ ι Qbar),
    (∀ j, x.pull ((b j).1 0 * (E 0)⁻¹) ∈ series σ P.v.integer) → ∀ f, X.log.pull f ∈ series ι P.v.integer → x.pull f ∈ series σ P.v.integer := by
  have := Fintype.ofFinite J
  filter_upwards [eventually_trivial h m n, large_iff.2 (Model.eventually_basis h b), eventually_v_eq n] with P triv basis o X x k f i
  obtain ⟨u, mu, e⟩ := triv X
  obtain ⟨c, rel⟩ := basis X
  choose g mem z lin using X.exists_coords h 0
  let y (i) := ∑ j, (c.repr ⟨g i, mem i⟩ j).1 • ((b j).1 0 * (E 0)⁻¹)
  have key (i) : X.log.pull (y i) = u * (g i 0).map P.ring.subtype := by
    have := congr(($(c.sum_repr ⟨g i, mem i⟩).1 0).map P.ring.subtype)
    simp only [Submodule.coe_sum, Finset.sum_apply, map_sum] at this
    rw [← this, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have r : ((c j).1 0).map P.ring.subtype = _ := rel j 0 (zero_mem _)
    rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_C_mul, smul_eq_C_mul]; simp only [map_mul, Germ.pull_C, map_C, r, e, Subring.subtype_apply]; ring
  let Y : Germ ι ι Qbar := ⟨y, fun i => by simpa [z] using congr(constantCoeff $(key i))⟩
  have int (i) : X.log.pull (y i) ∈ series ι P.v.integer := key i ▸ mul_mem mu fun d => P.v_le _
  choose U eU using fun i => mem_series_iff.1 (int i)
  let U' : Germ ι ι P.v.integer := ⟨U, fun i => by simpa [key, z] using congr(constantCoeff $(eU i))⟩
  have eU' : U'.map P.v.integer.subtype = Y.comp X.log := Germ.ext eU
  have jac : jacobian U' = .diagonal fun _ => ⟨constantCoeff u, mu 0⟩ := by
    ext i j
    change coeff (single j 1) ((U i).map P.v.integer.subtype) = _
    rw [eU, key, coeff_mul, antidiagonal_single]
    by_cases s : i = j <;> simp [Finset.Nat.antidiagonal_succ, z, lin, s]
  obtain ⟨Z, -, inv⟩ := Germ.exists_inverse (z := U') (by
    obtain ⟨t, s⟩ := X.triv_unit H 0
    rw [jac, Matrix.isUnit_diagonal, Pi.isUnit_iff]
    refine fun _ => (Valuation.integer.integers P.v).isUnit_of_one' (?_ : P.v (constantCoeff u) = 1)
    simpa [o, s, P.isUnit_iff.1 t.isUnit] using congr(P.v (constantCoeff $e.symm)))
  have : (Z.map P.v.integer.subtype).comp Y = X.log.inv := by
    rw [← Y.comp_id, ← Germ.comp_inv X.isUnit_jacobian, ← Y.comp_assoc, ← eU', ← Germ.comp_assoc, ← Germ.map_comp, inv]; simp
  rw [← Germ.id_pull f, ← Germ.comp_inv X.isUnit_jacobian, ← this, Germ.comp_pull, Germ.comp_pull, ← Germ.comp_pull]
  refine pull_mem (fun i => ?_) (pull_mem (fun i => mem_series_iff.2 ⟨_, rfl⟩) i)
  change x.pull (∑ j, _) ∈ _
  simp only [map_sum, map_smul]
  exact sum_mem fun j _ => Subalgebra.smul_mem _ (k j) (⟨_, P.v_le _⟩ : P.v.integer)

end SteinbergForms.Legs.Heights
