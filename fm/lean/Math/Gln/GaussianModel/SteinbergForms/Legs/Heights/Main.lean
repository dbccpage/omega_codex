import Gln.GaussianModel.SteinbergForms.Legs.Heights.Defs
import Gln.GaussianModel.SteinbergForms.Legs.Heights.DividedPowerOperators
import Gln.GaussianModel.SteinbergForms.Legs.Heights.IntegralFormalGroup
import Gln.GaussianModel.SteinbergForms.Legs.Heights.InfinitePlaces

noncomputable section
namespace SteinbergForms.Legs
open Abelian MvPowerSeries Finsupp Filter
open scoped Pointwise ComplexOrder

variable {V ι α J : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Finite α] [Finite J]

namespace Heights

theorem Formal.log_mem {K : Subfield Qbar} (G : Formal ι K.toSubring) (i) : G.log i ∈ series ι K.toSubring := by
  classical
  have h (d) : ∀ f ∈ G.ring, coeff d f ∈ K := by
    induction d using exponent_induction with
    | zero => exact fun _ => constantCoeff_mem
    | step d i h => intro f m; simpa [coeff_pderiv, Nat.cast_add_one_ne_zero] using div_mem (h _ (der_mem i m)) (natCast_mem K (d i + 1))
  let x : Germ ι ι K := ⟨fun i d => ⟨_, h d _ (exp_mem i)⟩, fun i => Subtype.ext (G.exp.const i)⟩
  have e : x.map K.subtype = G.exp := rfl
  obtain ⟨y, k, -⟩ := Germ.exists_inverse (z := x) (by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← map_ne_zero K.subtype, RingHom.map_det]
    exact (Matrix.isUnit_det_of_right_inverse (A := jacobian G.exp) (by rw [← Germ.jacobian_comp _ G.log, G.exp_log, Germ.jacobian_id])).ne_zero)
  have : y.map K.subtype = G.log := by rw [← (y.map _).id_comp, ← G.log_exp, Germ.comp_assoc, ← e, ← Germ.map_comp, k]; simp
  exact this ▸ fun d => (y i d).2

theorem exists_reduced : ∃ C ≥ (1 : ℝ), ∀ K (G : Formal ι (fieldIntegers K)), ∃ D ≥ 1, ∀ (w : ι → ℝ) (β : ι → Qbar), (∀ i, 0 < w i) → (∀ i, β i ≠ 0) →
    (∀ i, β i ∈ fieldIntegers K) → (∀ p : ℕ, p.Prime → ∀ i l, p * w i ≤ w l → β i ^ p * G.hasse p i l / p ∈ fieldIntegers K) →
    ∀ u ∈ series ι (fld K).toSubring, constantCoeff u ≠ 0 → ∀ d : ι →₀ ℕ, ∃ T ∈ G.ops,
      (∃ c ≠ 0, ∀ f, Deep w (Finsupp.weight w d) f → constantCoeff (T (u * f)) = c * coeff d f) ∧ ∀ (e : Qbar →+* ℂ) j,
        ‖e (constantCoeff (T (u * monomial j 1)))‖ ≤ D * (C ^ j.degree * ‖e ((∏ i, β i ^ j i) * constantCoeff u)‖) := by
  obtain ⟨C, c, h⟩ := exists_operator (ι := ι) (k := Qbar)
  refine ⟨C, c, fun K G => ?_⟩
  obtain ⟨D, one, near⟩ := exists_near_int K
  refine ⟨D, one, fun w β pos β0 int hasse u rat u0 d => ?_⟩
  choose r r0 le T mem lead using h _ G w β int hasse
  obtain ⟨c, ec⟩ : ∃ c : (ι →₀ ℕ) → Qbar, ∀ j, c j = r j * ((∏ i, β i ^ j i) * constantCoeff u) := ⟨_, fun _ => rfl⟩
  have c0 (j) : c j ≠ 0 := by simp [ec, (r0 j).ne', Finset.prod_eq_zero_iff, β0, u0]
  have key {j f} (v : Deep w (Finsupp.weight w j) f) : constantCoeff (T j (u * f)) = c j * coeff j f := by rw [lead j _ (v.mul pos u), v.coeff_mul pos, ec]; ring
  obtain ⟨ev, ee⟩ : ∃ ev : (ι →₀ ℕ) → Module.End Qbar (MvPowerSeries ι Qbar) →ₗ[Qbar] Qbar, ∀ j U, ev j U = constantCoeff (U (u * monomial j 1)) / c j :=
    ⟨fun j => (c j)⁻¹ • coeff 0 ∘ₗ .applyₗ (u * monomial j 1), fun _ _ => inv_mul_eq_div ..⟩
  have rat (U) (m : U ∈ G.ops) (j) : ev j U ∈ fld K := by
    rw [ee, ec]
    exact div_mem (Formal.constantCoeff_mem (m (fld K).toSubring inf_le_left _ (pull_mem (Formal.log_mem _) (mul_mem rat (monomial_mem j (one_mem _))))))
      (mul_mem (natCast_mem ..) (mul_mem (prod_mem fun i _ => pow_mem (int i).1 _) (rat 0)))
  have self (j) : ev j (T j) = 1 := by simp [ee, key (deep_monomial le_rfl 1), c0]
  have zero (j l) (n : l ≠ j) (k : Finsupp.weight w j ≤ Finsupp.weight w l) : ev l (T j) = 0 := by simp [ee, key (deep_monomial k 1), coeff_monomial_ne n.symm]
  obtain ⟨U, ⟨m, z⟩, b⟩ := exists_reduce (B := fun x => ∀ e : Qbar →+* ℂ, ‖e x‖ ≤ D) near
    (G.ops.toSubmodule ⊓ ⨅ (f) (_ : Deep w (Finsupp.weight w d) f), (LinearMap.ker (coeff 0 ∘ₗ .applyₗ (u * f))).restrictScalars _) ev (fun U m => rat U m.1)
    (Finsupp.weight w) {j ∈ (finite_weight pos (Finsupp.weight w d)).toFinset | Finsupp.weight w j < Finsupp.weight w d} (fun j m =>
      have l := (Finset.mem_filter.1 m).2
      ⟨T j, ⟨mem j, by simp only [SetLike.mem_coe, Submodule.mem_iInf]; intro f v; simp [key (v.mono l.le), v j l]⟩, self j, zero j⟩) (rat _ (mem d))
  have z {f} (v : Deep w (Finsupp.weight w d) f) : constantCoeff (U (u * f)) = 0 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 z f) v
  refine ⟨T d - U, G.ops.sub_mem (mem d) m, ⟨_, c0 d, fun f v => by simp [key v, z v]⟩, fun e j => ?_⟩
  have : ‖e (ev j (T d - U))‖ ≤ D := by
    obtain l | l := lt_or_ge (Finsupp.weight w j) (Finsupp.weight w d)
    · exact b j (by simp [l, l.le]) e
    rw [map_sub, ee j U, z (deep_monomial l 1)]
    obtain rfl | n := eq_or_ne j d
    · simpa [self]
    · simpa [zero d j n l] using zero_le_one.trans one
  rw [← div_mul_cancel₀ (constantCoeff _) (c0 j), ← ee, ec, map_mul, map_mul, norm_mul, norm_mul]
  gcongr; simpa using le j

theorem exists_expansion {w : ι → ℝ} (pos : ∀ i, 0 < w i) {μ : MvPowerSeries ι Qbar →ₗ[Qbar] Qbar} {ν} (h : ∀ f, Deep w ν f → μ f = 0) :
    ∃ S : Finset (ι →₀ ℕ), ∀ f, μ f = ∑ d ∈ S, coeff d f * μ (monomial d 1) := by
  classical
  refine ⟨(finite_weight pos ν).toFinset, fun f => ?_⟩
  have := h (f - ∑ d ∈ (finite_weight pos ν).toFinset, coeff d f • monomial d 1) fun d l => by simp [coeff_monomial, l.le]
  simpa only [map_sub, map_sum, map_smul, sub_eq_zero, smul_eq_mul] using this

variable {A : Torus V ι} {Λ : Submodule ℤ V} [Λ.IsLattice ℚ] {H : Matrix ι ι ℂ} {F E : V → MvPowerSeries ι Qbar}

theorem isLattice_inf_comap (u : V →ₗ[ℚ] V) : (Λ ⊓ Λ.comap (u.restrictScalars ℤ)).IsLattice ℚ := by
  refine ⟨Submodule.FG.of_le (Submodule.IsLattice.fg (A := ℚ) (M := Λ)) inf_le_left, Submodule.eq_top_iff'.2 fun a => ?_⟩
  obtain ⟨k, p, x⟩ := exists_nsmul_mem Λ a
  obtain ⟨l, q, y⟩ := exists_nsmul_mem Λ (u (k • a))
  rw [← Submodule.smul_mem_iff _ (show ((l * k : ℕ) : ℚ) ≠ 0 by positivity), Nat.cast_smul_eq_nsmul, mul_smul]
  exact Submodule.subset_span ⟨nsmul_mem x l, by simpa using y⟩

theorem eisenstein_pull (t : A.Coords) (φ : A.Hom A) (h : A.Ample Λ H) (f : F ∈ A.Θ Λ H) (e : E ∈ A.Θ Λ H) (n : constantCoeff (E 0) ≠ 0) :
    Eisenstein (t.log.pull ((Germ.ofMatrix φ.mat).pull (F 0 * (E 0)⁻¹))) := by
  have := isLattice_inf_comap (Λ := Λ) φ.map
  have m {G} (g : G ∈ A.Θ Λ H) : φ.pull G * E ∈ A.Θ (Λ ⊓ Λ.comap (φ.map.restrictScalars ℤ)) (φ.cls H + H) :=
    Torus.mul_mem_Θ (φ.pull_mem_Θ (Λ := Λ ⊓ Λ.comap (φ.map.restrictScalars ℤ)) (L := Λ) (fun _ m => m.2) g) (Torus.Θ_mono inf_le_left e)
  have z : constantCoeff ((φ.pull E * E) 0) ≠ 0 := by simpa [φ.pull_apply]
  convert t.ratio ⟨.posSemidef_add (h.posDef.posSemidef.conjTranspose_mul_mul_same _) h.posDef, fun a x b y => ?_⟩ _ (m f) _ (m e) 0 z using 2
  · rw [MvPowerSeries.eq_mul_inv_iff_mul_eq z]
    simp only [Pi.mul_apply, φ.pull_apply, map_zero]
    rw [← mul_assoc, ← map_mul, mul_assoc, MvPowerSeries.inv_mul_cancel _ n, mul_one]
  obtain ⟨k, p⟩ := h.divisible a x.1 b y.1
  obtain ⟨l, q⟩ := h.divisible (φ.map a) x.2 (φ.map b) y.2
  refine ⟨l + k, ?_⟩
  rw [Int.cast_add, mul_add, ← p, ← q, ← φ.form_cls]; simp [Torus.form, herm, Matrix.add_mulVec, Torus.Hom.cls]

variable [A.Algebraic] [DecidableEq ι]

theorem exists_hasse (h : A.Ample Λ H) (m : E ∈ A.Θ Λ H) (E0 : constantCoeff (E 0) ≠ 0) {P : Matrix ι ι Qbar} (inj : P.mulVec.Injective)
    {χ : J → ι → Qbar} (int : ∀ j i, IsIntegral ℤ (χ j i)) (hom : ∀ j, ∃ φ : A.Hom A, φ.mat * P = P * .diagonal (χ j))
    {F : α → V → MvPowerSeries ι Qbar} (mem : ∀ j, F j ∈ A.Θ Λ H) {a : α → V} (ne : ∀ j, constantCoeff (E (a j)) ≠ 0) :
    ∃ (K : Finset Qbar) (G : Formal ι (fieldIntegers K)) (Q N : ℕ), (Q : Qbar) ≠ 0 ∧ (N : Qbar) ≠ 0 ∧ (∀ i j, ((Q : Qbar) • P) i j ∈ fld K) ∧
      (∀ j, (N : Qbar) • (Germ.ofMatrix ((Q : Qbar) • P)).pull (F j (a j) * (E (a j))⁻¹) ∈ G.ring) ∧ ∀ p : ℕ, p.Prime → ∀ i l,
        N * Q * G.hasse p i l ∈ fieldIntegers K ∧ ∀ j, IsIntegral ℤ ((χ j i ^ p - χ j l) * (N * Q * G.hasse p i l / p)) := by
  obtain rfl : ‹DecidableEq ι› = Classical.decEq ι := Subsingleton.elim ..
  classical
  obtain ⟨t, -⟩ := A.exists_coords 0
  choose φ diag using hom
  choose Z z const lin using fun l => h.Θ_exists_jet 0 fun j => P⁻¹ l j * constantCoeff (E 0)
  obtain ⟨K, G, Q, Q0, rat, k⟩ := exists_formal t inj (J := α ⊕ ι ⊕ J × ι) (u := Sum.elim _ (Sum.elim _ _)) (Sum.forall.2
    ⟨fun j => t.ratio h _ (mem j) E m _ (ne j), Sum.forall.2 ⟨fun l => t.ratio h _ (z l) E m 0 E0, fun j => eisenstein_pull t (φ j.1) h (z j.2) m E0⟩⟩)
  obtain ⟨N, ⟨N0, -⟩, k⟩ := ((eventually_dvd one_pos).and k).exists
  refine ⟨K, G, Q, N, Q0, mod_cast N0.ne', rat, fun j => k (.inl j), fun p prime i l => ?_⟩
  obtain ⟨f, e⟩ : ∃ f, f = (N : Qbar) • (Germ.ofMatrix ((Q : Qbar) • P)).pull (Z l 0 * (E 0)⁻¹) := ⟨_, rfl⟩
  have c (s) : coeff (single s 1) f = N * Q * (1 : Matrix ι ι Qbar) l s := by
    rw [e, coeff_smul, coeff_single_pull, ← P.nonsing_inv_mul (P.isUnit_iff_isUnit_det.1 (Matrix.mulVec_injective_iff_isUnit.1 inj)),
      Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [coeff_mul, Finset.Nat.antidiagonal_succ, const, lin]; field_simp
  have mf : f ∈ G.ring := e ▸ k (.inr (.inl l))
  have one := G.hasse_mem prime mf i
  have p0 : (p : Qbar) ≠ 0 := mod_cast prime.ne_zero
  refine ⟨?_, fun j => ?_⟩
  · convert sub_mem (G.factorial_mem mf i p) (mul_mem one (natCast_mem _ p)) using 1; simp [p0, c, Matrix.one_apply]; ring
  have two := G.hasse_mem prime (f := (Germ.ofMatrix (.diagonal (χ j))).pull f) (by
    rw [e, map_smul, ← Germ.comp_pull, Germ.ofMatrix_comp, Matrix.smul_mul, ← diag, ← Matrix.mul_smul, ← Germ.ofMatrix_comp, Germ.comp_pull]
    exact k (.inr (.inr (j, l)))) i
  convert (mem_fieldIntegers.1 two).2.sub ((int j i).pow p |>.mul one.2) using 1
  simp [coeff_diagonal, c, Matrix.one_apply, single_apply]; ring

end Heights

namespace Problem
open Heights

omit [Finite α] in
theorem vanishes_iff {x : Problem V ι α} {ν f} : x.Vanishes ν f ↔ Deep x.weight ν ((Germ.ofMatrix x.frame).pull f) := by rw [Germ.pull_eq]; rfl

omit [Finite α] in
theorem exists_generators (x : Problem V ι α) : ∃ (r : ℕ) (b : Module.Basis (Fin r) Qbar (x.A.Θ x.Λ x.H)), x.Generators (.range fun j => (b j).1) := by
  obtain ⟨r, b, -⟩ := Torus.exists_basis_Θ x.ample.posDef x.ample.even
  choose N p i using fun j => x.ample.exists_denominator (b j).2
  let c := b.isUnitSMul (w := fun j => (N j : Qbar)) fun j => by simpa using (p j).ne'
  refine ⟨r, c, Set.finite_range _, ?_, Set.forall_mem_range.2 fun j a => by simpa [c, Module.Basis.isUnitSMul_apply] using i j a⟩
  exact (Submodule.span_range_subtype_eq_top_iff _ fun j => (c j).2).1 c.span_eq

omit [Finite α] in
theorem eventually_isIntegralAt (x : Problem V ι α) (b : Module.Basis J Qbar (x.A.Θ x.Λ x.H)) {E} (m : E ∈ x.A.Θ x.Λ x.H) {a} (E0 : constantCoeff (E 0) ≠ 0)
    (ne : constantCoeff (E (x.site a)) ≠ 0) : ∀ᶠ P in large, ∀ (y : Germ ι ι Qbar) n (μ : MvPowerSeries ι Qbar →ₗ[Qbar] Qbar), 0 < n →
      (∀ j, y.pull ((b j).1 0 * (E 0)⁻¹) ∈ series ι P.v.integer) →
      (∀ f, y.pull ((E (x.site a))⁻¹ ^ n * f) ∈ series ι P.v.integer → μ f ∈ P.v.integer) → x.IsIntegralAt P n a μ := by
  obtain ⟨p₀, h⟩ := large_iff.1 ((eventually_generate (σ := ι) x.ample m b E0).and (eventually_trivial x.ample m ne))
  refine large_iff.2 ⟨p₀, fun P p y n μ n0 gen int K X f i => int f ?_⟩
  obtain ⟨generate, triv⟩ := h { P with K } p
  obtain ⟨v, mv, ev⟩ := triv X
  have pow : X.triv (n • x.H) = X.triv x.H ^ n := Nat.le_induction (by simp)
    (fun k p h => by rw [succ_nsmul, X.triv_add (x.ample.nsmul p) x.ample, h, pow_succ]) n n0
  refine generate X y gen _ ?_
  rw [map_mul, map_pow, ev, mul_pow, mul_assoc]; exact mul_mem (pow_mem mv n) (by rwa [pow, Pi.pow_apply] at i)

theorem norm_le_of_grows {w : ι → ℝ} (pos : ∀ i, 0 < w i) {μ : MvPowerSeries ι Qbar →ₗ[Qbar] Qbar} {ν} (h : ∀ f, Deep w ν f → μ f = 0) {e : Qbar →+* ℂ}
    {c D R : ℝ} (c0 : 0 ≤ c) (D0 : 0 ≤ D) (r : 1 ≤ R) {f : MvPowerSeries ι Qbar} (g : Grows c (f.map e)) (bound : ∀ j, ‖e (μ (monomial j 1))‖ ≤ D * R ^ j.degree) :
    ‖e (μ f)‖ ≤ D * (2 ^ Fintype.card ι * Real.exp (5 * c * R ^ 2)) := by
  obtain ⟨S, sum⟩ := exists_expansion pos h
  grw [← g.sum_le c0 r S, sum, map_sum, Finset.mul_sum]
  exact norm_sum_le_of_le _ fun j _ => by grw [map_mul, norm_mul, bound, mul_left_comm, coeff_map]

theorem pow_induction {M : Type} [Monoid M] {s : Set M} {Q : ℕ → M → Prop} (one : ∀ F ∈ s, Q 1 F) (mul : ∀ n F G, Q n F → Q 1 G → Q (n + 1) (F * G))
    {n} (p : 0 < n) : ∀ F ∈ s ^ n, Q n F :=
  Nat.le_induction (by simpa) (fun k _ h _ ⟨F, f, G, g, e⟩ => e ▸ mul k F G (h F f) (one G g)) n p

theorem exists_heightLe [DecidableEq ι] (x : Problem V ι α) {χ : J → ι → Qbar} (int : ∀ j i, IsIntegral ℤ (χ j i))
    (hom : ∀ j, ∃ φ : x.A.Hom x.A, φ.mat * x.frame = x.frame * .diagonal (χ j)) :
    ∃ C > 0, ∃ p₀, ∀ (weight : ι → ℝ) weight_pos order (β : Qbar) B, β ≠ 0 → IsIntegral ℤ β → 1 ≤ B → (∀ e : Qbar →+* ℂ, ‖e β‖ ≤ B) →
      (∀ p : ℕ, p.Prime → ∀ i l, p * weight i ≤ weight l → ∀ y : Qbar, IsIntegral ℤ (p * y) → (∀ j, IsIntegral ℤ ((χ j i ^ p - χ j l) * y)) →
        IsIntegral ℤ (β ^ p * y)) → HeightLe { x with weight, weight_pos, order } p₀ (C * B ^ 2) := by
  have := Fintype.ofFinite α
  obtain ⟨r, b, gen⟩ := x.exists_generators
  let site (a : Option α) := a.elim 0 x.site
  obtain ⟨E, m, ne⟩ := Torus.exists_Θ_unit x.ample.posDef x.ample.even (Set.finite_range site).toFinset
  have ne (a) : constantCoeff (E (site a)) ≠ 0 := ne _ (by simp)
  obtain ⟨K₀, G, Q, N, Q0, N0, rat, ring, hasse⟩ := exists_hasse x.ample m (ne none) x.injective int hom (fun j : Fin r × Option α => (b j.1).2) (ne ·.2)
  obtain ⟨p₀, large⟩ := large_iff.1 ((eventually_v_eq N0).and (eventually_all.2 fun a => x.eventually_isIntegralAt b m (ne none) (ne (some a))))
  obtain ⟨c, c1, grow, unit⟩ := ((eventually_ge_atTop 1).and ((eventually_all.2 fun j => eventually_all.2 fun a =>
    eventually_grows x.ample (b j).2 (x.site a) ((Q : Qbar) • x.frame)).and (eventually_all.2 fun a =>
      show ∀ᶠ c in atTop, ∀ e : Qbar →+* ℂ, ‖e (N * (constantCoeff (E (x.site a)))⁻¹)‖ ≤ Real.exp c from
        (exists_house _).elim fun C h => (Real.tendsto_exp_atTop.eventually_ge_atTop C).mono fun _ l e => (h.2 e).trans l))).exists
  obtain ⟨C, C1, red⟩ := exists_reduced (ι := ι)
  have N1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (mod_cast N0))
  have Q1 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (mod_cast Q0))
  refine ⟨c + 5 * c * (C * (N * Q)) ^ 2, by positivity, p₀, fun w pos order β B β0 βi B1 house hyp => ?_⟩
  obtain ⟨K, l, βK, EK⟩ := ((eventually_ge_atTop K₀).and ((eventually_mem β).and
    (eventually_all.2 fun a => (Torus.overNumberField x.ample m (x.site a)).eventually_series))).exists
  obtain ⟨D, D1, red⟩ := red K (G.mono (integers_mono₅ l))
  replace red := red w (fun _ => N * Q * β) pos (by simp [*]) (fun _ => mul_mem (mul_mem (natCast_mem ..) (natCast_mem ..)) ⟨βK, βi⟩) fun p prime i k le => by
    obtain ⟨u, v⟩ := hasse p prime i k
    have : β ^ p * (N * Q * G.hasse p i k / p) ∈ fieldIntegers K := mem_fieldIntegers.2 ⟨mul_mem (pow_mem βK p) (div_mem (fld_mono l u.1) (natCast_mem ..)),
      hyp p prime i k le _ (by rw [mul_div_cancel₀ _ (mod_cast prime.ne_zero)]; exact u.2) v⟩
    convert mul_mem (natCast_mem _ ((N * Q) ^ (p - 1))) this using 1
    rw [G.hasse_mono, mul_pow _ β, ← pow_sub_one_mul prime.ne_zero]; push_cast; ring
  refine ⟨_, K, D * 2 ^ Fintype.card ι, ⟨gen.1, gen.2, gen.3⟩, fun n n0 a d _ => ?_⟩
  have scale (f d) : coeff d ((Germ.ofMatrix ((Q : Qbar) • x.frame)).pull f) = Q ^ d.degree * coeff d ((Germ.ofMatrix x.frame).pull f) := by
    rw [ofMatrix_smul, Germ.comp_pull, coeff_dilate]
  have RK (i) : Germ.ofMatrix ((Q : Qbar) • x.frame) i ∈ series ι (fld K).toSubring :=
    sum_mem fun j _ => Subalgebra.smul_mem _ (X_mem j) (⟨_, fld_mono l (rat i j)⟩ : (fld K).toSubring)
  generalize Germ.ofMatrix ((Q : Qbar) • x.frame) = R at ring grow scale RK
  obtain ⟨u, eu⟩ : ∃ u, u = (N : Qbar) • R.pull (E (x.site a))⁻¹ := ⟨_, rfl⟩
  have u0 : constantCoeff u = N * (constantCoeff (E (x.site a)))⁻¹ := by simp [eu]
  obtain ⟨T, ops, ⟨k, k0, lead⟩, bound⟩ := red (u ^ n) (pow_mem (by
    rw [eu, Nat.cast_smul_eq_nsmul]; exact nsmul_mem (pull_mem RK (inv_mem_series (EK a) ((fld K).inv_mem (EK a 0)))) N) n)
    (by rw [map_pow, u0]; exact pow_ne_zero _ (mul_ne_zero N0 (inv_ne_zero (ne (some a))))) d
  obtain ⟨μ, eμ⟩ : ∃ μ : MvPowerSeries ι Qbar →ₗ[Qbar] Qbar, ∀ f, constantCoeff (T (u ^ n * f)) = μ f := ⟨coeff 0 ∘ₗ T ∘ₗ .mulLeft Qbar (u ^ n), fun _ => rfl⟩
  simp only [eμ] at lead bound
  refine ⟨μ ∘ₗ R.pull.toLinearMap, ⟨k * Q ^ d.degree, by simp [k0, Q0], fun f v => ?_⟩, fun P p => ?_, fun F mem => ?_⟩
  · rw [mul_assoc]; exact (lead (R.pull f) fun j l => by rw [scale]; exact mul_eq_zero_of_right _ (vanishes_iff.1 v j l)).trans (by rw [scale])
  · obtain ⟨one, h⟩ := large P p
    have le {K} : fieldIntegers K ≤ P.v.integer := fun _ h => P.v_le_of_isIntegral h.2
    refine h a (R.comp G.log) n _ n0 (fun j d => ?_) fun f i => ?_
    · simpa [Germ.comp_pull, Valuation.mem_integer_iff, one, site] using le (G.mem_ring.1 (ring (j, none)) d)
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← eμ]; refine Formal.ops_apply ops le ?_
    rw [eu, smul_pow, smul_mul_assoc, ← map_pow, ← map_mul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, G.mono_log, ← Germ.comp_pull]
    exact nsmul_mem i _
  obtain ⟨i, g⟩ := pow_induction (Q := fun n F => u ^ n * R.pull (F (x.site a)) ∈ G.ring ∧ ∀ e : Qbar →+* ℂ, Grows (n * c) ((R.pull (F (x.site a))).map e))
    (Set.forall_mem_range.2 fun j => ⟨by rw [pow_one, eu, smul_mul_assoc, ← map_mul, mul_comm]; exact ring (j, some a), by simpa using grow j a⟩)
    (fun k F F' f g => by
      simp only [Pi.mul_apply, map_mul, pow_add, Nat.cast_add, add_mul]
      exact ⟨by rw [mul_mul_mul_comm]; exact mul_mem f.1 g.1, fun e => (f.2 e).mul (g.2 e)⟩) n0 F mem
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  generalize R.pull (F (x.site a)) = f at i g
  refine ⟨eμ f ▸ Formal.ops_apply ops le_rfl (by rw [G.mono_log]; exact series_mono (integers_mono₅ l) (G.mem_ring.1 i)), fun e => ?_⟩
  refine (norm_le_of_grows pos (ν := Finsupp.weight w d + 1) (fun f v => by rw [lead f (v.mono (by simp)), v d (by simp), mul_zero])
    (D := D * .exp (c * B ^ 2) ^ n) (R := C * (N * Q * B)) (by positivity) (by positivity) (by bound) (g e) fun j => ?_).trans_eq ?_
  · have : ‖e (N * Q * β)‖ ≤ N * Q * B := by grw [← house e]; simp
    grw [bound, Finset.prod_pow_eq_pow_sum, ← degree_eq_sum, map_pow, u0, map_mul, map_pow, map_pow, norm_mul, norm_pow, norm_pow, this, unit,
      ← show c ≤ c * B ^ 2 from le_mul_of_one_le_right (by positivity) (one_le_pow₀ B1), mul_pow C]
    apply le_of_eq; ring
  rw [mul_mul_mul_comm, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf

theorem exists_heightLe₂ (x : Problem V ι α) : ∃ C > 0, ∃ p₀, x.HeightLe p₀ C := by
  classical
  obtain ⟨C, c, p₀, h⟩ := x.exists_heightLe (χ := Empty.elim) nofun nofun
  obtain ⟨r, k⟩ := Finite.exists_le fun i : ι × ι => ⌊x.weight i.2 / x.weight i.1⌋₊
  refine ⟨_, by positivity, p₀, h _ x.weight_pos x.order r.factorial r.factorial (mod_cast r.factorial_ne_zero) (natCast_mem (integralClosure ℤ Qbar) _)
    (mod_cast r.factorial_pos) (by simp) fun p prime i l le y int _ => ?_⟩
  obtain ⟨t, e⟩ := (Nat.dvd_factorial prime.pos ((Nat.le_floor ((le_div_iff₀ (x.weight_pos i)).2 le)).trans (k (i, l)))).pow prime.ne_zero
  convert int.nsmul t using 1; rw [← Nat.cast_pow, e]; push_cast; ring

end SteinbergForms.Legs.Problem
