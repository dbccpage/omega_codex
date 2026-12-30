import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.WeightedNorms
import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.SatakeDescent
import Mathlib.Analysis.Polynomial.Fourier

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Constant
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal
open MvPolynomial hiding esymm
variable {n a b D : ℕ} {E : Type} [Field E] [NumberField E] {p : Place E} {e : E} {H : Hecke (a + b)} {φ : GA (a + b) E → ℂ}

theorem coeff_le_one {Q : MvPolynomial (Fin n) ℂ} (l : ∀ α : Fin n → ℂ, (∀ i, ‖α i‖ = 1) → ‖eval α Q‖ ≤ 1) (μ) : ‖Q.coeff μ‖ ≤ 1 := by
  induction n with
  | zero => simpa only [Subsingleton.elim μ 0, eval_zero] using! l 0 nofun
  | succ n ih =>
    rw [← μ.cons_tail, ← finSuccEquiv_coeff_coeff]
    refine ih (fun α u => ?_) _
    have := Fact.mk Real.two_pi_pos
    rw [← Polynomial.coeff_map, ← Polynomial.fourierCoeff_toAddCircle_natCast]
    refine (norm_integral_le_of_norm_le_const (C := 1) (.of_forall fun t => ?_)).trans (by simp)
    have := l (Fin.cons t.toCircle α) (Fin.cases (Circle.norm_coe _) u)
    rw [eval_eq_eval_mv_eval'] at this
    simpa [Polynomial.toAddCircle, Circle.norm_coe] using this

variable (n D) in
theorem exists_monomials : ∃ (M : Finset (Fin n →₀ ℕ)) (mono : _ → Hecke n) (c : (Fin n →₀ ℕ) → Hecke n →ₗ[ℂ] ℂ), M.card ≤ (D + 1) ^ n ∧
    (∀ μ ∈ M, μ.degree ≤ D ∧ Small μ.degree (mono μ)) ∧ (∀ μ h, (∀ α : Fin n → ℂ, (∀ i, ‖α i‖ = 1) → ‖value α h‖ ≤ 1) → ‖c μ h‖ ≤ 1) ∧
    ∀ d ≤ D, ∀ h, HasDegree d h → h = ∑ μ ∈ M, c μ h • mono μ ∧ ∀ μ, μ.degree ≠ d → c μ h = 0 := by
  let sym : Module.End ℂ (MvPolynomial (Fin n) ℂ) := (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), (rename σ).toLinearMap
  choose mono deg val using fun μ : Fin n →₀ ℕ => exists_value (P := sym (monomial μ 1)) (d := μ.degree)
    (fun τ => by simpa [sym, rename_rename] using Equiv.sum_comp (.mulLeft τ) fun σ => rename σ (monomial μ (1 : ℂ)))
    (by simpa only [sym, LinearMap.smul_apply, LinearMap.sum_apply] using!
      (homogeneousSubmodule _ ℂ _).smul_mem _ (sum_mem fun σ _ => (isHomogeneous_monomial (d := μ) 1 rfl).rename_isHomogeneous))
  let poly : Hecke n →ₐ[ℂ] MvPolynomial (Fin n) ℂ := aeval fun j => MvPolynomial.esymm (Fin n) ℂ (j + 1)
  refine ⟨(Finsupp.finite_of_degree_le D).toFinset, mono, fun μ => lcoeff ℂ μ ∘ₗ poly.toLinearMap, ?_, fun μ m => ⟨by simpa using m, deg μ, fun α u => ?_⟩,
    fun μ h l => coeff_le_one (fun α u => by simpa only [value_eq_eval] using! l α u) μ, fun d l h e => ?_⟩
  · refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : Fin n => .range (D + 1)) _ (fun μ m => ?_) DFunLike.coe_injective.injOn).trans (by simp)
    simpa using fun i => (Finsupp.le_degree i μ).trans (by simpa using m)
  · simp only [val, sym, LinearMap.smul_apply, LinearMap.sum_apply, smul_eval, map_sum, norm_mul]
    grw [norm_sum_le]
    simp [eval_rename, eval_monomial, u]
  have hom : (poly h).IsHomogeneous d := by
    simpa using! degree_map (w := 1) (c := 1) poly.toRingHom (fun r => ⟨r, by simp⟩) (fun j => by
      simpa [poly] using! IsHomogeneous.sum _ _ (j.1 + 1) fun s m => by
        simpa [(Finset.mem_powersetCard.1 m).2] using IsHomogeneous.prod s _ _ fun i _ => isHomogeneous_X ℂ (i : Fin n)) e
  refine ⟨eq_of_value fun α => ?_, fun μ => hom.coeff_eq_zero⟩
  have fix : sym (poly h) = poly h := by simp [sym, poly, comp_aeval_apply, rename_esymm, ← Nat.cast_smul_eq_nsmul ℂ, -nsmul_eq_mul, -aeval_eq_bind₁]
  have : poly h = ∑ μ ∈ (Finsupp.finite_of_degree_le D).toFinset, (poly h).coeff μ • monomial μ 1 := by
    ext μ
    simpa [coeff_sum] using fun lt : D < μ.degree => hom.coeff_eq_zero (l.trans_lt lt).ne'
  conv_lhs => rw [value_eq_eval]; change eval α (poly h); rw [← fix, this]
  simp [val]

theorem hecke_linear {ι : Type} (s : Finset ι) (c : ι → ℂ) (h : ι → Hecke n) (m) (φ : GA n E → ℂ) :
    hecke p (∑ i ∈ s, c i • h i) m φ = fun g => ∑ i ∈ s, c i * hecke p (h i) m φ g := by ext; simp [hecke, atOne_apply]

theorem hecke_sum {ι : Type} (s : Finset ι) (h : Hecke n) (m) (φ : ι → GA n E → ℂ) (g) :
    hecke p h m (fun g => ∑ i ∈ s, φ i g) g = ∑ i ∈ s, hecke p h m (φ i) g := by
  simp only [hecke, ← map_sum, Finset.sum_fn]

theorem hecke_C {φ : GA n E → ℂ} (u : IsUnramified p φ) (r m g) :
    hecke p (C r) m φ g = r * φ (g * matrixAt p (.scalar _ (unifUnit (LocalIntegers₂ p) _ ^ (-m)))) := by
  rw [← (spherical_iff.1 u g).atOne_one]; simp [hecke, atOne_apply]

theorem res_unramified (u : IsUnramified p φ) : (∀ g', IsUnramified p fun g => res φ (g, g')) ∧ ∀ g, IsUnramified p fun g' => res φ (g, g') := by
  have {k k'} (m : k ∈ maximalCompact a p) (m' : k' ∈ maximalCompact b p) (g) : res φ (g * leviAt p (k, k')) = res φ g := by
    simp only [res, map_mul, levi_at, u _ (levi_mem m m'), rho_mul, neg_add, Real.exp_add, rho_at, norm_det m, norm_det m']; simp
  exact ⟨fun g' k m g => by simpa [leviAt_apply] using this m (one_mem _) (g, g'), fun g k m g' => by simpa [leviAt_apply] using this (one_mem _) m (g, g')⟩

theorem hecke₂_mul (u : IsUnramified p φ) (h k : Hecke a) (h' k' : Hecke b) (m m' g) :
    hecke₂ p (h * k) (h' * k') (m + m') (m + m') (res φ) g = hecke₂ p h h' m m (hecke₂ p k k' m' m' (res φ)) g := by
  obtain ⟨⟨_, _, q, -⟩, ⟨_, _, r, -⟩, _, _, s, -⟩ := exists_sum k m' (LocalIntegers₂ p) (Loc p), exists_sum h' m (LocalIntegers₂ p) (Loc p), exists_sum k' m' (LocalIntegers₂ p) (Loc p)
  simp only [hecke₂, hecke_mul ((res_unramified u).2 _)]
  rw [hecke_mul fun x mem y => by simp only [hecke, (res_unramified u).1 _ x mem]]
  congr 1; ext x
  simp only [hecke, q, r, Finset.mul_sum]
  rw [Finset.sum_comm]; simp only [mul_left_comm]

theorem levi_scalar {R : Type} [CommRing R] (t : Rˣ) : levi (.scalar (Fin a) t, .scalar (Fin b) t) = .scalar _ t := by
  ext i j; induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [diagonal_apply, Fin.ext_iff] <;> omega

theorem res_at (g : Levi a b E) (x y) : res φ (g.1 * matrixAt p x, g.2 * matrixAt p y) =
    (-rho g).exp * (((√(‖x.1.det‖ ^ b / ‖y.1.det‖ ^ a))⁻¹ : ℝ) * φ (levi g * matrixAt p (levi (x, y)))) := by
  rw [← Prod.mk_mul_mk, ← leviAt_apply (x, y), res, map_mul, levi_at, rho_mul, neg_add, Real.exp_add, rho_at, Complex.ofReal_mul, mul_assoc]

theorem res_hecke_C (u : IsUnramified p φ) (r m) : res (hecke p (C r) m φ) = hecke₂ p (C r) (C 1) m m (res φ) := by
  ext g
  simp only [hecke₂, hecke_C ((res_unramified u).2 _), one_mul]
  rw [hecke_C ((res_unramified u).1 _), res_at, levi_scalar, res, hecke_C u, mul_left_comm]
  generalize unifUnit (LocalIntegers₂ p) (Loc p) ^ (-m) = t
  simp [← pow_mul, mul_comm a]

theorem res_hecke_gen (u : IsUnramified p φ) (inv : ∀ x g, φ (radical x * g) = φ g) (j g) :
    res (hecke p (gen _ j) 0 φ) g = ∑ i ∈ Finset.HasAntidiagonal.antidiagonal j, hecke₂ p (gen a i.1) (gen b i.2) 0 0 (res φ) g := by
  rw [res, hecke, atOne_levi (spherical_iff.1 u _) fun x y => by rw [map_mul, radical_at, ← mul_assoc, levi_radical, mul_assoc, inv], Finset.mul_sum]
  have lin {n} (h : Hecke n) (z) (f : GL _ (Loc p) → ℂ) : z * atOne (LocalIntegers₂ p) h 0 f = atOne (LocalIntegers₂ p) h 0 (fun x => z * f x) := ((atOne _ h 0).map_smul z f).symm
  simp only [lin, hecke₂, hecke]
  congr! 5 with i _ x y
  exact (res_at g x y).symm

variable (p D H) in
def Descends : Prop := ∃ (ι : Type) (_ : Fintype ι) (h : ι → Hecke a) (h' : ι → Hecke b),
  (∀ i, ∃ d d', d + d' = D ∧ HasDegree d (h i) ∧ HasDegree d' (h' i)) ∧ (∀ α β, value (Fin.append α β) H = ∑ i, value α (h i) * value β (h' i)) ∧
  ∀ φ, IsUnramified p φ → (∀ x g, φ (radical x * g) = φ g) → ∀ m g, res (hecke p H m φ) g = ∑ i, hecke₂ p (h i) (h' i) m m (res φ) g

variable (p) in
theorem descends : HasDegree D H → Descends D p H := by
  refine degree_induction (Q := (Descends · p)) (fun r => ?_) (fun d => ?_) (fun j => ?_) ?_ ?_
  · exact ⟨Unit, inferInstance, fun _ => C r, fun _ => C 1, fun _ => ⟨0, 0, rfl, isWeightedHomogeneous_C .., isWeightedHomogeneous_C ..⟩, by simp,
      fun φ u _ m g => by simp [res_hecke_C u]⟩
  · exact ⟨Empty, inferInstance, nofun, nofun, nofun, by simp, by simp [res, hecke, atOne_apply]⟩
  · refine ⟨Finset.HasAntidiagonal.antidiagonal (j.1 + 1), inferInstance, fun i => gen a i.1.1, fun i => gen b i.1.2,
      fun i => ⟨_, _, Finset.HasAntidiagonal.mem_antidiagonal.1 i.2, degree_gen, degree_gen⟩, fun α β => ?_, fun φ u inv m g => ?_⟩
    · rw [value_X, ← coeff_euler, Fin.prod_univ_add, Polynomial.coeff_mul, ← Finset.sum_coe_sort]
      simp only [Fin.append_left, Fin.append_right, coeff_euler, value_gen]
    have := res_hecke_gen (unramified_hecke (h := C 1) (m := m) u) (by simp [hecke, mul_assoc, inv]) (j + 1) g
    rw [← hecke_mul u, res_hecke_C u, ← Finset.sum_coe_sort] at this
    simpa only [← hecke₂_mul u, map_one, mul_one, zero_add, gen_succ] using this
  · rintro d H K ⟨ι, _, h, h', l, q, r⟩ ⟨κ, _, k, k', l', q', r'⟩
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim h k, Sum.elim h' k', Sum.forall.2 ⟨l, l'⟩, by simp [q, q'], fun φ u inv m g => ?_⟩
    simp [← r φ u inv, ← r' φ u inv, res, hecke, atOne_apply, mul_add]
  · rintro d d' H K ⟨ι, _, h, h', l, q, r⟩ ⟨κ, _, k, k', l', q', r'⟩
    refine ⟨ι × κ, inferInstance, fun i => h i.1 * k i.2, fun i => h' i.1 * k' i.2, fun i => ?_,
      by simp [q, q', Finset.sum_mul_sum, Fintype.sum_prod_type, mul_mul_mul_comm], fun φ u inv m g => ?_⟩
    · obtain ⟨⟨_, _, rfl, s, t⟩, _, _, rfl, s', t'⟩ := l i.1, l' i.2
      exact ⟨_, _, add_add_add_comm .., s.mul s', t.mul t'⟩
    rw [← add_zero m, hecke_mul u, r _ (unramified_hecke u) (by simp [hecke, mul_assoc, inv]), funext (r' φ u inv 0)]
    simp only [hecke₂_mul u, Fintype.sum_prod_type]
    simp only [hecke₂, hecke_sum]

theorem mass_hecke (t : Tempered a p) (t' : Tempered b p) (ne : e ≠ 0) (k : IsGeneric p e (res φ)) (u : IsUnramified p φ) (inv : ∀ x g, φ (radical x * g) = φ g)
    (l : Small D H) (m : ℕ) {s} (pos : 0 ≤ s) (X) :
    mass s X (res (hecke p H m φ)) ≤ (D + 1) ^ a * .ofReal (s * (D * gap p)).exp * mass s (X + D * gap p) (res φ) := by
  obtain ⟨⟨ι, _, h, h', deg, val, eq⟩, M, mono, c, card, small, le, sum⟩ := descends p l.1, exists_monomials a D
  choose d d' add deg deg' using deg
  replace sum (i) := sum _ (Nat.le.intro (add i)) _ (deg i)
  have small' (μ) : Small (D - μ.degree) (∑ i, c μ (h i) • h' i) := by
    refine ⟨.sum _ _ _ fun i _ => ?_, fun β w => ?_⟩
    · by_cases z : μ.degree = d i
      · rw [z, ← add i, Nat.add_sub_cancel_left]; exact (weightedHomogeneousSubmodule ℂ _ _).smul_mem _ (deg' i)
      · rw [(sum i).2 μ z, zero_smul]; exact isWeightedHomogeneous_zero ..
    simpa [mul_comm] using le μ (∑ i, value β (h' i) • h i) fun α w' => by
      simpa [val, mul_comm] using l.2 (Fin.append α β) (Fin.addCases (by simpa) (by simpa))
  have : res (hecke p H m φ) = ∑ μ ∈ M, hecke₂ p (mono μ) (∑ i, c μ (h i) • h' i) m m (res φ) := by
    ext g
    conv_lhs => rw [eq φ u inv]; enter [2, i]; rw [(sum i).1]
    simp only [Finset.sum_apply, hecke₂, hecke_linear, hecke_sum, hecke_const_mul]
    exact Finset.sum_comm
  have := gap_pos (p := p)
  grw [‹res _ = _›, mass_sum, Finset.sum_le_card_nsmul _ _ _ fun μ mem => k.mass_le t t' ne (small μ mem).2 (small' μ) pos (σ := D * gap p)
    (by gcongr; exact (sub_le_self _ (by positivity)).trans (mod_cast (small μ mem).1)) le_rfl, nsmul_eq_mul, card]
  simp [mul_assoc]

end RamanujanBound.Change.Constant
