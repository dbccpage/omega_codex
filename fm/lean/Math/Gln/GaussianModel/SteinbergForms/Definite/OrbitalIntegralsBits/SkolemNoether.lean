import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.SimpleAlgebra
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Places.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

noncomputable section
namespace SteinbergForms.Definite.Orbits
open Polynomial Function GaussianFoundations.Ideles
set_option linter.unusedSectionVars false

def Exchange (R : Type*) [CommRing R] : Prop := ∀ a : R, ∃ r s, a * r + (1 - a) * s = 1 ∧ r * s = 0

theorem exchange_field (K : Type*) [Field K] : Exchange K := fun a => by
  obtain rfl | z := eq_or_ne a 0
  exacts [⟨0, 1, by simp⟩, ⟨a⁻¹, 0, by simp [z]⟩]

theorem exchange_ultra {K : Type*} [NormedField K] [IsUltrametricDist K] (a : K) : ∃ r s, (a * r + (1 - a) * s = 1 ∧ r * s = 0) ∧ ‖r‖ ≤ 1 ∧ ‖s‖ ≤ 1 := by
  obtain h | h : 1 ≤ ‖a‖ ∨ 1 ≤ ‖1 - a‖ := by simpa using IsUltrametricDist.norm_add_le_max a (1 - a)
  · exact ⟨a⁻¹, 0, by simp [norm_pos_iff.1 (one_pos.trans_le h), inv_le_one_of_one_le₀ h]⟩
  · exact ⟨0, (1 - a)⁻¹, by simp [norm_pos_iff.1 (one_pos.trans_le h), inv_le_one_of_one_le₀ h]⟩

variable [Base]

theorem exchange_away (S : Finset (Place F)) : Exchange (Away S) := fun a => by
  have k (x) (r : ∀ v : Place F, v.adicCompletion F) (h : ∀ v, ‖r v‖ ≤ 1) : ∃ z : Away S, Away.inf z = x ∧ ∀ v h, Away.fin v h z = r v := by
    obtain ⟨z, e⟩ : ∃ z : Adele F, ∀ v, ev v z = r v := ⟨(0, ⟨r, .of_forall fun v => mem_integers.2 (h v)⟩), fun _ => rfl⟩
    exact ⟨Away.proj S (withArch x z), by simp [e]⟩
  choose r s e l l' using fun v => exchange_ultra (ev v (Away.adele a))
  choose r₁ s₁ e₁ using fun w => exchange_field ℝ ((Away.inf a).1 w)
  choose r₂ s₂ e₂ using fun w => exchange_field ℂ ((Away.inf a).2 w)
  obtain ⟨x, i, f⟩ := k (r₁, r₂) r l
  obtain ⟨y, j, g⟩ := k (s₁, s₂) s l'
  refine ⟨x, y, Away.ext_fin ?_ fun v h => ?_, Away.ext_fin ?_ fun v h => ?_⟩ <;> simp only [map_add, map_mul, map_sub, map_one, map_zero, i, j, f, g]
  exacts [Prod.ext (funext fun w => (e₁ w).1) (funext fun w => (e₂ w).1), (e v).1, Prod.ext (funext fun w => (e₁ w).2) (funext fun w => (e₂ w).2), (e v).2]

section
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {a b z : A}

variable (R a b) in
def step : ℕ → A →ₗ[R] A
  | 0 => 0
  | k + 1 => .mulLeft R b ∘ₗ step k + .mulRight R (a ^ k)

theorem step_succ (k) : step R a b (k + 1) z = b * step R a b k z + z * a ^ k := rfl

theorem step_comm (k) : b * step R a b k z - step R a b k z * a = b ^ k * z - z * a ^ k := by
  induction k with
  | zero => simp [step]
  | succ k h => rw [step_succ, pow_succ' b, pow_succ a]; linear_combination (norm := noncomm_ring) b * h

theorem step_of_comm (h : SemiconjBy z a b) (k) : step R a b (k + 1) z = (k + 1) • (z * a ^ k) := by
  induction k with
  | zero => simp [step]
  | succ k e => rw [step_succ, e, mul_smul_comm, ← mul_assoc, ← h.eq, mul_assoc, ← pow_succ', ← succ_nsmul]

variable (a b) in
def mix (f : R[X]) : A →ₗ[R] A := ∑ k ∈ .range (n + 1), f.coeff k • step R a b k

theorem mix_comm {f : R[X]} (d : f.natDegree = n) (h : aeval a f = 0) (k : aeval b f = 0) : SemiconjBy (mix a b f z) a b := by
  rw [aeval_eq_sum_range, d] at h k
  refine (sub_eq_zero.1 ?_).symm
  simpa only [mix, LinearMap.sum_apply, LinearMap.smul_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_smul_comm, smul_mul_assoc,
    ← smul_sub, step_comm, zero_mul, mul_zero, sub_self] using congr($k * z - z * $h)

theorem mix_of_comm {f : R[X]} (d : f.natDegree = n) (h : SemiconjBy z a b) : mix a b f z = z * aeval a f.derivative := by
  rw [aeval_eq_sum_range' (d ▸ natDegree_derivative_lt (d ▸ n_ne_zero)), mix, Finset.sum_range_succ', Finset.mul_sum, step, smul_zero, add_zero, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by
    rw [LinearMap.smul_apply, step_of_comm h, coeff_derivative, mul_smul_comm, mul_smul, ← Nat.cast_smul_eq_nsmul R, Nat.cast_succ]

end

variable {B R K : Type} [DivisionRing B] [Algebra F B] [Cyclic B] [CommRing R] [Algebra F R] [Field K]

theorem isConj_of_charpoly [IsAlgClosed K] {a b : Mat K} (s : a.charpoly.Separable) (e : b.charpoly = a.charpoly) : IsConj a b := by
  classical
  have r : Fin n ≃ a.charpoly.roots.toFinset := (Finset.equivFinOfCardEq (by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots s), IsAlgClosed.card_roots_eq_natDegree]; simp)).symm
  have k (b : Mat K) (e : b.charpoly = a.charpoly) : IsConj (.diagonal fun i => r i) b := by
    choose v h using fun i => ((Module.End.hasEigenvalue_iff_isRoot_charpoly b.mulVecLin (r i)).2 (by
      rw [Matrix.charpoly_mulVecLin, e]; exact isRoot_of_mem_roots (Multiset.mem_toFinset.1 (r i).2))).exists_hasEigenvector
    have u : IsUnit (Matrix.of v).transpose := Matrix.linearIndependent_cols_iff_isUnit.1
      (Module.End.eigenvectors_linearIndependent' _ _ (Subtype.val_injective.comp r.injective) v h)
    exact ⟨u.unit, Matrix.ext fun i j => ((Matrix.mul_diagonal ..).trans (mul_comm ..)).trans (congrFun (h j).apply_eq_smul i).symm⟩
  exact (k a rfl).symm.trans (k b e)

theorem det_sum_eq_zero [Algebra F K] {ι : Type} [Fintype ι] {x : ι → Mat K} (h : ∀ t : ι → F, (∑ i, algebraMap F K (t i) • x i).det = 0) (t : ι → K) :
    (∑ i, t i • x i).det = 0 := by
  let p : MvPolynomial ι K := (Matrix.of fun j k => ∑ i, .X i * .C (x i j k)).det
  have e (t) : p.eval t = (∑ i, t i • x i).det := by rw [RingHom.map_det]; congr 1; ext; simp [Matrix.sum_apply]
  rw [← e, MvPolynomial.funext_set (p := p) (q := 0) _ (fun _ => Set.infinite_range_of_injective (algebraMap F K).injective) fun t m => ?_, map_zero]
  choose s k using fun i => m i trivial
  simpa only [e, k, map_zero] using h s

theorem exists_semiconj [Algebra F K] [IsAlgClosed K] (φ : R →ₐ[F] K) {a b : Alg B R} (s : (reducedCharpoly a).Separable) (e : reducedCharpoly b = reducedCharpoly a) :
    ∃ x, SemiconjBy x a b ∧ φ (reducedNorm₂ x) ≠ 0 := by
  have := φ.toRingHom.domain_nontrivial
  have ρ : Alg B K ≃ₐ[K] Mat K := Alg.equivOf ((IsAlgClosed.lift : M →ₐ[F] K).mapMatrix.comp matM)
  have c (x) : (ρ x).charpoly = reducedCharpoly x := (charpoly_eq_map_reducedCharpoly ρ.toRingHom (.id K) ρ.commutes x).trans map_id
  have d (x) : (ρ x).det = reducedNorm₂ x := det_eq_reducedNorm₂ ρ.toRingHom (.id K) ρ.commutes x
  replace s : (reducedCharpoly (Alg.map φ a)).Separable := reducedCharpoly_map φ a ▸ s.map
  obtain ⟨z, h⟩ : IsConj (Alg.map φ a) (Alg.map φ b) := by
    simpa using (ρ.symm : Mat K →* Alg B K).map_isConj (isConj_of_charpoly (a := ρ (Alg.map φ a)) (b := ρ (Alg.map φ b)) (c _ ▸ s) (by simp [c, e]))
  have u : IsUnit (mix (Alg.map φ a) (Alg.map φ b) (reducedCharpoly (Alg.map φ a)) z) := by
    obtain ⟨p, q, k⟩ := s
    rw [mix_of_comm (natDegree_reducedCharpoly _) h]
    refine z.isUnit.mul (isUnit_reducedNorm₂.1 (.of_mul_eq_one_right (reducedNorm₂ (aeval (Alg.map φ a) q)) ?_))
    simpa [-reducedCharpoly_map] using congr(reducedNorm₂ (aeval (Alg.map φ a) $k))
  have st (k y) : step K (Alg.map φ a) (Alg.map φ b) k (Alg.map φ y) = Alg.map φ (step R a b k y) := by
    induction k with
    | zero => simp [step]
    | succ k h => simp [step_succ, h]
  have mx (y) : mix (Alg.map φ a) (Alg.map φ b) (reducedCharpoly (Alg.map φ a)) (Alg.map φ y) = Alg.map φ (mix a b (reducedCharpoly a) y) := by simp [mix, st]
  by_contra! no
  apply (u.map reducedNorm₂).ne_zero
  rw [← d, ← (Alg.basis B K).sum_repr z]
  simp only [map_sum, map_smul, Alg.basis_apply, ← Alg.map_of φ, mx]
  refine det_sum_eq_zero (fun t => ?_) _
  rw [← no _ (mix_comm (z := ∑ i, algebraMap F R (t i) • Alg.of R (basisD B i)) (natDegree_reducedCharpoly a) (aeval_self_reducedCharpoly a) (e ▸ aeval_self_reducedCharpoly b)), ← reducedNorm_map₃, ← d]
  simp only [map_sum, map_smul, Alg.map_smul, φ.commutes]

theorem idempotent_mul_reducedNorm_eq {e : R} (i : IsIdempotentElem e) (x y : Alg B R) : e * reducedNorm₂ (e • x + (1 - e) • y) = e * reducedNorm₂ x := by
  have k (x : Alg B R) : e * reducedNorm₂ x = reducedNorm₂ (e • x) := by rw [reducedNorm_smul₂, i.pow_eq n_ne_zero]
  rw [k, k, smul_add, smul_smul, smul_smul, i.eq, i.mul_one_sub_self, zero_smul, add_zero]

theorem Exchange.isConj (h : Exchange R) {a b : Alg B R} (s : (reducedCharpoly a).Separable) (e : reducedCharpoly b = reducedCharpoly a) : IsConj a b := by
  let J : Ideal R := {
    carrier := {t | ∃ e x, IsIdempotentElem e ∧ e * t = t ∧ SemiconjBy x a b ∧ reducedNorm₂ x ∣ e}
    zero_mem' := ⟨0, 0, .zero, mul_zero _, .zero_left .., dvd_zero _⟩
    smul_mem' := fun c t ⟨e, x, i, k, r⟩ => ⟨e, x, i, by rw [mul_smul_comm, k], r⟩
    add_mem' := fun ⟨e, x, i, k, c, u, d⟩ ⟨e', x', i', k', c', u', d'⟩ => by
      refine ⟨_, e • x + (1 - e) • x', i.add_sub_mul i', by linear_combination (1 - e') * k + (1 - e) * k',
        (c.smul_left _).add_left (c'.smul_left _), e * u + (1 - e) * u', ?_⟩
      have := idempotent_mul_reducedNorm_eq i.one_sub x' x
      rw [sub_sub_cancel, add_comm] at this
      linear_combination e * d + (1 - e) * d' - u * idempotent_mul_reducedNorm_eq i x x' - u' * this - i.eq }
  obtain ⟨e, x, -, k, c, d⟩ : 1 ∈ J := by_contra fun no => by
    obtain ⟨I, max, le⟩ := J.exists_le_maximal (J.ne_top_iff_one.2 no)
    let := Ideal.Quotient.field I
    obtain ⟨x, c, z⟩ := exists_semiconj ((IsScalarTower.toAlgHom F (R ⧸ I) (AlgebraicClosure (R ⧸ I))).comp (Ideal.Quotient.mkₐ F I)) s e
    obtain ⟨t, i, m, k⟩ := max.exists_inv (x := reducedNorm₂ x) fun m => z (by simp [Ideal.Quotient.eq_zero_iff_mem.2 m])
    obtain ⟨r, s, o, z⟩ := h i
    have : (1 - i) * s ∈ J := have j : IsIdempotentElem ((1 - i) * s) := by unfold IsIdempotentElem; linear_combination (1 - i) * s * o - (1 - i) * i * z
      ⟨_, x, j, j, c, t * s, by linear_combination -s * k⟩
    exact I.ne_top_iff_one.1 max.ne_top (o ▸ add_mem (I.mul_mem_right r m) (le this))
  exact ⟨(isUnit_reducedNorm₂.1 (isUnit_of_dvd_one (d.trans ⟨1, k.symm⟩))).unit, c⟩

theorem isConj_of_reducedCharpoly_eq {a b : B} (s : Irreducible (baseReducedCharpoly a)) (e : baseReducedCharpoly b = baseReducedCharpoly a) : IsConj a b := by
  let f := RingEquiv.ofBijective _ (Alg.bijective_of (B := B))
  simpa using (f.symm : Alg B F →* B).map_isConj ((exchange_field F).isConj (a := f a) (b := f b) s.separable e)

end SteinbergForms.Definite.Orbits
