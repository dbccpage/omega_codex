import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.FrobeniusBasis
import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.MaximalIdeal

namespace RamanujanBound.Formal

open MvPowerSeries IsLocalRing

variable {k : Type*} [Field k] {d : ℕ} {R : Type*} [CommRing R] [Algebra k R] {σ : R →ₐ[k] MvPowerSeries (Fin d) k}

structure IsTaylor (σ : R →ₐ[k] MvPowerSeries (Fin d) k) : Prop where
  dense (φ : MvPowerSeries (Fin d) k) (N : ℕ) : ∃ f, σ f - φ ∈ maximalIdeal _ ^ N
  mem_pow {f : R} {N : ℕ} : σ f ∈ maximalIdeal _ ^ N → f ∈ (maximalIdeal _).comap σ ^ N

theorem IsTaylor.exists_mul_mem [IsNoetherianRing R] (t : IsTaylor σ) {J : Ideal R} {f : R}
    (h : ∀ N, σ f ∈ J.map σ ⊔ maximalIdeal _ ^ N) : ∃ s, (σ s).constantCoeff ≠ 0 ∧ s * f ∈ J := by
  obtain ⟨r, m, e⟩ := Chart.exists_mul_mem (f := f) (J := J) (I := (maximalIdeal _).comap σ) fun N => by
    have su : Function.Surjective ((Ideal.Quotient.mk (maximalIdeal _ ^ N)).comp σ.toRingHom) :=
      Ideal.Quotient.mk_surjective.forall.2 fun φ => (t.dense φ N).imp fun _ => Ideal.Quotient.eq.2
    obtain ⟨g, m, e⟩ := (J.mem_map_iff_of_surjective _ su).1 (by rw [← Ideal.map_map]; exact Ideal.mem_quotient_iff_mem_sup.2 (h N))
    exact Submodule.mem_sup.2 ⟨g, m, f - g, t.mem_pow (map_sub σ .. ▸ Ideal.Quotient.eq.1 e.symm), by ring⟩
  exact ⟨_, by simp [Chart.mem_maximalIdeal.1 m], e⟩

noncomputable def linearDet (φ : Fin d → MvPowerSeries (Fin d) k) : k := (Matrix.of fun i j => (φ i).coeff (.single j 1)).det

@[simp] theorem linearDet_X : linearDet (X : Fin d → MvPowerSeries (Fin d) k) = 1 :=
  (congrArg Matrix.det (Matrix.ext fun i j => by simp [coeff_index_single_X, Matrix.one_apply, eq_comm])).trans Matrix.det_one

variable {p : ℕ} [hp : Fact p.Prime] [CharP k p] {y : Fin d → R}

theorem IsPBasis.exists_polynomial (h : IsPBasis p y) (φ : R →ₐ[k] k) (j : ℕ) (f : R) : ∃ P : MvPolynomial (Fin d) k,
    f - P.aeval (fun i => y i - algebraMap k R (φ (y i))) ∈ Ideal.span ((· ^ p ^ j) '' RingHom.ker φ) := by
  obtain ⟨c, rfl⟩ := (h.pow k j).2 f
  obtain ⟨F, hF⟩ := Chart.exists_frobenius_pow k p R j
  use ∑ α, .C (φ (c α)) ^ p ^ j * ∏ i, (.X i + .C (φ (y i))) ^ (α i : ℕ)
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun α _ => Ideal.mem_of_dvd _ ?_ (Ideal.subset_span ⟨c α - algebraMap k R (φ (c α)), by simp, rfl⟩)
  simp only [map_mul, map_pow]
  simp [hF, ← sub_mul]

theorem IsPBasis.coeff_eq_zero (h : IsPBasis p y) (φ : R →ₐ[k] k) {j : ℕ} {c : (Fin d → Fin (p ^ j)) → R}
    (m : ∑ α, c α ^ p ^ j * ∏ i, y i ^ (α i : ℕ) ∈ RingHom.ker φ ^ (d * p ^ j + 1)) (α) : φ (c α) = 0 := by
  let K := Ideal.span ((· ^ p ^ j) '' (RingHom.ker φ : Set R))
  let z (i) := y i - algebraMap k R (φ (y i))
  have A (s : Finset (Fin d)) : (.span (z '' s) ⊔ K) ^ (s.card * p ^ j + 1) ≤ K := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih =>
      rw [Finset.coe_cons, Set.image_insert_eq, Ideal.span_insert, sup_assoc, Finset.card_cons, add_one_mul, add_comm _ (p ^ j), add_assoc]
      refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le ?_ ih)
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨z i, by simp [z], rfl⟩
  have B : RingHom.ker φ ≤ .span (.range z) ⊔ K := fun f (m : φ f = 0) => by
    obtain ⟨P, e⟩ := h.exists_polynomial φ j f
    have : φ _ = 0 := (Ideal.span_le (I := RingHom.ker φ)).2 (Set.forall_mem_image.2 (by simp +contextual [hp.out.ne_zero])) e
    refine Submodule.mem_sup.2 ⟨P.aeval z, Chart.mem_pow_one.1 (Chart.aeval_mem_pow (fun i => Ideal.subset_span (Set.mem_range_self i)) ?_), _, e, add_sub_cancel ..⟩
    simpa [m, MvPolynomial.comp_aeval_apply, Finsupp.degree_eq_zero_iff, MvPolynomial.constantCoeff_eq] using this
  suffices ∀ f ∈ K, ∀ a, ∃ c : (Fin d → Fin (p ^ j)) → R, φ (c α) = 0 ∧ ∑ α, c α ^ p ^ j * ∏ i, y i ^ (α i : ℕ) = a * f by
    obtain ⟨c', z, e⟩ := this _ (A .univ (by simpa using Ideal.pow_right_mono B _ m)) 1
    exact (h.pow k j).1 (e.trans (one_mul (∑ α, c α ^ p ^ j * ∏ i, y i ^ (α i : ℕ)))) ▸ z
  obtain ⟨F, hF⟩ := Chart.exists_frobenius_pow k p R j
  intro f m a
  induction m using Submodule.span_induction generalizing a with
  | mem _ m =>
    obtain ⟨b, m : φ b = 0, rfl⟩ := m
    obtain ⟨c, rfl⟩ := (h.pow k j).2 a
    exact ⟨(c · * b), by simp [m], by simp only [mul_pow, Finset.sum_mul, mul_right_comm _ (b ^ _)]⟩
  | zero => exact ⟨0, by simp [hF]⟩
  | add _ _ _ _ u v =>
    obtain ⟨⟨c, z, e⟩, c', z', e'⟩ := And.intro (u a) (v a)
    exact ⟨c + c', by simp [z, z'], by simp [mul_add, ← e, ← e', hF, add_mul, Finset.sum_add_distrib]⟩
  | smul b _ _ u => simpa [mul_assoc] using u (a * b)

variable [PerfectField k]

theorem IsPBasis.exists_taylor (h : IsPBasis p y) (φ : R →ₐ[k] k) : ∃ σ : R →ₐ[k] MvPowerSeries (Fin d) k,
    IsTaylor σ ∧ (∀ f, (σ f).constantCoeff = φ f) ∧ ∀ i, σ (y i) = C (φ (y i)) + X i := by
  have q (a : k) (ψ : MvPowerSeries (Fin d) k) : Algebra.ofId k _ a = Ideal.Quotient.mk (maximalIdeal _) ψ ↔ a = ψ.constantCoeff :=
    (Ideal.Quotient.eq (x := C a)).trans (Chart.mem_maximalIdeal.trans (by simp [sub_eq_zero]))
  obtain ⟨σ, e, hy⟩ := h.exists_lift k ((Algebra.ofId k _).comp φ) (fun i => C (φ (y i)) + X i) fun i => (q ..).2 (by simp)
  replace e (f) : (σ f).constantCoeff = φ f := ((q ..).1 (e f)).symm
  have m (f) : f ∈ (maximalIdeal _).comap σ ↔ φ f = 0 := e f ▸ Chart.mem_maximalIdeal
  have E (P : MvPolynomial _ k) : σ (P.aeval fun i => y i - algebraMap k R (φ (y i))) = P := by
    rw [MvPolynomial.comp_aeval_apply]
    induction P using MvPolynomial.induction_on <;> simp_all [← c_eq_algebraMap]
  refine ⟨σ, ⟨fun ψ N => ?_, fun {f N} hf => ?_⟩, e, hy⟩
  · exact ⟨_, (congrArg (· - ψ ∈ _) (E (ψ.truncTotal N))).mpr (mem_maximalIdeal_pow.2 fun α l => by simp [coeff_truncTotal _ l])⟩
  obtain ⟨P, hP⟩ := h.exists_polynomial φ N f
  have := (Ideal.span_le (I := (maximalIdeal _).comap σ ^ N)).2 (Set.forall_mem_image.2 fun a z =>
    Ideal.pow_le_pow_right (Nat.lt_pow_self hp.out.one_lt).le (Ideal.pow_mem_pow ((m a).2 z) _)) hP
  refine (Submodule.sub_mem_iff_left _ (Chart.aeval_mem_pow (fun i => (m _).2 (by simp)) ?_)).1 this
  simpa [E] using mem_maximalIdeal_pow.1 (sub_mem hf (Ideal.le_comap_pow σ N this))

theorem IsPBasis.isTaylor (h : IsPBasis p y) (e : ∀ φ N, ∃ f, σ f - φ ∈ maximalIdeal _ ^ N) : IsTaylor σ := ⟨e, fun {f N} hf => by
  obtain ⟨τ, t, c, -⟩ := h.exists_taylor (.comp ⟨constantCoeff, fun _ => rfl⟩ σ)
  rw [show (maximalIdeal _).comap σ = (maximalIdeal _).comap τ by ext; simp only [Ideal.mem_comap, Chart.mem_maximalIdeal, c]; rfl] at *
  let q := Ideal.Quotient.mk (maximalIdeal (MvPowerSeries (Fin d) k) ^ N)
  have su {σ : R →ₐ[k] _} (e : ∀ φ N, ∃ f, σ f - φ ∈ maximalIdeal _ ^ N) : Function.Surjective (q.comp σ.toRingHom) :=
    Ideal.Quotient.mk_surjective.forall.2 fun φ => (e φ N).imp fun _ => Ideal.Quotient.eq.2
  let u := (RingHom.liftOfSurjective _ (su t.dense)) ⟨q.comp σ, fun a m => Ideal.Quotient.eq_zero_iff_mem.2 <| Ideal.le_comap_pow σ N <|
    Ideal.pow_right_mono (fun (b : R) m => Chart.mem_maximalIdeal.2 ((c b).symm.trans (Chart.mem_maximalIdeal.1 m))) N
      (t.mem_pow (Ideal.Quotient.eq_zero_iff_mem.1 m))⟩
  have hu (a) : u (q (τ a)) = q (σ a) := RingHom.liftOfRightInverse_comp_apply (q.comp τ.toRingHom) ..
  have s : Function.Surjective u := (su e).forall.2 fun a => ⟨_, hu a⟩
  have : StrictMono (Ideal.comap u) := Monotone.strictMono_of_injective (fun _ _ => Ideal.comap_mono) (Ideal.comap_injective_of_surjective u s)
  have no (J : Ideal _) : ¬ J < Ideal.comap u J := WellFoundedGT.induction (motive := fun J => ¬ J < Ideal.comap u J) J fun _ ih l => ih _ l (this l)
  exact t.mem_pow (Ideal.Quotient.eq_zero_iff_mem.1 ((not_bot_lt_iff.1 (no ⊥)).le ((hu f).trans (Ideal.Quotient.eq_zero_iff_mem.2 hf))))⟩

theorem IsPBasis.linearDet_eq (h : IsPBasis p y) (σ : R →ₐ[k] MvPowerSeries (Fin d) k) (z : Fin d → R) : linearDet (fun i => σ (z i)) =
    (σ (Matrix.of fun i j => h.deriv k j (z i)).det).constantCoeff * linearDet fun i => σ (y i) := by
  rw [σ.map_det, RingHom.map_det, linearDet, linearDet, ← Matrix.det_mul]
  congr 1; ext i j
  let _ := (AlgHom.comp ⟨constantCoeff, fun _ => rfl⟩ σ : R →ₐ[k] k).toAlgebra
  refine h.eq_sum k (Derivation.mk' (coeff (.single j 1) ∘ₗ σ.toLinearMap) fun a b => ?_) (z i)
  have e (ψ : MvPowerSeries (Fin d) k) : ψ.coeff (.single j 1) = (pderiv j ψ).constantCoeff := by simpa using (coeff_pderiv ψ 0).symm
  simp [e, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  rfl

theorem IsTaylor.linearDet_ne_zero (t : IsTaylor σ) (h : IsPBasis p y) : linearDet (fun i => σ (y i)) ≠ 0 := by
  choose z e using fun i => t.dense (X i) 2
  refine right_ne_zero_of_mul_eq_one ((h.linearDet_eq σ z).symm.trans (.trans ?_ (linearDet_X (d := d))))
  exact congrArg Matrix.det (Matrix.ext fun i j => sub_eq_zero.1 (mem_maximalIdeal_pow.1 (e i) (.single j 1) (by simp)))

omit [PerfectField k] in
theorem Chart.coeff_sum_pow (c : (Fin d → Fin p) → MvPowerSeries (Fin d) k) (γ : Fin d →₀ ℕ) :
    (∑ α, c α ^ p * ∏ i, X i ^ (α i : ℕ)).coeff γ = (c fun i => .ofNat p (γ i)).coeff (γ.mapRange (· / p) p.zero_div) ^ p := by
  have e (α : Fin d → Fin p) : ∏ i, X i ^ (α i : ℕ) = monomial (Finsupp.equivFunOnFinite.symm (α ·)) (1 : k) := by simp [monomial_one_eq]
  simp only [e, map_sum, coeff_mul_monomial, ← map_frobenius_expand p hp.out.ne_zero, coeff_map, mul_one]
  rw [Fintype.sum_eq_single fun i => Fin.ofNat p (γ i), ite_eq_left (by simp [Finsupp.le_def, Nat.mod_le]),
    ← coeff_expand_smul p hp.out.ne_zero (c _), frobenius_def]
  · congr 3; ext i; simp [Nat.sub_eq_of_eq_add (Nat.div_add_mod ..).symm]
  refine fun α ne => ite_eq_right_iff.2 fun l => ?_
  obtain ⟨i, ne⟩ := Function.ne_iff.1 ne
  rw [coeff_expand_of_not_dvd (i := i), map_zero]
  exact fun e => ne (Fin.ext ((Nat.mod_eq_of_lt (α i).2).symm.trans ((Nat.modEq_iff_dvd' (l i)).2 e)))

variable (k p d) in
theorem isPBasis_X : IsPBasis p (X : Fin d → MvPowerSeries (Fin d) k) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun ψ α β => (frobeniusEquiv k p).symm (ψ.coeff (Finsupp.equivFunOnFinite.symm fun i => α i + p * β i)), fun c => ?_, fun ψ => ?_⟩
  · refine funext₂ fun α β => (RingEquiv.symm_apply_eq _).2 ((Chart.coeff_sum_pow ..).trans (congrArg₂ (c · · ^ p) ?_ ?_)) <;> ext i
    exacts [by simp [Nat.mod_eq_of_lt], by simp [Nat.add_mul_div_left _ _ hp.out.pos]]
  · refine ext fun γ => (Chart.coeff_sum_pow ..).trans ((frobeniusEquiv_symm_pow_p ..).trans (congrArg (ψ.coeff ·) ?_))
    ext i; simp [Nat.mod_add_div]

theorem isPBasis_iff_linearDet {φ : Fin d → MvPowerSeries (Fin d) k} : IsPBasis p φ ↔ linearDet φ ≠ 0 := by
  have h : IsPBasis p (X : Fin d → MvPowerSeries (Fin d) k) := isPBasis_X ..
  have e : linearDet φ = _ * linearDet X := h.linearDet_eq (.id k _) φ
  simp [h.iff_det k, e, isUnit_iff_constantCoeff]

end RamanujanBound.Formal
