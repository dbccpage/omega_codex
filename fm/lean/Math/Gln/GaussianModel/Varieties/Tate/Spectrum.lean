import Gln.GaussianModel.Varieties.Statement.WeilCohomology
import Gln.GaussianModel.Varieties.Statement.Classical
import Gln.GaussianModel.Varieties.Tate.EulerProduct
import Gln.GaussianModel.Cohomology.Weil.Spectrum

noncomputable section

namespace GaussianVarieties.Statement.EquivariantWeilCohomology
open Filter Topology Module Finset GaussianFoundations.Laurent GaussianCohomology.Weil GaussianVarieties.Tate

variable {F R Z : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {γ : Germs F R} [Group Z] [TopologicalSpace Z]

section
variable {modulus : Z → ℝ} {σ φ} (T : EquivariantWeilCohomology γ modulus σ φ) (X : Factor) {j p : ℕ} {z z' : Z} {a : ℂ}

def spec (j : ℕ) (z : Z) : Multiset ℂ := (T.on X j z).charpoly.roots

def rep (j : ℕ) : Representation ℂ Z (T.deg X j) := ⟨⟨T.on X j, by ext; simp [on]⟩, fun _ _ => by ext; simp [on]; rfl⟩

theorem trace_pow (m : ℕ) : (T.on X j (z ^ m)).trace ℂ _ = powerSum (T.spec X j z) m :=
  (congrArg _ (map_pow (T.rep X j) z m)).trans (trace_pow_complex ..)

theorem deg_eq_bot (l : 2 * X.d < j) : T.deg X j = ⊥ := (Submodule.eq_bot_iff _).2 fun x m => T.poincare x <|
  DirectSum.Decomposition.inductionOn (T.deg X) (by simp) (fun y => T.integral_eq_zero (SetLike.mul_mem_graded m y.2) (by omega)) (by simp +contextual [mul_add])

theorem continuous_dual (f : Dual ℂ (T.H X)) (x) : Continuous fun z => f (T.act z x) := by
  obtain ⟨y, rfl⟩ := (LinearMap.flip_surjective_iff₁ (B := (LinearMap.mul ℂ (T.H X)).compr₂ T.integral)).2
    ((injective_iff_map_eq_zero _).2 fun x h => T.poincare x (LinearMap.congr_fun h)) f
  exact T.continuous x y

variable {T X}

theorem norm_spec (m : a ∈ T.spec X j z) : ‖a‖ ^ 2 = modulus z ^ j := by
  obtain ⟨x, h⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly ..).2 (Polynomial.isRoot_of_mem_roots m)).exists_hasEigenvector
  obtain ⟨n, e, u⟩ := T.unitary X j
  simpa [show T.act z x.1 = a • x.1 from congr($(h.apply_eq_smul).1), norm_smul, mul_pow, h.2] using u z x x.2

variable (prime : p.Prime) (c : T.Counts X p z) (e : modulus z = p)
include prime c

theorem Counts.powerSum_eq {m : ℕ} (n : m ≠ 0) : have := Fact.mk prime
    (X.points (GaloisField p m)).ncard = ∑ j ∈ range (2 * X.d + 1), (-1) ^ j * powerSum (T.spec X j z) m := by
  have := Fact.mk prime
  simpa only [trace_pow] using c _ m (GaloisField.card p m n)

include e

theorem Counts.spec_eq (c' : T.Counts X p z') (e' : modulus z' = p) : T.spec X j z = T.spec X j z' := by
  obtain l | l := lt_or_ge (2 * X.d) j
  · have (z : Z) : T.spec X j z = 0 := Multiset.card_eq_zero.1 <| Nat.le_zero.1 <| (Polynomial.card_roots' _).trans_eq <|
      (LinearMap.charpoly_natDegree _).trans (Submodule.finrank_eq_zero.2 (T.deg_eq_bot X l))
    rw [this, this]
  ext a
  by_cases h : ‖a‖ ^ 2 = p ^ j
  on_goal 2 => rw [Multiset.count_eq_zero.2 (mt norm_spec (e ▸ h)), Multiset.count_eq_zero.2 (mt norm_spec (e' ▸ h))]
  obtain ⟨n, b, H⟩ := exists_isolate (∑ i ∈ range (2 * X.d + 1), (T.spec X i z + T.spec X i z')) a
  have (y : Z) (o : y = z ∨ y = z') : (-1) ^ j * ((T.spec X j y).count a * a ^ 1) = ∑ k ∈ range n, (∑ i ∈ range (2 * X.d + 1), (-1) ^ i * powerSum (T.spec X i y) (k + 1)) * b k := by
    simp only [sum_mul, mul_assoc]
    rw [sum_comm, sum_congr rfl fun i m => by rw [← mul_sum, ← H _ fun x h => Multiset.mem_sum.2 ⟨i, m, by aesop⟩], sum_eq_single_of_mem j (by simpa)]
    intro i _ n
    rw [Multiset.count_eq_zero.2 fun m => n (Nat.pow_right_injective prime.two_le ?_)]; simp
    exact_mod_cast (show modulus y = p by aesop) ▸ (norm_spec m).symm.trans h
  have a0 : a ≠ 0 := by rintro rfl; simpa [prime.ne_zero] using h.symm
  simpa [a0] using ((this z (.inl rfl)).trans (sum_congr rfl fun k _ => by
    rw [← c.powerSum_eq prime k.succ_ne_zero, c'.powerSum_eq prime k.succ_ne_zero])).trans (this z' (.inr rfl)).symm

theorem Counts.isIntegral (m : a ∈ T.spec X j z) (l : j ≤ 2 * X.d) : IsIntegral ℤ a := by
  let s (P : ℕ → Prop) [DecidablePred P] := ∑ i ∈ range (2 * X.d + 1) with P i, T.spec X i z
  have : GaussianCohomology.Weil.Counts (s Even) (s (¬Even ·)) := by
    refine ⟨fun a m n => ?_, fun r => ?_⟩
    · obtain ⟨⟨i, hi, m⟩, k, hk, n⟩ := And.intro (Multiset.mem_sum.1 m) (Multiset.mem_sum.1 n)
      obtain rfl : i = k := Nat.pow_right_injective prime.two_le (by exact_mod_cast e ▸ (norm_spec m).symm.trans (norm_spec n))
      grind
    obtain rfl | n := eq_or_ne r 0
    · exact ⟨(s Even).card - (s (¬Even ·)).card, by simp [powerSum]⟩
    have (t : Finset ℕ) : powerSum (∑ i ∈ t, T.spec X i z) r = ∑ i ∈ t, powerSum (T.spec X i z) r := by induction t using Finset.induction <;> simp_all
    exact ⟨(_ : ℕ), .trans (by simp [s, this, neg_one_pow_eq_ite, sum_ite, sub_eq_add_neg]) ((Int.cast_natCast _).trans (c.powerSum_eq prime n)).symm⟩
  by_cases h : Even j
  exacts [this.isIntegral (Multiset.mem_sum.2 ⟨j, by grind, m⟩), this.symm.isIntegral (Multiset.mem_sum.2 ⟨j, by grind, m⟩)]

end

variable {G : Type} [Group G] [TopologicalSpace G] {σ φ} (T : EquivariantWeilCohomology γ (fun z : Multiplicative ℝ × G => z.1.toAdd.exp) σ φ) (X : Factor) (j : ℕ)

theorem exists_unitary : ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (U : Representation ℂ (Multiplicative ℝ × G) V) (e : V ≃ₗ[ℂ] T.deg X j),
    (∀ v, Continuous (U · v)) ∧ (∀ z v, ‖U z v‖ = ‖v‖) ∧ ∀ z v, T.on X j z (e v) = Complex.exp (z.1.toAdd * (j / 2)) • e (U z v) := by
  obtain ⟨n, f, u⟩ := T.unitary X j
  let e := f.submoduleMap (T.deg X j)
  refine ⟨(T.deg X j).map f.toLinearMap, inferInstance, inferInstance, ⟨⟨fun z => (Complex.exp (z.1.toAdd * (j / 2)))⁻¹ • e.conjAlgEquiv ℂ (T.rep X j z), by simp⟩, fun y z => ?_⟩, e.symm, fun v => ?_, fun z => e.surjective.forall.2 fun v => ?_, ?_⟩
  · dsimp only; rw [smul_mul_smul_comm, map_mul, map_mul, ← mul_inv, ← Complex.exp_add]; simp [add_mul]
  · exact .smul (.inv₀ (by have := @continuous_toAdd ℝ _; fun_prop) (by simp)) <| continuous_induced_rng.2 <| continuous_induced_rng.2 <| continuous_pi fun i =>
      T.continuous_dual X (EuclideanSpace.projₗ i ∘ₗ f.toLinearMap) (e.symm v)
  · have : ‖e (T.rep X j z v)‖ = (z.1.toAdd * (j / 2)).exp * ‖e v‖ := (sq_eq_sq₀ (by positivity) (by positivity)).1 <| (u z v v.2).trans <| by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    simp [norm_smul, Complex.norm_exp, LinearEquiv.conjAlgEquiv_apply, this, -AddSubgroupClass.coe_norm]
  · simp [LinearEquiv.conjAlgEquiv_apply, rep]

set_option maxHeartbeats 800000 in
theorem exists_riemann : ∃ (A : Type) (_ : NormedRing A) (_ : NormedAlgebra ℝ A) (ρ : G →* A), Continuous ρ ∧ ∀ (N : ℕ) (g : ℕ → G),
    (∀ᶠ p : ℕ in atTop, p.Prime → T.Counts X p (.ofAdd (Real.log p), g p)) → (∀ n (π : G →ₜ* Matrix (Fin n) (Fin n) ℂ), (∀ k ∈ ρ.ker, π k = 1) →
      ∃ F, GaussianFoundations.Statement.IsLFunction (fun p => π (g p)⁻¹) N (finrank ℂ ↥(⨅ x, LinearMap.ker (π x - 1).toLin')) F) →
    ∀ θ : ℕ → Multiplicative ℝ × G, (∀ᶠ p in atTop, p.Prime → (θ p).1.toAdd.exp = p ∧ T.Counts X p (θ p)) →
      ∀ᶠ N in atTop, Riemann (fun p => T.spec X j (θ p)) N j (finrank ℂ ↥(T.fixed X ⊓ T.deg X j)) := by
  obtain ⟨V, _, _, U, e, c, u, h⟩ := T.exists_unitary X j
  have := e.symm.finiteDimensional
  let ρ := (End.toContinuousLinearMap (𝕜 := ℂ) V).toMonoidHom.comp (U.comp (.inr ..))
  refine ⟨V →L[ℂ] V, inferInstance, inferInstance, ρ, continuous_clm_apply.2 fun v => (c v).comp (.prodMk_right 1), fun N g C H θ C' => ?_⟩
  have log {p : ℕ} (i : p.Prime) : (Real.log p).exp = p := Real.exp_log (Nat.cast_pos.2 i.pos)
  have frob {p : ℕ} (i : p.Prime) (v) : T.on X j (.ofAdd (Real.log p), g p) (e v) = (p : ℂ) ^ (j / 2 : ℂ) • e (U (.ofAdd (Real.log p), g p) v) := by
    simp [h, Complex.cpow_def, i.ne_zero]
  have a : Algebraic U ρ.ker g := ⟨c, u, fun k m v => congr($m v), C.mono fun p C i a v n k => by
    have := (C i).isIntegral i (log i) (j := j) (a := (p : ℂ) ^ (j / 2 : ℂ) * a) ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).2 <|
      (End.hasEigenvalue_iff_isRoot_charpoly ..).1 <| End.hasEigenvalue_of_hasEigenvector (x := e v) ⟨by simp [frob i, k, mul_smul], by simpa⟩)
        (not_lt.1 fun l => n (by simpa using (T.deg_eq_bot X l).le (e v).2))
    refine .of_mul (by simp [i.ne_zero]) (.of_pow two_pos ?_) (this.tower_top (A := ℚ)).isAlgebraic
    simpa [← Complex.cpow_mul_nat] using (isAlgebraic_natCast (R := ℚ) (A := ℂ) p).pow j⟩
  rw [show T.fixed X ⊓ T.deg X j = ((Tate.fixed U).map e.toLinearMap).map (T.deg X j).subtype from ?_, Submodule.finrank_map_subtype_eq, e.finrank_map_eq]
  on_goal 2 =>
    rw [inf_comm, ← Submodule.map_comap_subtype]
    refine congrArg _ (SetLike.ext (e.surjective.forall.2 fun v => ?_))
    have (z : _ × G) : T.act z (e v).1 = e v ↔ T.on X j z (e v) = e v := Subtype.val_inj (a := T.on X j z (e v))
    simp [EquivariantWeilCohomology.fixed, this, h, forall_comm (α := G)]
  filter_upwards [a.eventually_euler H, eventually_forall_ge_atTop.2 (C.and C')] with M ⟨L, E⟩ C
  refine ⟨fun s => L (s - j / 2), fun s l => ((E.2 _ (by simpa using l)).comp s (differentiableAt_id.sub_const _)).differentiableWithinAt,
    fun s l z => by have := E.3 _ (by simpa) z; simp at this; linarith, fun s l => ?_⟩
  rw [← sub_sub]
  refine (E.1 (s - j / 2) (by simp; linarith)).congr_fun fun ⟨p, i, m⟩ => ?_
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.ne_zero
  rw [Multiset.prod_map_inv, inv_inj]
  beta_reduce
  rw [← ((C p m).1 i).spec_eq i (log i) ((C p m).2 i).2 ((C p m).2 i).1, factor, ← LinearMap.det_conj _ e,
    show e.toLinearMap ∘ₗ _ = (p : ℂ) ^ (-s) • (algebraMap ℂ _ ((p : ℂ) ^ s) - T.on X j (.ofAdd (Real.log p), g p)) from
      LinearMap.ext (e.surjective.forall.2 fun v => by simp [frob i, smul_sub, smul_smul, ← Complex.cpow_add _ _ p0, neg_add_eq_sub]),
    LinearMap.det_smul, ← LinearMap.eval_charpoly, (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (LinearMap.charpoly_monic _),
    ← (T.on X j (.ofAdd (Real.log p), g p)).charpoly_natDegree, ← IsAlgClosed.card_roots_eq_natDegree, ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
  simp only [spec, mul_sub, ← Complex.cpow_add _ _ p0]; simp [mul_comm]

end GaussianVarieties.Statement.EquivariantWeilCohomology
