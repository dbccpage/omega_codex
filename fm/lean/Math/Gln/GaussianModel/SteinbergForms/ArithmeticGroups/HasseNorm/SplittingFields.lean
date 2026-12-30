import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.Main
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.InertPrimes
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.SplittingCriterion
import Mathlib.NumberTheory.RamificationInertia.Valuation

noncomputable section
namespace SteinbergForms.Hasse
open NumberField IsDedekindDomain TensorProduct Function
open GaussianFoundations.Ideles hiding ord
set_option linter.unusedSectionVars false

variable {F K M : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [Field M] [NumberField M] [Algebra F M] [IsGalois F M]
  {p n : ℕ} [prime : Fact p.Prime] {σ : Gal(M/F)} {a : F}

abbrev localDegree (F : Type) [Field F] [Algebra F K] (w : Place K) : ℕ := w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F)

section
variable (v : Place F) (w : Place K) [o : w.asIdeal.LiesOver v.asIdeal]

theorem ord_over (a : F) : ord w (algebraMap F K a) = w.asIdeal.ramificationIdx (𝓞 F) * ord v a := by
  rw [ord, ← HeightOneSpectrum.valuation_liesOver K v w, Ideal.ramificationIdx'_eq_ramificationIdx _ _ v.ne_bot]; simp [ord]

theorem norm_over (a : F) : ‖algebraMap K (w.adicCompletion K) (algebraMap F K a)‖ = ‖algebraMap F (v.adicCompletion F) a‖ ^ localDegree F w := by
  obtain rfl | z := eq_or_ne a 0
  · simp only [map_zero, norm_zero]; exact (zero_pow (mul_pos (Ideal.ramificationIdx_pos ..) (Ideal.inertiaDeg_pos ..)).ne').symm
  rw [norm_eq z, norm_eq (by simpa), ord_over v, pnorm, ← Ideal.absNorm_pow_inertiaDeg v.asIdeal, Nat.cast_pow]
  simp only [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring

variable {L : Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (i : M →+* L) {ρ : Gal(L/K) →* Gal(M/F)} (inj : Injective ρ)
  (c : ∀ g x, i (ρ g x) = g (i x)) (t : ∀ a, i (algebraMap F M a) = algebraMap K L (algebraMap F K a))
include inj c t

theorem exists_norm_eq_norm (x : M) : ∃ y : L, Algebra.norm K y = algebraMap F K (Algebra.norm F x) := by
  classical
  obtain ⟨T, b, -⟩ := ρ.range.exists_isComplement_right 1
  refine ⟨∏ g : T, i (g.1 x), (algebraMap K L).injective ?_⟩
  rw [← t, Algebra.norm_eq_prod_automorphisms, Algebra.norm_eq_prod_automorphisms, map_prod, ← Bijective.prod_comp b, Fintype.prod_prod_type]
  refine Finset.prod_equiv (MonoidHom.ofInjective inj).toEquiv (fun _ => iff_of_true (Finset.mem_univ _) (@Finset.mem_univ _ (_) _)) fun g _ => ?_
  simp only [map_prod, ← c]; rfl

theorem IsNorm.extend (h : IsNormAt M v a) (z : a ≠ 0) : IsNormAt L w (algebraMap F K a) := by
  obtain ⟨ε, pos, k⟩ := exists_radius L w
  have p (v : Place F) := norm_pos_iff.2 ((map_ne_zero (algebraMap F (v.adicCompletion F))).2 z)
  obtain ⟨x, l⟩ := exists_norm_near (K := M) (b := a) (Set.finite_singleton v) (by rintro _ rfl; exact h) fun v => mul_pos (lt_min pos one_pos) (p v)
  replace l : ‖algebraMap F (v.adicCompletion F) (Algebra.norm F x / a - 1)‖ < min ε 1 := by
    rw [div_sub_one z, map_div₀, norm_div, div_lt_iff₀ (p v), map_sub]; exact l v rfl
  rw [lt_min_iff] at l
  have x0 : Algebra.norm F x ≠ 0 := fun e => l.2.ne (by simp only [e, zero_div, zero_sub, map_neg, map_one, norm_neg, norm_one])
  obtain ⟨y, e⟩ := exists_norm_eq_norm i inj c t x
  have := (IsNorm.norm y).div (k (algebraMap F K (Algebra.norm F x / a)) (by
    rw [← map_one (algebraMap K _), ← map_one (algebraMap F K), ← map_sub, ← map_sub, norm_over v]
    exact (pow_le_of_le_one (norm_nonneg _) l.2.le (mul_pos (Ideal.ramificationIdx_pos ..) (Ideal.inertiaDeg_pos ..)).ne').trans_lt l.1))
  rwa [e, ← map_div₀, div_div_cancel₀ x0] at this

theorem IsFrobenius.extend (h : IsFrobenius p σ) (m : (p : 𝓞 F) ∈ v.asIdeal) (d : σ ^ localDegree F w = 1) : IsNormAt L w (algebraMap F K a) := by
  let j := RingOfIntegers.mapRingHom i
  have lies (Q : Ideal (𝓞 L)) [Q.LiesOver w.asIdeal] : (Q.comap j).LiesOver v.asIdeal := ⟨Ideal.ext fun x => by
    rw [Ideal.mem_of_liesOver w.asIdeal, Ideal.mem_of_liesOver Q]; exact iff_of_eq (congrArg (· ∈ Q) (RingOfIntegers.ext (t x).symm))⟩
  have key (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver w.asIdeal] (g : Gal(L/K)) (k : ∀ x, g • j x - j x ∈ Q) : g = 1 :=
    have := lies Q
    (map_eq_one_iff ρ inj).1 <| h.unramified m (Q.comap j) (.of_liesOver_isMaximal _ v.asIdeal) this _ fun x => by
      rw [Ideal.mem_comap, map_sub, show j (ρ g • x) = g • j x from RingOfIntegers.ext (c g x)]; exact k x
  refine Unramified.isNorm (fun Q _ _ g k => key Q g fun _ => k _) ?_
  rw [ord_over v]; refine Dvd.dvd.mul_right (Int.natCast_dvd_natCast.2 ?_) _
  unfold localDegree at d
  generalize w.asIdeal.ramificationIdx (𝓞 F) = e at *
  obtain ⟨Q, _, u⟩ := w.asIdeal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L)
  obtain ⟨g, k⟩ := GaussianFoundations.Artin.exists_frob K Q
  rw [GaussianFoundations.Artin.frob_iff, ← u.1] at k
  have pw (e : ℕ) (x) : Ideal.Quotient.mk Q (g ^ e • x) = Ideal.Quotient.mk Q (x ^ pnorm w ^ e) := by
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ', mul_smul, Ideal.Quotient.eq.2 (k _), map_pow, ih, ← map_pow, ← pow_mul, pow_succ]
  have one := key Q (g ^ e) fun x => by
    have := lies Q
    have := h.pow_mem (P := Q.comap j) (by simpa using (Ideal.mem_of_liesOver (Q.comap j) _ _).1 m) (e * w.asIdeal.inertiaDeg (𝓞 F)) x
    rw [d, one_smul, pow_mul', ← h.pnorm_eq m, Ideal.absNorm_pow_inertiaDeg, Ideal.mem_comap, map_sub, map_pow] at this
    rw [← Ideal.Quotient.eq, pw, Ideal.Quotient.eq.2 this]
  have l := one_lt_pnorm w
  have := absNorm_sub_dvd (P := Q) (pow_ne_zero e l.ne_bot) fun x => Ideal.Quotient.eq.1 (by simpa only [one, one_smul] using pw e x)
  rw [← Ideal.absNorm_pow_inertiaDeg w.asIdeal, ← Hasse.deg_eq (v := w), ← Nat.gcd_eq_left_iff_dvd, Nat.pow_sub_one_gcd_pow_sub_one] at this
  exact Nat.gcd_eq_left_iff_dvd.1 (Nat.pow_right_injective l (Nat.sub_one_cancel (pow_pos l.pos _) (pow_pos l.pos _) this))

end

theorem isNorm_of_degrees [IsTotallyComplex F] (g : Generates σ n) (f : IsFrobenius p σ) (z : a ≠ 0)
    (h : ∀ (v : Place F) (w : Place K), w.asIdeal.LiesOver v.asIdeal → IsNormAt M v a ∨ (p : 𝓞 F) ∈ v.asIdeal ∧ n ∣ localDegree F w) : IsNorm M K a := by
  obtain ⟨L, _, _, φ, s⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (φ : K ⊗[F] M →ₐ[K] L), Surjective φ :=
    have ⟨m, _⟩ := Ideal.exists_maximal (K ⊗[F] M)
    ⟨_, Ideal.Quotient.field m, _, Ideal.Quotient.mkₐ K m, Ideal.Quotient.mk_surjective⟩
  have := Module.Finite.of_surjective φ.toLinearMap s
  have := NumberField.of_module_finite K L
  let : Algebra F L := .compHom L (algebraMap F K)
  have : IsScalarTower F K L := .of_algebraMap_eq' rfl
  let i : M →ₐ[F] L := (φ.restrictScalars F).comp Algebra.TensorProduct.includeRight
  have top : Algebra.adjoin K (.range i) = ⊤ := Algebra.eq_top_iff.2 <| s.forall.2 fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul r x => rw [tmul_eq_smul_one_tmul, map_smul]; exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (R := K) (Set.mem_range_self (f := i) x)) _
    | add _ _ a b => rw [map_add]; exact add_mem a b
  have : Normal K L := normal_iff.2 fun x => ⟨.of_finite _ _, IntermediateField.splits_of_mem_adjoin K L (S := .range i) (Set.forall_mem_range.2 fun y =>
    ⟨.of_finite _ _, ((IsIntegral.of_finite F y).map i).minpoly_splits_tower_top (by
      rw [minpoly.algHom_eq i i.injective]; exact (IsGalois.splits F y).of_algHom i)⟩) (IntermediateField.algebra_adjoin_le_adjoin _ _ (top.ge trivial))⟩
  have : IsGalois K L := {}
  obtain ⟨ρ, c⟩ : ∃ ρ : Gal(L/K) →* Gal(M/F), ∀ g x, i (ρ g x) = g (i x) :=
    let := i.toRingHom.toAlgebra
    ⟨(AlgEquiv.restrictNormalHom M).comp (MulSemiringAction.toAlgAut Gal(L/K) F L), fun g => (g.restrictScalars F).restrictNormal_commutes M⟩
  have inj : Injective ρ := fun g h e => AlgEquiv.coe_toAlgHom_injective (AlgHom.ext_of_adjoin_eq_top top (Set.forall_mem_range.2 fun x => by simp [← c, e]))
  have := g.isCyclic
  have := isCyclic_of_injective ρ inj
  have := isTotallyComplex_of_algebra F K
  obtain ⟨x, e⟩ := exists_norm (K := L) (b := algebraMap F K a) fun w => by
    obtain ⟨v, o⟩ : ∃ v : Place F, w.asIdeal.LiesOver v.asIdeal := ⟨⟨w.asIdeal.under _, inferInstance, NeZero.ne _⟩, ⟨rfl⟩⟩
    obtain k | ⟨m, d⟩ := h v w o
    · exact k.extend v w i.toRingHom inj c i.commutes z
    · exact f.extend v w i.toRingHom inj c i.commutes m (orderOf_dvd_iff_pow_eq_one.1 (g.2 ▸ d))
  exact isNorm_of_surjective φ s e

end SteinbergForms.Hasse
