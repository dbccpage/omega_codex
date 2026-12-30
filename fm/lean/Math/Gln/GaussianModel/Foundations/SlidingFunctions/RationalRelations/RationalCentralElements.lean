import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Classes

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Relations
open GaussianFoundations.Motives Systems Filter Topology Matrix Function Set
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {M : Coefs ℓ} {a a' : MotiveIndex S ι → ℂ}

variable (ℓ) in
class Rationality : Prop where
  out {M : Coefs ℓ} {x : Fin M.s → ℤ_[ℓ]} : M.Integral → (∀ i σ, ∀ᶠ g in 𝓝 1, M.form i (g * σ * g⁻¹) ⬝ᵥ x = M.form i σ ⬝ᵥ x) →
    (∀ o : Orbit M, IsAlgebraic ℚ (fn M o.i (x ·) o.σ)) → ∀ φ : ℚ_[ℓ] →+ ℚ, ∃ y, ∀ o : Orbit M, fn M o.i y o.σ = φ (fn M o.i (x ·) o.σ)

variable (M) in
structure Typed (𝔠 : M.TypeIndex → MotiveIndex S ι → ℂ) : Prop where
  of : M.IsModuleOfSystem S
  integral : M.Integral
  algebraic (i u) : IsIntegral ℚ (𝔠 i u)
  acts {x a} : BelongsToCentralElement₂ (0 : M.TypeIndex) x a → ∀ i, BelongsToCentralElement₂ i x (𝔠 i * a)

variable [Calculus] [IntegerFacts]

omit [Calculus] in
theorem typed_one (o : M.IsModuleOfSystem S) (t : M.t = 0) : Typed M (1 : M.TypeIndex → MotiveIndex S ι → ℂ) :=
  ⟨o, IntegerFacts.integral o t, fun _ _ => isIntegral_one, fun h i => by simpa [show i = 0 from Fin.ext (by simp only [Fin.val_zero]; omega)]⟩

omit [IntegerFacts] in
theorem Orbit.frobPow (b : Orbit M) (o : M.IsModuleOfSystem S) : S.FrobPow b.σ := (((Links.coefs_good o).1 b.good).frobPow b.frob).pow _

theorem exists_denominator (r : a ∈ rat S ι) : ∃ d : ℕ, d ≠ 0 ∧ ∀ u, IsIntegral ℤ ((d • a) u) := by
  choose d n i using fun u => ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (isIntegral_of_repr (repr_mem r) u).isAlgebraic).exists_integral_multiple
  refine ⟨(∏ u, d u).natAbs, Int.natAbs_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun u _ => n u), fun u => ?_⟩
  obtain ⟨c, e⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem d (Finset.mem_univ u))
  rw [← natCast_zsmul, e, mul_comm, mul_smul]
  exact (i u).zsmul c

theorem exists_typed (o : M.IsModuleOfSystem S) (r : a ∈ rat S ι) : ∃ (M' : Coefs ℓ) (𝔠 : _), Typed M' 𝔠 ∧ M'.s = M.s ∧ M'.t ≤ 1 ∧ 𝔠 0 = 1 ∧
    (∀ i, 𝔠 i ∈ rat S ι ∧ ∀ u, IsIntegral ℤ (𝔠 i u)) ∧ ∃ (i : _) (q : ℚ), a = q • 𝔠 i := by
  by_cases const : ∃ z : ℂ, a = z • 1
  · refine ⟨{M with t := 0, type := fun _ => M.type 0, independent := .of_subsingleton (ι := Fin 1) 0 (M.independent.ne_zero 0)}, 1,
      typed_one (by exact o) rfl, rfl, zero_le_one, rfl, fun _ => ⟨one_mem_rat, fun _ => isIntegral_one⟩, 0, ?_⟩
    obtain ⟨z, rfl⟩ := const
    by_cases e : (1 : MotiveIndex S ι → ℂ) = 0
    · simp [e]
    obtain ⟨j, n⟩ := not_forall.1 (mt (basis S ι).forall_coord_eq_zero_iff.1 e)
    obtain ⟨q, h⟩ := div_mem (repr_mem r j) (repr_mem one_mem_rat j)
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (by exact n)] at h
    exact ⟨q, h ▸ algebraMap_smul ℂ q _⟩
  obtain ⟨d, d0, int⟩ := exists_denominator r
  obtain ⟨x, is⟩ := exists_is o (repr_mem (nsmul_mem r d))
  obtain ⟨c, -, e, act⟩ := Links.exists_central (S := S) (x := fn M 0 x) ⟨(range_fn o).le ⟨x, rfl⟩,
    fun σ n => ι.injective (by simp [is σ, tr_off n]), fun g m σ => ι.injective (by rw [is, is]; exact (mem_inf _).2.2 g m σ)⟩
  choose b hb using fun u : MotiveIndex S ι => act ι _ u.mem
  have conv {y : Fin M.s → _} {a'} (h : BelongsToCentralElement₂ 0 y a') (σ) : ι (convolve c (fn M 0 y) σ) = (b * a') ⬝ᵥ tr S ι σ := by
    simp only [convolve, Finsupp.sum, map_sum, map_mul, h _, dotProduct, Finset.mul_sum]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun u _ => ?_)
    have := congr(a' u * mult k.fixingSubgroup (S.char ι) u * $(hb u) σ)
    rw [convolve, Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finset.mul_sum] at this
    exact (Finset.sum_congr rfl fun _ _ => by rw [tr]; ring).trans (this.trans (by simp only [tr, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring))
  obtain rfl : b = d • a := ext_tr fun _ σ _ _ => by rw [← is, ← e, ← mul_one b, ← conv (is_f o)]; congr 2; exact funext fun σ => (fn_coe ..).trans (o σ)
  obtain ⟨n, v, n0, hv⟩ := exists_multiple (ℓ := ℓ) (c.sum fun g t j => t * (M.form 0 g j : ℚ_[ℓ]))
  have key {y : Fin M.s → _} {a'} (h : BelongsToCentralElement₂ 0 y a') (σ) : ι (∑ j, ((v ᵥ* M.act σ) j : ℚ_[ℓ]) * y j) = (n • d • a * a') ⬝ᵥ tr S ι σ := by
    rw [smul_mul_assoc, smul_dotProduct, ← conv h, ← map_nsmul]
    congr 1
    have f (w : Fin M.s → ℤ_[ℓ]) : ∑ j, ((w ᵥ* M.act σ) j : ℚ_[ℓ]) * y j = (fun j => (w j : ℚ_[ℓ])) ⬝ᵥ (M.act σ).map (↑) *ᵥ y := by
      rw [dotProduct_mulVec]; simp [vecMul, dotProduct, PadicInt.coe_sum]; rfl
    rw [f, hv, smul_dotProduct, Finsupp.sum, sum_dotProduct]
    refine congrArg _ (Finset.sum_congr rfl fun g _ => (smul_dotProduct (c g) ..).trans ?_)
    simp [← f, fn_apply, Coefs.form]
  have ind : LinearIndependent ℤ_[ℓ] ![M.type 0, v] := LinearIndependent.pair_iff.2 fun s t h => by
    obtain rfl | t0 := eq_or_ne t 0
    · simpa [M.independent.ne_zero 0] using h
    have : ι s • 1 + ι t • n • d • a = 0 := ext_tr fun _ σ _ _ => by
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, ← mul_one (n • d • a), ← key (is_f o), ← is_f o, zero_dotProduct]
      have := congr(ι (($h ᵥ* M.act σ) ⬝ᵥ M.f : ℤ_[ℓ]))
      simp only [add_vecMul, smul_vecMul, add_dotProduct, smul_dotProduct] at this
      simpa [dotProduct, PadicInt.coe_sum, fn_apply, Coefs.form] using this
    refine (const ⟨-ι s / (ι t * n * d), funext fun u => ?_⟩).elim
    have e := congrFun this u
    have : ι t ≠ 0 := by simpa
    simp at e ⊢
    field_simp
    linear_combination e
  let M' : Coefs ℓ := {M with t := 1, type := ![M.type 0, v], independent := ind}
  let 𝔠 : Fin 2 → _ := ![1, n • d • a]
  have acts {y : Fin M.s → _} {a'} (h : BelongsToCentralElement₂ 0 y a') : ∀ i, BelongsToCentralElement₂ (M := M') i y (𝔠 i * a') := Fin.forall_fin_two.2 ⟨fun σ => (h σ).trans (by simp [𝔠]), key h⟩
  have good : ∀ i, 𝔠 i ∈ rat S ι ∧ ∀ u, IsIntegral ℤ (𝔠 i u) :=
    Fin.forall_fin_two.2 ⟨⟨one_mem_rat, fun _ => isIntegral_one⟩, nsmul_mem (nsmul_mem r d) n, fun u => (int u).nsmul n⟩
  exact ⟨M', 𝔠, ⟨o, IntegerFacts.integral_of (M := M') (S := S) o (intClass (M := M') (a := 𝔠) o (by simpa only [mul_one] using acts (is_f o))
    (good · |>.1) (good · |>.2)).1, fun i u => ((good i).2 u).tower_top, acts⟩, rfl, le_rfl, rfl, good, (1 : Fin 2), (n * d : ℚ)⁻¹,
      by ext; simp [𝔠, Rat.smul_def]; field_simp⟩

variable [Rationality ℓ]

theorem Typed.mul_mem {𝔠} (t : Typed M 𝔠) (h : ∀ j, (basis S ι).repr a j ∈ (⊥ : IntermediateField ℚ ℂ)) (i) : 𝔠 i * a ∈ rat S ι := by
  obtain ⟨x₀, is⟩ := exists_is t.of h
  obtain ⟨n, x, n0, e⟩ := exists_multiple x₀
  replace is := e ▸ is.nsmul n
  have all := t.acts is
  obtain ⟨φ, l⟩ := (Algebra.linearMap ℚ ℚ_[ℓ]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have conj (i σ) {g} (m : g ∈ k.fixingSubgroup) : fn M i (x ·) (g * σ * g⁻¹) = fn M i (x ·) σ := ι.injective (by rw [all, all, tr_conj m])
  obtain ⟨y, hy⟩ := Rationality.out (x := x) t.integral (fun i σ => mem_of_superset (k.fixingSubgroup_isOpen.mem_nhds (one_mem _)) fun g m =>
    Subtype.ext (by simpa only [fn_coe] using conj i σ m)) (fun b => ((isIntegral_algHom_iff ι.toRatAlgHom ι.injective).1 (by
      rw [RingHom.toRatAlgHom_apply, all]
      exact .sum _ fun u _ => ((t.algebraic _ u).mul ((isIntegral_of_repr h u).nsmul n)).mul (isIntegral_tr (b.frobPow t.of) u).tower_top)).isAlgebraic) φ
  have hy' (b : Orbit M) : fn M 0 y b.σ = φ (fn M 0 (x ·) b.σ) := hy {b with i := 0}
  obtain ⟨a', is'⟩ := exists_central_of_orbits (ι := ι) (x := y) t.of fun b _ =>
    ⟨fun m => by simp [hy', show fn M 0 (x ·) b.σ = 0 by simpa [tr_off m] using is b.σ],
      fun g m => by rw [hy', ← conj _ _ m, Orbit.σ, ← conj_pow]; exact hy' {b with F := _, frob := b.frob.conj g}⟩
  obtain rfl : a' = n • a := (basis S ι).ext_elem fun j => by
    obtain ⟨p, σ, g, f, r⟩ := basis_spec j
    obtain ⟨q, hq : (q : ℂ) = _⟩ := nsmul_mem (h j) n
    have e : fn M 0 (x ·) σ = q := ι.injective (by rw [is, map_ratCast, hq, r, smul_dotProduct])
    have := hy' ⟨⟨p, g.prime⟩, σ, (Links.coefs_good t.of).2 g, f, 0, 1⟩
    simp only [Orbit.σ, pow_one] at this
    rw [r, r, ← is, ← is', this, e]
    exact congr(ι ($l q : ℚ))
  obtain rfl := fn_injective (funext fun σ => ι.injective ((is' σ).trans (is σ).symm))
  rintro σ ⟨p, F, j, g, f, e⟩
  have := congrArg ι (hy ⟨⟨p, g.prime⟩, F, (Links.coefs_good t.of).2 g, f, i, j⟩)
  rw [all, mul_smul_comm, smul_dotProduct, map_ratCast, nsmul_eq_mul, ← eq_inv_mul_iff_mul_eq₀ (by simpa)] at this
  rw [tr_eq g e, this]
  exact MulMemClass.mul_mem (inv_mem (natCast_mem ..)) (SubfieldClass.ratCast_mem ..)

omit [IntegerFacts] [Rationality ℓ] in
theorem MotiveIndex.exists_coefs (u : MotiveIndex S ι) : ∃ M : Coefs ℓ, M.IsModuleOfSystem S ∧ M.t = 0 := Links.exists_coefs <| Nat.pos_of_ne_zero fun z => by
  simpa [(S.isChar ι).eq_zero_of_dim (by simpa)] using u.mem

theorem basis_mem (j) : basis S ι j ∈ rat S ι := by
  classical
  obtain ⟨M, o, t⟩ := j.exists_coefs
  simpa using (typed_one o t).mul_mem (a := basis S ι j) (fun i => by simp [Finsupp.single_apply, apply_ite]) 0

theorem mul_mem_rat (h : a ∈ rat S ι) (h' : a' ∈ rat S ι) : a * a' ∈ rat S ι := by
  obtain _ | ⟨⟨u⟩⟩ := isEmpty_or_nonempty (MotiveIndex S ι)
  · exact Subsingleton.elim a (a * a') ▸ h
  obtain ⟨M, 𝔠, t, -, -, -, -, i, q, rfl⟩ := exists_typed u.exists_coefs.choose_spec.1 h
  exact smul_mul_assoc q _ a' ▸ Submodule.smul_mem _ q (t.mul_mem (repr_mem h') i)

end GaussianFoundations.SlidingFunctions.Relations
