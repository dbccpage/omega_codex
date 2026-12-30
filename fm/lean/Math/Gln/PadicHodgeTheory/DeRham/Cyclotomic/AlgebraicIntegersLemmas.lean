import Gln.PadicHodgeTheory.DeRham.PeriodRings.Defs

noncomputable section

namespace DeRhamLocal.PadicAlgClosureIntegers

open Polynomial Filter Topology

variable {p : ℕ} [Fact p.Prime]

theorem norm_p : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]

theorem mem_iff {x : PadicAlgCl p} : x ∈ integralClosure ℤ_[p] (PadicAlgCl p) ↔ ‖x‖ ≤ 1 := by
  have hx : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  change IsIntegral ℤ_[p] x ↔ spectralValue (minpoly ℚ_[p] x) ≤ 1
  rw [spectralValue_le_one_iff (minpoly.monic hx)]
  constructor
  · intro h n
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] h, coeff_map]
    exact ((minpoly ℤ_[p] x).coeff n).2
  · intro h
    have hl : minpoly ℚ_[p] x ∈ lifts (algebraMap ℤ_[p] ℚ_[p]) :=
      (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, h n⟩, rfl⟩
    obtain ⟨q, hq, -, hm⟩ := lifts_and_degree_eq_and_monic hl (minpoly.monic hx)
    refine ⟨q, hm, ?_⟩
    have := minpoly.aeval ℚ_[p] x
    rw [← hq, aeval_map_algebraMap] at this
    exact this

theorem norm_gal (g : PadicAbsoluteGaloisGroup₃ p) (x : PadicAlgCl p) : ‖g x‖ = ‖x‖ :=
  (spectralNorm_eq_of_equiv g x).symm

theorem exists_near (c : ℂ_[p]) {η : ℝ} (pos : 0 < η) : ∃ x : PadicAlgCl p, ‖c - (x : ℂ_[p])‖ < η := by
  obtain ⟨x, hx⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt c pos
  exact ⟨x, by rwa [dist_eq_norm] at hx⟩

theorem exists_norm_eq {x : PadicAlgCl p} (h : x ≠ 0) : ∃ a : ℚ, ‖x‖ = (p : ℝ)⁻¹ ^ (a : ℝ) := by
  have hx : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have h0 := minpoly.coeff_zero_ne_zero hx h
  have e := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow ℚ_[p] (PadicAlgCl p) x
  rw [PadicAlgCl.spectralNorm_eq, Padic.norm_eq_zpow_neg_valuation h0] at e
  refine ⟨(((minpoly ℚ_[p] x).coeff 0).valuation : ℚ) * (1 / (minpoly ℚ_[p] x).natDegree), ?_⟩
  have hq : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  push_cast
  rw [e, Real.rpow_mul hq, Real.rpow_intCast, inv_zpow']

theorem splits {P : (PadicAlgClIntegers₃ p)[X]} (h : P.Monic) : P.Splits := by
  refine Splits.of_splits_map_of_injective (i := algebraMap (PadicAlgClIntegers₃ p) (PadicAlgCl p))
    Subtype.val_injective (IsAlgClosed.splits _) fun a ha => ?_
  have h1 : IsIntegral (PadicAlgClIntegers₃ p) a := ⟨P, h, by
    have := (isRoot_of_mem_roots ha).eq_zero
    rwa [eval_map] at this⟩
  exact ⟨⟨a, isIntegral_trans (A := PadicAlgClIntegers₃ p) a h1⟩, rfl⟩

theorem exists_root (a : PadicAlgClIntegers₃ p) {n : ℕ} (hn : 0 < n) : ∃ z : PadicAlgClIntegers₃ p, z ^ n = a := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : PadicAlgCl p) hn
  have hi : IsIntegral ℤ_[p] z := IsIntegral.of_pow hn (by rw [hz]; exact a.2)
  exact ⟨⟨z, hi⟩, Subtype.ext hz⟩

theorem finite_orbit (a : PadicAlgClIntegers₃ p) : (MulAction.orbit (PadicAbsoluteGaloisGroup₃ p) a).Finite := by
  have hx : IsIntegral ℚ_[p] (a : PadicAlgCl p) := Algebra.IsIntegral.isIntegral _
  refine ((rootSet_finite (minpoly ℚ_[p] (a : PadicAlgCl p)) (PadicAlgCl p)).preimage
    (f := Subtype.val) Subtype.val_injective.injOn).subset ?_
  rintro _ ⟨g, rfl⟩
  refine (mem_rootSet_of_ne (minpoly.ne_zero hx)).2 ?_
  exact minpoly.aeval_algHom _ g.toAlgHom _

theorem stab_nhds (S : Finset (PadicAlgClIntegers₃ p)) : {g : PadicAbsoluteGaloisGroup₃ p | ∀ a ∈ S, g • a = a} ∈ 𝓝 (1 : PadicAbsoluteGaloisGroup₃ p) := by
  refine (Filter.eventually_all_finset S).2 fun a _ => ?_
  have h := (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) (a : PadicAlgCl p)).mem_nhds
    (MulAction.stabilizer (PadicAbsoluteGaloisGroup₃ p) (a : PadicAlgCl p)).one_mem
  filter_upwards [h] with g hg
  exact Subtype.ext hg

theorem exists_scale (x : PadicAlgCl p) : ∃ (k : ℕ) (a : PadicAlgClIntegers₃ p), (a : PadicAlgCl p) = (p : PadicAlgCl p) ^ k * x := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖x‖ hp
  refine ⟨k, ⟨_, mem_iff.2 ?_⟩, rfl⟩
  rw [norm_mul, norm_pow, norm_p, inv_pow, ← div_eq_inv_mul]
  exact div_le_one_of_le₀ hk.le (by positivity)

theorem stab_subset {U : Set (PadicAbsoluteGaloisGroup₃ p)} (h : U ∈ 𝓝 (1 : PadicAbsoluteGaloisGroup₃ p)) :
    ∃ S : Finset (PadicAlgClIntegers₃ p), ∀ g : PadicAbsoluteGaloisGroup₃ p, (∀ a ∈ S, g • a = a) → g ∈ U := by
  classical
  obtain ⟨E, hE, hU⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h
  have hp : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  let b := Module.finBasis ℚ_[p] E
  choose k a ha using fun i => exists_scale (b i : PadicAlgCl p)
  refine ⟨Finset.univ.image a, fun g hg => hU ?_⟩
  have h1 : ∀ i, g (b i) = b i := fun i => by
    have e : g (a i) = a i := congrArg Subtype.val (hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    rw [ha, map_mul, map_pow, map_natCast] at e
    exact mul_left_cancel₀ (pow_ne_zero _ hp) e
  have h2 : g.toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap := b.ext h1
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  exact LinearMap.congr_fun h2 ⟨x, hx⟩

theorem algebraMap_injective : Function.Injective (algebraMap ℤ_[p] (PadicAlgCl p)) := fun _ _ e =>
  Subtype.val_injective ((algebraMap ℚ_[p] (PadicAlgCl p)).injective e)

theorem gal_eq (f : PadicAlgClIntegers₃ p →ₐ[ℤ_[p]] PadicAlgClIntegers₃ p) : ∃ g : PadicAbsoluteGaloisGroup₃ p, ∀ a, g • a = f a := by
  have hf : Function.Injective f := by
    rw [RingHom.injective_iff_ker_eq_bot]
    refine Ideal.eq_bot_of_comap_eq_bot (R := ℤ_[p]) (eq_bot_iff.2 fun c hc => ?_)
    have h1 : f (algebraMap ℤ_[p] (PadicAlgClIntegers₃ p) c) = 0 := hc
    rw [AlgHom.commutes] at h1
    exact algebraMap_injective ((congrArg Subtype.val h1).trans (map_zero _).symm)
  have : Algebra.IsAlgebraic ℤ_[p] (PadicAlgCl p) :=
    (IsFractionRing.comap_isAlgebraic_iff (A := ℤ_[p]) (K := ℚ_[p]) (C := PadicAlgCl p)).2 inferInstance
  have : IsFractionRing (PadicAlgClIntegers₃ p) (PadicAlgCl p) :=
    integralClosure.isFractionRing_of_algebraic fun x hx =>
      algebraMap_injective (hx.trans (map_zero _).symm)
  have hg : Function.Injective ((algebraMap (PadicAlgClIntegers₃ p) (PadicAlgCl p)).comp f.toRingHom) :=
    Subtype.val_injective.comp hf
  let F : PadicAlgCl p →+* PadicAlgCl p := IsFractionRing.lift hg
  have hF : ∀ a : PadicAlgClIntegers₃ p, F a = f a := fun a => IsFractionRing.lift_algebraMap hg a
  have hc : F.comp (algebraMap ℚ_[p] (PadicAlgCl p)) = algebraMap ℚ_[p] (PadicAlgCl p) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (RingHom.ext fun c => ?_)
    have := hF (algebraMap ℤ_[p] (PadicAlgClIntegers₃ p) c)
    rw [AlgHom.commutes] at this
    exact this
  let G : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p := { F with commutes' := RingHom.congr_fun hc }
  exact ⟨AlgEquiv.ofBijective G (Algebra.IsAlgebraic.algHom_bijective G), fun a => Subtype.ext (hF a)⟩

theorem roots_exists (a : PadicAlgClIntegers₃ p) : ∃ e : Perfection (PadicAlgClIntegers₃ p) p, e.1 0 = a := by
  choose r hr using fun b : PadicAlgClIntegers₃ p => exists_root b (Fact.out : p.Prime).pos
  refine ⟨⟨fun n => r^[n] a, fun n => ?_⟩, rfl⟩
  change r^[n + 1] a ^ p = r^[n] a
  rw [Function.iterate_succ_apply', hr]

theorem eps_exists : ∃ e : Perfection (PadicAlgClIntegers₃ p) p, ∀ n, IsPrimitiveRoot (e.1 n) (p ^ n) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) p
  have hi : IsIntegral ℤ_[p] z := IsIntegral.of_pow hp.pos (by rw [hz.pow_eq_one]; exact isIntegral_one)
  let ζ : PadicAlgClIntegers₃ p := ⟨z, hi⟩
  have h1 : ζ ^ p = 1 := Subtype.ext hz.pow_eq_one
  have h2 : ζ ≠ 1 := fun e => hz.ne_one hp.one_lt (congrArg Subtype.val e)
  obtain ⟨r, hr⟩ := roots_exists ζ
  have h3 : ∀ n, r.1 n ^ p ^ n = ζ := fun n => by
    induction n with
    | zero => rw [pow_zero, pow_one, hr]
    | succ n ih => rw [pow_succ', pow_mul, r.2, ih]
  refine ⟨r ^ p, fun n => ?_⟩
  change IsPrimitiveRoot (r.1 n ^ p) (p ^ n)
  cases n with
  | zero => rw [hr, h1, pow_zero]; exact IsPrimitiveRoot.one
  | succ n =>
    rw [r.2, ← orderOf_eq_prime_pow (x := r.1 n) (n := n) (by rw [h3]; exact h2)
      (by rw [pow_succ, pow_mul, h3, h1])]
    exact IsPrimitiveRoot.orderOf _

end DeRhamLocal.PadicAlgClosureIntegers
