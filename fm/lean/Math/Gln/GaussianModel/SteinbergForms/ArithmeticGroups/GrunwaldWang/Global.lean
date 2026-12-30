import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Orbits.LocalGlobalCubes
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

namespace SteinbergForms.Wang

open NumberField GaussianFoundations.Ideles Filter Polynomial Takagi

variable {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}

theorem pow_of_coprime {a : K} (z : a ≠ 0) {r s : ℕ} (c : r.Coprime s) (h : ∃ b, b ^ r = a) (k : ∃ b, b ^ s = a) : ∃ b, b ^ (r * s) = a := by
  obtain ⟨⟨x, p⟩, ⟨y, q⟩, u, v, e⟩ := And.intro h (And.intro k c.isCoprime)
  refine ⟨(y ^ u) * x ^ v, ?_⟩
  rw [← zpow_one a, ← e, zpow_add₀ z, mul_pow]
  congr 1
  · rw [← q]; group
  · rw [← p]; group

theorem isCyclic_ker (k : ℕ) : IsCyclic (ZMod.unitsMap (Dvd.intro_left _ (pow_add 2 k 2).symm : 4 ∣ 2 ^ (k + 2))).ker := by
  have d : 4 ∣ 2 ^ (k + 2) := Dvd.intro_left _ (pow_add 2 k 2).symm
  refine isCyclic_of_orderOf_eq_card ⟨ZMod.unitOfCoprime 5 (.pow_right _ (by decide)), Units.ext ((map_natCast (ZMod.castHom d (ZMod 4)) 5).trans rfl)⟩ ?_
  have := (ZMod.unitsMap d).ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 (ZMod.unitsMap_surjective d), Subgroup.card_top, Nat.card_eq_fintype_card (α := (ZMod 4)ˣ),
    Nat.card_eq_fintype_card (α := (ZMod _)ˣ), ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_two,
    show Nat.totient 4 = 2 from rfl] at this
  refine (Subgroup.orderOf_mk ..).trans ?_
  rw [← orderOf_units, ZMod.coe_unitOfCoprime, Nat.cast_ofNat, ZMod.orderOf_five]; omega

theorem pow_of_fixed [FiniteDimensional K L] [IsGalois K L] {i a : K} (hi : IsPrimitiveRoot i 4) (a0 : a ≠ 0) (n0 : n ≠ 0) {ζ : L} (hζ : IsPrimitiveRoot ζ n)
    (h : ∀ g : Gal(L/K), ∃ x, x ^ n = algebraMap K L a ∧ g x = x) : ∃ b, b ^ n = a := by
  induction n using Nat.recOnPrimeCoprime generalizing ζ with
  | zero => contradiction
  | coprime r s _ _ c p q =>
    exact pow_of_coprime a0 c (p (by omega) (hζ.pow n0.bot_lt (mul_comm ..)) fun g => (h g).elim fun x e => ⟨x ^ s, by simp [← pow_mul', e]⟩)
      (q (by omega) (hζ.pow n0.bot_lt rfl) fun g => (h g).elim fun x e => ⟨x ^ r, by simp [← pow_mul, e]⟩)
  | prime_pow p k P =>
    have := NeZero.mk n0
    let χ := hζ.autToPow K
    have act (g) {y : L} (e : y ^ p ^ k = 1) : g y = y ^ (χ g).1.val := by
      obtain ⟨j, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one e
      rw [map_pow, ← hζ.autToPow_spec K g, pow_right_comm]
    have : IsCyclic χ.range := by
      obtain o | rfl := ne_or_eq p 2
      · have := ZMod.isCyclic_units_of_prime_pow p P o k; infer_instance
      obtain l | l := le_total k 2
      · have := (ZMod.isCyclic_units_two_pow_iff k).2 l; infer_instance
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' l
      have := isCyclic_ker k
      refine Subgroup.isCyclic_of_le (H' := (ZMod.unitsMap (Dvd.intro_left _ (pow_add 2 k 2).symm : 4 ∣ 2 ^ (k + 2))).ker) ?_
      rintro _ ⟨g, rfl⟩
      have q := hi.map_of_injective (algebraMap K L).injective
      have e := (act g ((q.pow_eq_one_iff_dvd _).2 (Dvd.intro_left _ (pow_add 2 k 2).symm))).symm.trans ((g.commutes i).trans (pow_one _).symm)
      rw [(q.isOfFinOrder (by decide)).pow_eq_pow_iff_modEq, ← q.eq_orderOf, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_val] at e
      exact Units.ext e
    obtain ⟨⟨_, τ, rfl⟩, gen⟩ := this.exists_generator
    obtain ⟨x, e, f⟩ := h τ
    obtain ⟨b, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) x).2 fun g => by
      obtain ⟨j, q⟩ := gen ⟨_, g, rfl⟩
      obtain ⟨g, rfl⟩ := mul_right_surjective (τ ^ j) g
      replace q : χ g = 1 := by simpa using congrArg Subtype.val q
      refine (MulAction.stabilizer Gal(L/K) x).mul_mem ?_ ((MulAction.stabilizer Gal(L/K) x).zpow_mem f j)
      obtain ⟨y, e', f⟩ := h g
      have o : (x / y) ^ p ^ k = 1 := by simp [div_pow, e, e', a0]
      have := act g o
      rwa [q, ← map_one χ, ← act 1 o, map_div₀, f, AlgEquiv.one_apply, div_left_inj' (ne_zero_pow n0 (by simpa [e']))] at this
    exact ⟨b, (algebraMap K L).injective (by rwa [map_pow])⟩

variable [NumberField K] {a : K} (n0 : n ≠ 0) (h : ∀ᶠ v : Place K in cofinite, ∃ b : v.adicCompletion K, b ^ n = algebraMap K _ a)
include n0 h

theorem exists_fixed [NumberField L] [IsGalois K L] {ζ α : L} (hζ : IsPrimitiveRoot ζ n) (hα : α ^ n = algebraMap K L a) (g : Gal(L/K)) :
    ∃ x, x ^ n = algebraMap K L a ∧ g x = x := by
  wlog int : IsIntegral ℤ a generalizing a α
  · obtain ⟨d, z, c, e⟩ : ∃ d ≠ 0, ∃ c : 𝓞 K, c = a * d ^ n := by
      obtain ⟨c, d, m, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) a
      have z : algebraMap _ K d ≠ 0 := by simpa using m
      exact ⟨_, z, c * d ^ (n - 1), by rw [← mul_pow_sub_one n0, ← mul_assoc, div_mul_cancel₀ _ z]; simp⟩
    obtain ⟨x, p, q⟩ := this (a := c) (α := α * algebraMap K L d) (h.mono fun v ⟨b, h⟩ => ⟨b * algebraMap K _ d, by rw [e, mul_pow, h, map_mul, map_pow]⟩)
      (by rw [e, mul_pow, hα, map_mul, map_pow]) c.2
    exact ⟨x / algebraMap K L d, by rw [div_pow, p, e]; simp [z], by simp [q]⟩
  obtain ⟨a, rfl⟩ : ∃ c : 𝓞 K, c = a := ⟨⟨a, int⟩, rfl⟩
  obtain ⟨α, rfl⟩ : ∃ c : 𝓞 L, c = α := ⟨⟨α, .of_pow n0.bot_lt (hα ▸ int.algebraMap)⟩, rfl⟩
  obtain ⟨ζ, rfl⟩ : ∃ c : 𝓞 L, c = ζ := ⟨⟨ζ, hζ.isIntegral n0.bot_lt⟩, rfl⟩
  replace hζ : IsPrimitiveRoot ζ n := hζ.of_map_of_injective RingOfIntegers.coe_injective
  replace h : ∀ᶠ v : Place K in cofinite, ∃ b, b ^ n - a ∈ v.asIdeal := h.mono fun v ⟨b, h⟩ => by
    obtain ⟨ε, pos, near⟩ := Metric.continuous_iff.1 (continuous_pow n) b 1 one_pos
    refine (exists_int_near v ((pow_le_one_iff_of_nonneg (norm_nonneg b) n0).1 (by rw [← norm_pow, h]; exact norm_int_le v a)) pos).imp
      fun x lt => (norm_int_lt_iff v _).1 ?_
    simpa only [dist_eq_norm, h, map_sub, map_pow] using near _ ((dist_eq_norm' ..).trans_lt lt)
  have apart (x : 𝓞 L) : ∀ᶠ P in away L, P ≠ ⊤ → g • x - x ∈ P → g • x = x := by
    by_cases e : g • x = x
    · simp [e]
    · exact (eventually_notMem (sub_ne_zero.2 e)).mono fun _ h t m => (h t m).elim
  have good := (eventually_all_finite h).2 fun (v : Place K) _ => show ∀ᶠ 𝔭 in away K, 𝔭 ≠ v.asIdeal from
    let ⟨_, m, z⟩ := v.asIdeal.ne_bot_iff.1 v.ne_bot; (eventually_notMem z).mono fun _ h e => h (e ▸ v.isPrime.ne_top) (e ▸ m)
  obtain ⟨P, ⟨max, prime, frob⟩, good, apart⟩ := ((chebotarev g).and_eventually ((tendsto_under.eventually good).and
    ((Finset.range n).eventually_all.2 fun i _ => apart (ζ ^ i * α)))).exists
  obtain ⟨b, m⟩ : ∃ b, b ^ n - a ∈ P.under (𝓞 K) := not_not.1 fun k => good ⟨P.under _, inferInstance, fun e => prime.ne_zero (by simp [e])⟩ k rfl
  have e : algebraMap _ (𝓞 L) (b ^ n - a) = ∏ i ∈ .range n, (algebraMap _ _ b - ζ ^ i * α) := by
    simpa [eval_prod] using congrArg (eval (algebraMap _ _ b)) (X_pow_sub_C_eq_prod (α := α) (a := algebraMap _ _ a) hζ n0.bot_lt (RingOfIntegers.ext hα))
  obtain ⟨i, r, m⟩ := Ideal.IsPrime.prod_mem_iff.1 (e ▸ Ideal.mem_comap.1 m : _ ∈ P)
  have k := add_mem (GaussianFoundations.Artin.frob_iff.1 frob (algebraMap _ _ b - ζ ^ i * α)) (P.pow_mem_of_mem m _ prime.pos)
  rw [sub_add_cancel, smul_sub, smul_algebraMap] at k
  exact ⟨(ζ ^ i * α : 𝓞 L), by rw [← map_pow, mul_pow, pow_right_comm, hζ.1]; simpa using hα,
    congrArg Subtype.val (apart i r max.ne_top (sub_sub_sub_cancel_left (G := 𝓞 L) .. ▸ sub_mem m k))⟩

theorem exists_pow (a0 : a ≠ 0) {k : Type} [Field k] [Algebra K k] [FiniteDimensional K k] {i : k} (hi : i * i = -1) : ∃ b, b ^ n = algebraMap K k a := by
  have := NeZero.mk n0
  have := charZero_of_injective_algebraMap (algebraMap K k).injective
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) n
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) a) n0.bot_lt
  let f : k →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let b := Module.finBasis K k
  let E := FiniteGaloisIntermediateField.adjoin K (insert ζ (insert α (Set.range (f ∘ b))))
  have s : _ ⊆ (E.1 : Set (AlgebraicClosure K)) := FiniteGaloisIntermediateField.subset_adjoin K _
  let φ : k →ₐ[K] E.1 := f.codRestrict E.1.toSubalgebra fun x => by
    rw [← b.sum_repr x, map_sum]; exact sum_mem fun j _ => by rw [Algebra.smul_def, map_mul, f.commutes]; exact E.1.mul_mem (E.1.algebraMap_mem _) (s (.inr (.inr ⟨j, rfl⟩)))
  let := φ.toAlgebra
  have : IsScalarTower K k E.1 := .of_algHom φ
  have := NumberField.of_module_finite K E.1
  have := IsGalois.tower_top_of_isGalois K k E.1
  have := FiniteDimensional.right K k E.1
  have z : IsPrimitiveRoot (⟨ζ, s (.inl rfl)⟩ : E.1) n := .of_map_of_injective (f := E.1.val) hζ Subtype.val_injective
  exact pow_of_fixed (i := i) (IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime_pow (p := 2) (n := 1) (by grind) (by grind))) (by simpa) n0 z fun g =>
    (exists_fixed n0 h z (α := ⟨α, s (.inr (.inl rfl))⟩) (Subtype.ext hα) (g.restrictScalars K)).imp fun _ e => ⟨e.1.trans (φ.commutes a).symm, e.2⟩

end SteinbergForms.Wang
