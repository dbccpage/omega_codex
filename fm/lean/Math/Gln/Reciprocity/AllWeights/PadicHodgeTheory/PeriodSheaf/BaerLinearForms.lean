import Mathlib

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

namespace Forms

theorem extend {A H : Type*} [AddCommGroup A] [AddCommGroup H] {N : ℕ} [NeZero N] (kill : ∀ y : H, N • y = 0)
    (π : A →+ H) (g : A →+ ZMod N) (le : ∀ a, π a = 0 → g a = 0) : ∃ l : H →+ ZMod N, ∀ a, l (π a) = g a := by
  obtain ⟨L, hL⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift π) (QuotientAddGroup.kerLift_injective π)
    (ZMod.toAddCircle.comp (QuotientAddGroup.lift π.ker g le))
  have mem : ∀ y, ∃ k : ZMod N, ZMod.toAddCircle k = L y := fun y => by
    have h : N • L y = 0 := by rw [← map_nsmul, kill, map_zero]
    obtain ⟨m, -, hm⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos N)).1 h
    exact ⟨m, by rw [ZMod.toAddCircle_natCast, ← hm, mul_one]⟩
  choose l hl using mem
  refine ⟨AddMonoidHom.mk' l fun a b => ZMod.toAddCircle_injective N ?_, fun a => ZMod.toAddCircle_injective N ?_⟩
  · rw [map_add, hl, hl, hl, map_add]
  · exact (hl _).trans (DFunLike.congr_fun hL (QuotientAddGroup.mk a))

theorem baer : Module.Baer ℤ_[p] ℚ_[p] := by
  intro I g
  obtain ⟨a, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
  have ha := Submodule.mem_span_singleton_self (R := ℤ_[p]) a
  refine ⟨LinearMap.toSpanSingleton _ _ (g ⟨a, ha⟩ / algebraMap _ _ a), fun x hx => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have e : g ⟨c • a, hx⟩ = c • g ⟨a, ha⟩ := map_smul g c ⟨a, ha⟩
  rw [e, LinearMap.toSpanSingleton_apply, smul_assoc]
  congr 1
  obtain rfl | h0 := eq_or_ne a 0
  · rw [zero_smul]
    exact (map_zero g).symm
  · rw [Algebra.smul_def, mul_div_cancel₀]
    exact (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])).2 h0

theorem exists_lift {T : Type} [AddCommGroup T] [Module ℤ_[p] T] [Module.Finite ℤ_[p] T] (ψ : T →ₗ[ℤ_[p]] ℚ_[p]) :
    ∃ (m : ℕ) (φ : T →ₗ[ℤ_[p]] ℤ_[p]), ∀ t, algebraMap _ ℚ_[p] (φ t) = (p : ℤ_[p]) ^ m • ψ t := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ_[p]) (M := T)
  obtain ⟨⟨b, hb⟩, h⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ_[p]) s ψ
  obtain ⟨m, c, hc⟩ : ∃ (m : ℕ) (c : ℤ_[p]), (p : ℤ_[p]) ^ m = c * b :=
    ⟨_, _, (Units.inv_mul_eq_iff_eq_mul _).2 (PadicInt.unitCoeff_spec (nonZeroDivisors.ne_zero hb)) |>.symm⟩
  have le : ⊤ ≤ (LinearMap.range (Algebra.linearMap ℤ_[p] ℚ_[p])).comap (b • ψ) := by
    rw [← hs, Submodule.span_le]
    exact fun t ht => h t ht
  have inj : Function.Injective (Algebra.linearMap ℤ_[p] ℚ_[p]) := IsFractionRing.injective ℤ_[p] ℚ_[p]
  let φ := (LinearEquiv.ofInjective _ inj).symm.toLinearMap ∘ₗ (b • ψ).codRestrict _ fun t => le (Submodule.mem_top (x := t))
  have hφ : ∀ t, Algebra.linearMap ℤ_[p] ℚ_[p] (φ t) = b • ψ t := fun t =>
    LinearEquiv.ofInjective_symm_apply _ (h := inj) _
  refine ⟨m, c • φ, fun t => ?_⟩
  rw [hc, mul_smul, ← hφ, ← map_smul]
  rfl

theorem exists_coord {T : Type} [AddCommGroup T] [Module ℤ_[p] T] [Module.Finite ℤ_[p] T]
    {r : ℕ} (x : Fin r → T) (li : LinearIndependent ℤ_[p] x) (j : Fin r) :
    ∃ (m : ℕ) (φ : T →ₗ[ℤ_[p]] ℤ_[p]), ∀ a, φ (x a) = if a = j then (p : ℤ_[p]) ^ m else 0 := by
  obtain ⟨ψ, hψ⟩ := baer.extension_property (Finsupp.linearCombination ℤ_[p] x) li
    (Algebra.linearMap ℤ_[p] ℚ_[p] ∘ₗ Finsupp.lapply j)
  obtain ⟨m, φ, hφ⟩ := exists_lift ψ
  refine ⟨m, φ, fun a => IsFractionRing.injective ℤ_[p] ℚ_[p] ?_⟩
  have e := LinearMap.congr_fun hψ (Finsupp.single a 1)
  rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul] at e
  rw [hφ, e, LinearMap.comp_apply, ← map_smul, Finsupp.lapply_apply, Finsupp.single_apply, Algebra.linearMap_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]

theorem smul_eq {X : Type*} [AddCommGroup X] [Module ℤ_[p] X] {n : ℕ} (kill : ∀ y : X, p ^ n • y = 0) (r : ℤ_[p]) (y : X) :
    r • y = r.appr n • y := by
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n r)
  rw [← sub_eq_zero, ← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_smul, hs, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, kill]

end Forms

theorem exists_forms {T : Type} [AddCommGroup T] [Module ℤ_[p] T] [Module.Finite ℤ_[p] T] {H : ℕ → Type} [∀ n, AddCommGroup (H n)]
    (π : ∀ n, T →+ H n) (kill : ∀ n (y : H n), p ^ n • y = 0) (ker : ∀ n x, π n x = 0 → ∃ y, x = (p : ℤ_[p]) ^ n • y)
    {r : ℕ} (x : Fin r → T) (li : LinearIndependent ℤ_[p] x) :
    ∃ m : ℕ, ∀ n j, ∃ l : H n →+ ZMod (p ^ n), ∀ a, l (π n (x a)) = if a = j then (p : ZMod (p ^ n)) ^ m else 0 := by
  choose m φ hφ using Forms.exists_coord x li
  refine ⟨∑ j, m j, fun n j => ?_⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have le : m j ≤ ∑ j, m j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  obtain ⟨l, hl⟩ := Forms.extend (kill n) (π n) ((PadicInt.toZModPow n).toAddMonoidHom.comp (φ j).toAddMonoidHom)
    fun t ht => by
      obtain ⟨y, rfl⟩ := ker n t ht
      change PadicInt.toZModPow n (φ j _) = 0
      rw [map_smul, smul_eq_mul, map_mul, ← Nat.cast_pow, map_natCast, ZMod.natCast_self, zero_mul]
  refine ⟨(AddMonoidHom.mulLeft ((p : ZMod (p ^ n)) ^ (∑ j, m j - m j))).comp l, fun a => ?_⟩
  rw [AddMonoidHom.comp_apply, hl]
  change _ * PadicInt.toZModPow n (φ j _) = _
  rw [hφ]
  split_ifs
  · rw [map_pow, map_natCast, ← pow_add, Nat.sub_add_cancel le]
  · rw [map_zero, mul_zero]

theorem exists_form {H : Type*} [AddCommGroup H] {n c : ℕ} (kill : ∀ y : H, p ^ n • y = 0) (y : H)
    (h : ∀ k : ℕ, p ^ k • y = 0 → n ≤ k + c) : ∃ l : H →+ ZMod (p ^ n), l y = (p : ZMod (p ^ n)) ^ c := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (addOrderOf_dvd_of_nsmul_eq_zero (kill y))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (h j (hj ▸ addOrderOf_nsmul_eq_zero y))
  obtain ⟨l, hl⟩ := Forms.extend kill (zmultiplesHom H y) (zmultiplesHom _ ((p : ZMod (p ^ n)) ^ c)) fun k hk => by
    obtain ⟨k, rfl⟩ := addOrderOf_dvd_iff_zsmul_eq_zero.2 hk
    rw [zmultiplesHom_apply, mul_comm, mul_smul, natCast_zsmul, hj, nsmul_eq_mul, Nat.cast_pow, ← pow_add, hd, pow_add,
      ← Nat.cast_pow, ZMod.natCast_self, zero_mul, smul_zero]
  exact ⟨l, by simpa using hl 1⟩

theorem mem_of_tmul {M : Type} [CommRing M] [Algebra ℤ_[p] M] {H : Type*} [AddCommGroup H] [Module ℤ_[p] H] {n c : ℕ}
    (kill : ∀ y : H, p ^ n • y = 0) (y : H) (h : ∀ k : ℕ, (p : ℤ_[p]) ^ k • y = 0 → n ≤ k + c) (a b : M)
    (z : TensorProduct ℤ_[p] M H) (e : a ⊗ₜ y = b • z) : (p : M) ^ c * a ∈ Ideal.span {b, (p : M) ^ n} := by
  obtain ⟨l, hl⟩ := exists_form kill y (c := c) fun k hk => h k (by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hk])
  set I : Ideal M := Ideal.span {b, (p : M) ^ n}
  have hb : b ∈ I := Ideal.subset_span (by simp)
  have hn : ((p ^ n : ℕ) : M ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow]
    exact Ideal.subset_span (by simp)
  let ψ : ZMod (p ^ n) →+ M ⧸ I := ZMod.lift _ ⟨Int.castAddHom _, (Int.cast_natCast _).trans hn⟩
  have hψ : ψ ((p : ZMod (p ^ n)) ^ c) = (p : M ⧸ I) ^ c := by
    have : ψ (((p : ℤ) ^ c : ℤ) : ZMod (p ^ n)) = (((p : ℤ) ^ c : ℤ) : M ⧸ I) := ZMod.lift_coe _ _ _
    simpa only [Int.cast_pow, Int.cast_natCast] using this
  let φ : H →ₗ[ℤ_[p]] M ⧸ I :=
    { toFun := ψ.comp l
      map_add' := map_add _
      map_smul' := fun r w => by
        rw [Forms.smul_eq kill, RingHom.id_apply, Forms.smul_eq (n := n) (X := M ⧸ I) fun q => by
          rw [nsmul_eq_mul, hn, zero_mul], map_nsmul] }
  have e' := congrArg (φ.liftBaseChange M) e
  have hy : φ y = (p : M ⧸ I) ^ c := (congrArg ψ hl).trans hψ
  rw [LinearMap.liftBaseChange_tmul, map_smul, hy, Algebra.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem.2 hb, zero_mul] at e'
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, map_natCast, mul_comm, e']

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
