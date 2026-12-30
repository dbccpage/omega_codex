import Gln.GaussianModel.Foundations.Hecke.LFunctions.Continuation
import Gln.GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia

noncomputable section
namespace GaussianFoundations.Motives.Conductors
open NumberField IsDedekindDomain Statement HeckeCharacters₂ Finset Module
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {p j : ℕ}

theorem mangoldt_eq (ψ : Hecke K) (n : ℕ) : ψ.mangoldt n = ∑ x ∈ powers K n, ψ.χ (x.1.asIdeal ^ (x.2 : ℕ)) * Real.log x.1.asIdeal.absNorm := by
  rw [Hecke.mangoldt, LSeries.logMul, Hecke.logCoeff, mul_sum]
  refine sum_congr rfl fun x m => ?_
  rw [← mem_powers.1 m, ← Complex.natCast_log, size, Nat.cast_pow, Real.log_pow, map_pow]
  have : ((x.2 : ℕ) : ℂ) ≠ 0 := by simp
  push_cast; field_simp

theorem mangoldt_one (n : ℕ) : (1 : Hecke K).mangoldt n = ∑ x ∈ powers K n, (Real.log x.1.asIdeal.absNorm : ℂ) := by
  simp only [mangoldt_eq, fun x : Power K => Hecke.one_χ (pow_ne_zero x.2 x.1.ne_bot), one_mul]

theorem exists_degree (hp : p.Prime) (v : HeightOneSpectrum (𝓞 K)) (m : (p : 𝓞 K) ∈ v.asIdeal) (k : Type) [CommRing k] [IsDomain k] [CharP k p] :
    ∃ f, v.asIdeal.absNorm = p ^ f ∧ (∀ j, f ∣ j ↔ ∀ y, y ^ p ^ j - y ∈ v.asIdeal) ∧
      ∀ s : Finset (𝓞 K →+* k), (∀ φ ∈ s, RingHom.ker φ = v.asIdeal) → #s ≤ f := by
  have := Fact.mk hp
  let _ := Ideal.Quotient.field v.asIdeal
  have := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  have : CharP (𝓞 K ⧸ v.asIdeal) p := (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 m)
  let _ := ZMod.algebra (𝓞 K ⧸ v.asIdeal) p
  let _ := ZMod.algebra k p
  refine ⟨finrank (ZMod p) (𝓞 K ⧸ v.asIdeal), (FiniteField.pow_finrank_eq_natCard p (𝓞 K ⧸ v.asIdeal)).symm, fun j => ?_, fun s h => ?_⟩
  · rw [← FiniteField.orderOf_frobeniusAlgHom, orderOf_dvd_iff_pow_eq_one, AlgHom.ext_iff, Ideal.Quotient.mk_surjective.forall]
    simp [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, ← Ideal.Quotient.eq]
  · rw [← Nat.card_eq_finsetCard]
    refine (Nat.card_le_card_of_injective (fun φ : s => (⟨Ideal.Quotient.lift _ φ.1 fun _ m => (h φ φ.2).ge m,
      RingHom.congr_fun (RingHom.ext_zmod ((Ideal.Quotient.lift _ φ.1 fun _ m => (h φ φ.2).ge m).comp _) _)⟩ : 𝓞 K ⧸ v.asIdeal →ₐ[ZMod p] k)) fun φ ψ e => ?_).trans (card_algHom_le_finrank ..)
    exact Subtype.ext (RingHom.ext fun y => DFunLike.congr_fun e (Ideal.Quotient.mk _ y))

theorem mangoldt_of_reductions (hp : p.Prime) (pos : 0 < j) {X k : Type} [Fintype X] [CommRing k] [IsDomain k] [CharP k p] {φ : X → 𝓞 K →+* k}
    (inj : φ.Injective) (card : Fintype.card X = finrank ℚ K) : (1 : Hecke K).mangoldt (p ^ j) = Real.log p * #{x | ∀ y, φ x y ^ p ^ j = φ x y} := by
  let v x : HeightOneSpectrum (𝓞 K) := ⟨RingHom.ker (φ x), RingHom.ker_isPrime _, (Submodule.ne_bot_iff _).2 ⟨p, by simp, by simp [hp.ne_zero]⟩⟩
  let T := (Ideal.finite_factors (I := Ideal.span {(p : 𝓞 K)}) (by simp [hp.ne_zero])).toFinset
  have mem {u} : u ∈ T ↔ (p : 𝓞 K) ∈ u.asIdeal := by simp [T]
  have maps x : v x ∈ T := by simp [mem, v]
  choose! f norm dvd le using fun u (m : u ∈ T) => exists_degree hp u (mem.1 m) k
  replace le u (m : u ∈ T) : #{x | v x = u} ≤ f u := by
    rw [← card_image_of_injective _ inj]; exact le u m _ (forall_mem_image.2 fun x e => congrArg (·.asIdeal) (mem_filter.1 e).2)
  have eq := (sum_eq_sum_iff_of_le le).1 ((sum_le_sum le).antisymm (by
    rw [← card_eq_sum_card_fiberwise fun x _ => maps x, card_univ, card, ← Nat.pow_le_pow_iff_right hp.one_lt, ← prod_pow_eq_pow_sum, ← prod_congr rfl norm]
    exact prod_absNorm_le hp.pos fun _ => mem.1))
  have : #{x | ∀ y, φ x y ^ p ^ j = φ x y} = ∑ u ∈ T with f u ∣ j, f u := by
    rw [← sum_congr rfl fun u m => eq u (mem_filter.1 m).1]
    refine .trans ?_ (sum_card_fiberwise_eq_card_filter ..).symm
    congr 1; ext x; simp only [mem_filter, maps, dvd]; simp [v, sub_eq_zero]
  have above {x} (m : x ∈ powers K (p ^ j)) : x.1 ∈ T ∧ f x.1 * x.2 = j := by
    have e := mem_powers.1 m
    have m : x.1 ∈ T := mem.2 (x.1.2.mem_of_pow_mem j (by
      rw [← Nat.cast_pow, ← e, size, Nat.cast_pow]; exact Ideal.pow_mem_of_mem _ (Ideal.absNorm_mem _) _ x.2.pos))
    exact ⟨m, Nat.pow_right_injective hp.two_le (by simp only [pow_mul, ← norm _ m, ← e, size])⟩
  rw [mangoldt_one, this, Nat.cast_sum, mul_sum]
  refine sum_nbij (·.1) (fun x m => mem_filter.2 ((above m).imp_right (Dvd.intro _))) (fun x a y b e => Prod.ext e (PNat.eq ?_)) (fun u m => ?_)
    fun x m => by rw [norm _ (above m).1, Nat.cast_pow, Real.log_pow]; push_cast; ring
  · have a := (above a).2; have b := (above b).2
    rw [show x.1 = y.1 from e] at a
    exact mul_left_cancel₀ (left_ne_zero_of_mul (a ▸ pos.ne')) (a.trans b.symm)
  · obtain ⟨t, n, rfl⟩ := mem_filter.1 m
    exact ⟨(u, ⟨n, Nat.pos_of_mul_pos_left pos⟩), mem_powers.2 (by rw [pow_mul, ← norm u t]; rfl), rfl⟩

theorem mangoldt_field (F : IntermediateField ℚ Qbar) [NumberField F] (hp : p.Prime) (pos : 0 < j) (u : inertia p ≤ F.fixingSubgroup) {σ}
    (h : IsFrobenius p σ) : (1 : Hecke F).mangoldt (p ^ j) = Real.log p * (MulAction.fixedBy (GalQ ⧸ F.fixingSubgroup) (σ ^ j)).ncard := by
  obtain ⟨𝔭, i, m, h⟩ := h
  have : CharP (𝓞 Qbar ⧸ 𝔭) p := (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 m)
  have := Subgroup.quotient_finite_of_isOpen _ F.fixingSubgroup_isOpen
  let _ := Fintype.ofFinite (GalQ ⧸ F.fixingSubgroup)
  let ψ (g : GalQ) := (Ideal.Quotient.mk 𝔭).comp (MulSemiringAction.toRingHom _ _ g)
  have s g : Function.Surjective (ψ g) := Ideal.Quotient.mk_surjective.comp (MulAction.surjective g)
  let φ g := (ψ g).comp (algebraMap (𝓞 F) _)
  have eq {g g'} : φ g = φ g' ↔ (g : GalQ ⧸ F.fixingSubgroup) = g' := by
    rw [QuotientGroup.eq]
    refine ⟨fun e => ?_, fun e => RingHom.ext fun y => congrArg (Ideal.Quotient.mk 𝔭) (RingOfIntegers.ext (g.symm_apply_eq.1 (e y)).symm)⟩
    obtain ⟨τ, t, e⟩ := Arithmetic.exists_comp_eq (InfiniteGalois.fixingSubgroup_isClosed F) (s g) (s g') fun x f =>
      RingHom.congr_fun e ⟨⟨x, (InfiniteGalois.fixedField_fixingSubgroup F).le fun g => congrArg Subtype.val (f g g.2)⟩,
        (isIntegral_algebraMap_iff (B := Qbar)).1 x.2⟩
    have : InInertia p (g' * (g * τ)⁻¹) := ⟨𝔭, i, m, fun x => Ideal.Quotient.eq.1 (by simpa [ψ, mul_smul] using (e ((g * τ)⁻¹ • x)).symm)⟩
    simpa [mul_assoc] using mul_mem (u (this.conj g⁻¹).mem) t
  have pow g y (j : ℕ) : φ g y ^ p ^ j = φ (σ ^ j * g) y := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, ih, pow_succ', mul_assoc]; exact (Ideal.Quotient.eq.2 (h ((σ ^ j * g) • algebraMap _ _ y))).symm
  rw [mangoldt_of_reductions hp pos (φ := fun x : GalQ ⧸ F.fixingSubgroup => φ x.out) (fun _ _ => by simp [eq])
    (by rw [F.finrank_eq_fixingSubgroup_index, ← Nat.card_eq_fintype_card]; rfl), ← Set.ncard_coe_finset]
  congr 3; ext x
  simp only [pow, ← RingHom.ext_iff, eq, ← smul_eq_mul (σ ^ j), MulAction.Quotient.mk_smul_out]; simp

theorem mangoldt_rat (hp : p.Prime) (pos : 0 < j) : (1 : Hecke ℚ).mangoldt (p ^ j) = Real.log p := by
  have := Fact.mk hp
  simp [mangoldt_of_reductions hp pos (φ := fun _ : Unit => (Int.castRingHom (ZMod p)).comp Rat.ringOfIntegersEquiv.toRingHom)
    (Function.injective_of_subsingleton _) (by simp)]

theorem exists_dirichlet {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) : ∃ ψ : Hecke ℚ, ψ.Primitive ∧ ψ.t = 0 ∧
    ∀ p : ℕ, p.Prime → p.Coprime m → ∀ j > 0, ψ.mangoldt (p ^ j) = Real.log p * χ (p ^ j) := by
  have int (a : 𝓞 ℚ) : ∃ n : ℤ, a = n := ⟨Rat.ringOfIntegersEquiv a, Rat.ringOfIntegersEquiv.injective (by simp)⟩
  have norm (n : ℤ) : (Ideal.span {(n : 𝓞 ℚ)}).absNorm = n.natAbs := by
    rw [Ideal.absNorm_span_singleton, ← eq_intCast (algebraMap ℤ (𝓞 ℚ)), Algebra.norm_algebraMap, RingOfIntegers.rank]; simp
  have cop (𝔞 : Ideal (𝓞 ℚ)) : IsCoprime 𝔞 (.span {((m : ℤ) : 𝓞 ℚ)}) ↔ 𝔞.absNorm.Coprime m := by
    have := IsPrincipalIdealRing.of_surjective _ Rat.ringOfIntegersEquiv.symm.surjective
    obtain ⟨n, e⟩ := int (Submodule.IsPrincipal.generator 𝔞)
    rw [← Ideal.span_singleton_generator 𝔞, e, norm, Ideal.isCoprime_span_singleton_iff]
    exact Iff.trans ⟨fun h => by simpa using h.map Rat.ringOfIntegersEquiv.toRingHom, IsCoprime.intCast⟩ (Int.isCoprime_iff_nat_coprime (b := m))
  let ψ : Hecke ℚ :=
    { χ := ⟨⟨fun 𝔞 => (1 : Hecke ℚ).χ 𝔞 * χ 𝔞.absNorm, by simp⟩, by simp, fun _ _ => by simp only [map_mul, Nat.cast_mul]; ring⟩
      𝔪 := .span {((m : ℤ) : 𝓞 ℚ)}, ne_bot := by simp [NeZero.ne], t := 0, n := fun _ => if χ (-1) = 1 then 0 else 1
      norm_eq 𝔞 n c := by simpa [Hecke.one_χ n] using χ.unit_norm_eq_one (ZMod.unitOfCoprime _ ((cop _).1 c))
      eq_zero 𝔞 c := mul_eq_zero_of_right _ (χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime, ← cop]))
      principal a ne one := by
        obtain ⟨n, rfl⟩ := int a
        replace one : ((1 : ℤ) : ZMod m) = n :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub ..).2 (by simpa using map_dvd Rat.ringOfIntegersEquiv (Ideal.mem_span_singleton.1 one))
        change (1 : Hecke ℚ).χ _ * χ _ = _
        rw [Hecke.one_χ (by simpa using ne), norm, Fintype.prod_unique]
        obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> have ne : n ≠ 0 := by simpa using ne
        · simp [show (n : ZMod m) = 1 by simpa using one.symm, ne]
        · obtain e | e : χ (-1) = 1 ∨ χ (-1) = -1 := χ.even_or_odd
          all_goals norm_num [show (n : ZMod m) = -1 by simpa [neg_eq_iff_eq_neg] using one.symm, ne, e] }
  obtain ⟨φ, prim, -, t, -, e⟩ := ψ.exists_primitive
  refine ⟨φ, prim, t, fun p hp c j pos => ?_⟩
  rw [mangoldt_eq, ← mangoldt_rat hp pos, mangoldt_one, sum_mul]
  refine sum_congr rfl fun x k => ?_
  have n : (x.1.asIdeal ^ (x.2 : ℕ)).absNorm = p ^ j := (map_pow ..).trans (mem_powers.1 k)
  rw [e _ ((cop _).2 (n ▸ c.pow_left j)), mul_comm]
  change _ * ((1 : Hecke ℚ).χ _ * χ _) = _
  rw [Hecke.one_χ (pow_ne_zero x.2 x.1.ne_bot), n, one_mul, Nat.cast_pow]

end GaussianFoundations.Motives.Conductors
