import Gln.Reciprocity.FontaineMazur.Marks.Windows.Galois
import Gln.Reciprocity.FontaineMazur.Primes.Frobenius

open NumberField IsDedekindDomain Filter Function Module
open scoped Pointwise

namespace FontaineMazurTheory.Windows

theorem card_le_index_sq {R k : Type*} [CommRing R] [Field k] [Finite k] {φ ψ : R →+* k} (ne : φ ≠ ψ)
    (onto : Surjective φ) : Nat.card k ≤ (φ.toAddMonoidHom - ψ.toAddMonoidHom).ker.index ^ 2 := by
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 ne
  rw [AddSubgroup.index_ker, sq, ← Nat.card_prod]
  refine Nat.card_le_card_of_surjective (fun z => (z.1.1 - ψ a * z.2.1) / (φ a - ψ a)) fun z => ?_
  obtain ⟨r, rfl⟩ := onto z
  refine ⟨(⟨_, a * r, rfl⟩, ⟨_, r, rfl⟩), ?_⟩
  change (φ (a * r) - ψ (a * r) - ψ a * (φ r - ψ r)) / (φ a - ψ a) = φ r
  rw [div_eq_iff (sub_ne_zero.2 ha), map_mul, map_mul]
  ring

theorem exists_injective_apply {R k ι : Type*} [CommRing R] [Field k] [Finite k] [Fintype ι]
    {φ : ι → R →+* k} (inj : Injective φ) (onto : ∀ i, Surjective (φ i))
    (large : Fintype.card ι ^ 4 < Nat.card k) : ∃ r, ∀ i j, φ i r = φ j r → i = j := by
  classical
  by_contra! h
  obtain ⟨z, mem, -, le⟩ := AddSubgroup.exists_index_le_card_of_leftCoset_cover
    (s := (Finset.univ : Finset ι).offDiag) (g := fun _ => (0 : R))
    (H := fun z => ((φ z.1).toAddMonoidHom - (φ z.2).toAddMonoidHom).ker) (Set.eq_univ_of_forall fun r => by
      obtain ⟨i, j, eq, ne⟩ := h r
      exact Set.mem_iUnion₂.2 ⟨(i, j), by simpa using ne, by simpa [sub_eq_zero] using eq⟩)
  refine large.not_ge ((card_le_index_sq (inj.ne (Finset.mem_offDiag.1 mem).2.2) (onto _)).trans ?_)
  refine (Nat.pow_le_pow_left (le.trans (Finset.card_le_univ _)) 2).trans_eq ?_
  rw [Fintype.card_prod]
  ring

theorem exists_modulus (n : ℕ) (s : Finset ℕ) : ∃ m ≠ 0, ∀ p ∈ s, p.Prime →
    p.Coprime m ∧ ∀ f ≠ 0, m ∣ p ^ f - 1 → (n * m) ^ 4 < p ^ f := by
  obtain ⟨l, le, hl⟩ := Nat.exists_infinite_primes (s.sup id + 3)
  have := Fact.mk hl
  suffices ∀ᶠ e in atTop, ∀ p ∈ s, p.Prime →
      p.Coprime (l ^ e) ∧ ∀ f ≠ 0, l ^ e ∣ p ^ f - 1 → (n * l ^ e) ^ 4 < p ^ f from
    this.exists.elim fun e h => ⟨_, pow_ne_zero e hl.ne_zero, h⟩
  refine (eventually_all_finset s).2 fun p mem => eventually_imp_distrib_left.2 fun hp => ?_
  have cop : p.Coprime l := (Nat.coprime_primes hp hl).2 (by have : p ≤ s.sup id := s.le_sup (f := id) mem; omega)
  set x := p ^ (l - 1) with hx
  have one : 1 < x := Nat.one_lt_pow (by omega) hp.one_lt
  obtain ⟨f₀, big⟩ : ∃ f₀, ∀ f ≥ f₀, (n * ((x - 1) * f)) ^ 4 < p ^ f := by
    have lim := (tendsto_pow_const_div_const_pow_of_one_lt 4 (r := p) (mod_cast hp.one_lt)).const_mul
      (((n * (x - 1)) ^ 4 : ℕ) : ℝ)
    refine eventually_atTop.1 ((lim.eventually_lt_const (u := 1) (by simp)).mono fun f h => ?_)
    rw [← mul_div_assoc, div_lt_one (pow_pos (mod_cast hp.pos) f)] at h
    rw [← mul_assoc, mul_pow]
    exact_mod_cast h
  filter_upwards [eventually_ge_atTop ((x - 1) * f₀)] with e he
  refine ⟨cop.pow_right e, fun f hf dvd => ?_⟩
  have pos : 0 < x - 1 := by omega
  have small : l ^ e ≤ (x - 1) * f := by
    have ne : (x - 1) * f ≠ 0 := mul_ne_zero pos.ne' hf
    refine Nat.le_of_dvd (Nat.pos_of_ne_zero ne) ((padicValNat_dvd_iff_le ne).2 ?_)
    rw [padicValNat.mul pos.ne' hf, ← padicValNat.pow_sub_pow (hl.odd_of_ne_two (by omega)) one
      ((Nat.modEq_iff_dvd' one.le).1 (Nat.ModEq.pow_card_sub_one_eq_one hl cop).symm)
      (hl.coprime_iff_not_dvd.1 (cop.symm.pow_right _)) hf, one_pow,
      ← padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hf one)), hx, pow_right_comm]
    exact dvd.trans (Nat.sub_one_dvd_pow_sub_one ..)
  refine lt_of_le_of_lt (by gcongr) (big f (Nat.le_of_mul_le_mul_left ?_ pos))
  exact he.trans ((Nat.lt_pow_self hl.one_lt).le.trans small)

section Cyclotomic

variable (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (m : ℕ) [NeZero m]
  [IsCyclotomicExtension {m} F L]

include F m in
open Polynomial in
theorem isGalois_cyclotomic [IsGalois ℚ F] : IsGalois ℚ L := by
  obtain ⟨f, sep, _⟩ := IsGalois.is_separable_splitting_field ℚ F
  have : IsSplittingField F L ((cyclotomic m ℚ).map (algebraMap ℚ F)) := by
    rw [map_cyclotomic]
    exact IsCyclotomicExtension.splitting_field_cyclotomic m F L
  have := IsSplittingField.mul (K := F) L f (cyclotomic m ℚ) sep.ne_zero (cyclotomic_ne_zero m ℚ)
  have := Normal.of_isSplittingField (E := L) (f * cyclotomic m ℚ)
  exact {}

theorem card_gal_cyclotomic_le : Fintype.card Gal(L/ℚ) ≤ finrank ℚ F * m := by
  have := IsCyclotomicExtension.isGalois {m} F L
  refine AlgEquiv.card_le.trans ?_
  rw [← finrank_mul_finrank ℚ F L, ← IsGalois.card_aut_eq_finrank F L]
  exact Nat.mul_le_mul_left _ ((Nat.card_le_card_of_injective _
    (Units.val_injective.comp ((IsCyclotomicExtension.zeta_spec m F L).autToPow_injective F))).trans_eq (Nat.card_zmod m))

variable {L}

theorem separating_cyclotomic (𝔓 : HeightOneSpectrum (𝓞 L)) (good : 𝔓.residueChar ∉ Primes.ramified F)
    (cop : 𝔓.residueChar.Coprime m)
    (large : ∀ f ≠ 0, m ∣ 𝔓.residueChar ^ f - 1 → (finrank ℚ F * m) ^ 4 < 𝔓.residueChar ^ f) :
    Separating 𝔓 := by
  classical
  let _ := Ideal.Quotient.field 𝔓.asIdeal
  have : Finite (𝓞 L ⧸ 𝔓.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ 𝔓.ne_bot
  let _ := Fintype.ofFinite (𝓞 L ⧸ 𝔓.asIdeal)
  have : CharP (𝓞 L ⧸ 𝔓.asIdeal) 𝔓.residueChar := ⟨fun n => by
    rw [← 𝔓.natCast_mem_iff, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]⟩
  obtain ⟨f, hp, card⟩ := FiniteField.card (𝓞 L ⧸ 𝔓.asIdeal) 𝔓.residueChar
  have norm : Ideal.absNorm 𝔓.asIdeal = 𝔓.residueChar ^ (f : ℕ) := 
    (Nat.card_eq_fintype_card (α := 𝓞 L ⧸ 𝔓.asIdeal)).trans card
  have hζ := IsCyclotomicExtension.zeta_spec m F L
  have root := hζ.toInteger_isPrimitiveRoot
  have red := root.idealQuotient_mk (I := 𝔓.asIdeal) (norm ▸ (Nat.one_lt_pow f.ne_zero hp.one_lt).ne')
    (norm ▸ cop.pow_left _)
  have inertia (ρ : Gal(L/ℚ)) (h : ∀ r : 𝓞 L, ρ • r - r ∈ 𝔓.asIdeal) : ρ = 1 := by
    have fix (x : F) : ρ (algebraMap F L x) = algebraMap F L x :=
      ActsAsPow.smul_eq_of_not_dvd_discr (σ := ρ) (τ := 1) (n := 1) (Q := 𝔓) (by simpa [ActsAsPow] using h)
        (by simp [ActsAsPow]) (Primes.not_dvd_discr hp good) x
    obtain ⟨i, -, eq⟩ := root.eq_pow_of_pow_eq_one (ξ := ρ • hζ.toInteger)
      (by rw [← smul_pow', root.pow_eq_one, smul_one])
    have mod : i ≡ 1 [MOD m] := by
      rw [red.eq_orderOf, ← (red.isOfFinOrder (NeZero.ne m)).pow_eq_pow_iff_modEq, ← map_pow, eq, pow_one]
      exact Ideal.Quotient.eq.2 (h _)
    rw [pow_eq_pow_of_modEq mod root.pow_eq_one, pow_one] at eq
    have : AlgEquiv.ofRingEquiv (f := ρ.toRingEquiv) fix = 1 :=
      IsCyclotomicExtension.algEquiv_eq_of_apply_eq {m} F L fun n hn _ =>
        ⟨_, hn ▸ hζ, congrArg RingOfIntegers.val eq.symm⟩
    exact AlgEquiv.ext fun x => congr($this x)
  obtain ⟨r, hr⟩ := exists_injective_apply (k := 𝓞 L ⧸ 𝔓.asIdeal)
    (φ := fun σ : Gal(L/ℚ) => (Ideal.Quotient.mk 𝔓.asIdeal).comp (MulSemiringAction.toRingHom _ (𝓞 L) σ))
    (fun σ τ eq => mul_inv_eq_one.1 <| inertia _ fun r => by
      have : σ • τ⁻¹ • r - τ • τ⁻¹ • r ∈ 𝔓.asIdeal := Ideal.Quotient.eq.1 congr($eq (τ⁻¹ • r))
      rwa [smul_inv_smul, ← mul_smul] at this)
    (fun σ => Ideal.Quotient.mk_surjective.comp (MulAction.surjective σ)) (by
      rw [Nat.card_eq_fintype_card, card]
      refine (Nat.pow_le_pow_left (card_gal_cyclotomic_le F L m) 4).trans_lt (large f f.ne_zero ?_)
      exact card ▸ red.dvd_of_pow_eq_one _ (FiniteField.pow_card_sub_one_eq_one _ (red.ne_zero (NeZero.ne m))))
  exact ⟨r, fun σ τ h => hr σ τ (Ideal.Quotient.eq.2 h)⟩

end Cyclotomic

theorem exists_separating (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (s : Finset ℕ)
    (good : ∀ p ∈ s, p ∉ Primes.ramified F) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : Algebra F L),
      ∀ 𝔓 : HeightOneSpectrum (𝓞 L), 𝔓.residueChar ∈ s → Separating 𝔓 := by
  obtain ⟨m, hm, h⟩ := exists_modulus (finrank ℚ F) s
  have : NeZero m := ⟨hm⟩
  refine ⟨CyclotomicField m F, inferInstance, inferInstance, isGalois_cyclotomic F _ m, inferInstance, fun 𝔓 mem => ?_⟩
  obtain ⟨cop, large⟩ := h _ mem 𝔓.residueChar_prime
  exact separating_cyclotomic F m 𝔓 (good _ mem) cop large

end FontaineMazurTheory.Windows
