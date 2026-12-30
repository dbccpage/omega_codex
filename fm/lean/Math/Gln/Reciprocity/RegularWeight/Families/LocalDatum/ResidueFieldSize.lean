import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.GeneralLinearDatum
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
section

open NumberField
open AdelicSymplecticBasics (Fv)

noncomputable section
namespace ChangeOfWeight
namespace RefinedLimitAtPlace
def ResidueFieldCard : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : CharactersWithLocalConditions.Fld) [NumberField L] [IsCMField L] (O E : Type) [CommRing O] [Field E]
  [Algebra O E] [Algebra ℚ_[l] E] (LA : Classicality.LocalDataAtPrime l O E) (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* Fv L (pa v)),
  Classicality.IsLocA LA pa κa → ∀ v, Nat.card (LA.Ov v ⧸ Ideal.span {(⟨LA.ϖ v, (LA.mem v).1⟩ : LA.Ov v)}) = UnitarySimilitudeShimura.qw (pa v)
end RefinedLimitAtPlace
end ChangeOfWeight
end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Fv)

noncomputable section
namespace ChangeOfWeight
namespace CompletionEmbedding

variable {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]

theorem span_eq_max (LA : Classicality.LocalDataAtPrime l O E) (v : LA.V) :
    Ideal.span {(⟨LA.ϖ v, (LA.mem v).1⟩ : LA.Ov v)} = IsLocalRing.maximalIdeal (LA.Ov v) := by
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    apply (LA.mem v).2
    have h1 : ((↑u⁻¹ : LA.Ov v) : LA.K v) * (LA.ϖ v : LA.K v) = 1 := by
      have := congrArg (fun z : LA.Ov v => (z : LA.K v)) u.inv_mul
      simpa [hu] using this
    rw [Units.val_inv_eq_inv_val, ← eq_inv_of_mul_eq_one_left h1]
    exact (↑u⁻¹ : LA.Ov v).2
  · intro x hx
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx
    by_cases h0 : (x : LA.K v) = 0
    · have : x = 0 := Subtype.ext h0
      rw [this]; exact Ideal.zero_mem _
    obtain ⟨k, u, hu1, hu2, hx'⟩ := LA.fac v (Units.mk0 _ h0)
    have hxv : (x : LA.K v) = (LA.ϖ v : LA.K v) ^ k * u := by
      have := congrArg Units.val hx'
      simpa [Units.val_zpow_eq_zpow_val] using this
    by_cases hk : 0 < k
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
      rw [Ideal.mem_span_singleton']
      refine ⟨⟨(LA.ϖ v : LA.K v) ^ n * u, mul_mem (pow_mem (LA.mem v).1 n) hu1⟩, ?_⟩
      apply Subtype.ext
      show (LA.ϖ v : LA.K v) ^ n * u * LA.ϖ v = x
      rw [hxv, zpow_add₀ (LA.ϖ v).ne_zero, zpow_one, zpow_natCast]
      ring
    · exfalso
      apply hx
      obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
      have hinv : (x : LA.K v)⁻¹ = (LA.ϖ v : LA.K v) ^ n * ((u⁻¹ : (LA.K v)ˣ) : LA.K v) := by
        rw [hxv, hn, zpow_neg, zpow_natCast, mul_inv, inv_inv, Units.val_inv_eq_inv_val]
      have hm : (x : LA.K v)⁻¹ ∈ LA.Ov v := by
        rw [hinv]; exact mul_mem (pow_mem (LA.mem v).1 n) hu2
      have he : x * ⟨_, hm⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
      exact ⟨⟨x, ⟨_, hm⟩, he, by rw [mul_comm]; exact he⟩, rfl⟩

end CompletionEmbedding

theorem residueFieldCard_holds : ChangeOfWeight.RefinedLimitAtPlace.ResidueFieldCard := by
  intro l _ L _ _ O E _ _ _ _ LA pa κa hloc v
  rw [CompletionEmbedding.span_eq_max LA v, ← NonPolarizableAndCovers.UniformiserPowerNorm.absNorm_w, ← AutomorphyLiftingStatement.card_res]
  let φ : LA.Ov v ≃+* (pa v).adicCompletionIntegers L :=
    { toFun := fun x => ⟨κa v x, by
        rw [HeightOneSpectrum.mem_adicCompletionIntegers]; exact (hloc.int v x).1 x.2⟩
      invFun := fun y => ⟨(κa v).symm y, (hloc.int v _).2 (by
        rw [RingEquiv.apply_symm_apply]; exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 y.2)⟩
      left_inv := fun x => Subtype.ext ((κa v).symm_apply_apply x)
      right_inv := fun y => Subtype.ext ((κa v).apply_symm_apply y)
      map_mul' := fun x y => Subtype.ext (map_mul (κa v) (x : LA.K v) y)
      map_add' := fun x y => Subtype.ext (map_add (κa v) (x : LA.K v) y) }
  exact Nat.card_congr (IsLocalRing.ResidueField.mapEquiv φ).toEquiv

end ChangeOfWeight
end
end
