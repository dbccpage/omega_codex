import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.GeneralLinearDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount

open NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility.LocalResidueCardinality
variable {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]

theorem span_unif (LA : Classicality.LocalDataAtPrime l O E) (v : LA.V) :
    Ideal.span {(⟨LA.ϖ v, (LA.mem v).1⟩ : LA.Ov v)} = maximalIdeal (LA.Ov v) := by
  apply le_antisymm
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    intro hu
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    apply (LA.mem v).2
    have h1 : ((LA.ϖ v : LA.K v)) * (w : LA.K v) = 1 := by
      have := congrArg Subtype.val hw; simpa using this
    have h2 : (((LA.ϖ v)⁻¹ : (LA.K v)ˣ) : LA.K v) = (w : LA.K v) := by
      rw [Units.val_inv_eq_inv_val]; exact inv_eq_of_mul_eq_one_right h1
    rw [h2]; exact w.2
  · intro x hx
    rw [mem_maximalIdeal, mem_nonunits_iff] at hx
    by_cases h0 : (x : LA.K v) = 0
    · have : x = 0 := Subtype.ext h0
      rw [this]; exact Ideal.zero_mem _
    obtain ⟨k, u, hu, hu', hxu⟩ := LA.fac v (Units.mk0 _ h0)
    have hx' : (x : LA.K v) = ((LA.ϖ v ^ k : (LA.K v)ˣ) : LA.K v) * u := by
      have := congrArg Units.val hxu; simpa using this
    rcases le_or_gt k 0 with hk | hk
    · exfalso; apply hx
      refine IsUnit.of_mul_eq_one (⟨((LA.ϖ v ^ (-k) * u⁻¹ : (LA.K v)ˣ) : LA.K v), ?_⟩ : LA.Ov v) ?_
      · obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat hk
        rw [hn, neg_neg, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
        exact mul_mem (pow_mem (LA.mem v).1 _) hu'
      · apply Subtype.ext
        simp only [MulMemClass.coe_mul, OneMemClass.coe_one]
        rw [hx', ← Units.val_mul]
        simp [zpow_neg, mul_comm, mul_assoc, mul_left_comm]
        exact mul_inv_cancel₀ (zpow_ne_zero _ (LA.ϖ v).ne_zero)
    · obtain ⟨n, hn0⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k - 1)
      have hn : k = (n : ℤ) + 1 := by omega
      rw [Ideal.mem_span_singleton']
      refine ⟨⟨((LA.ϖ v : LA.K v)) ^ n * u, mul_mem (pow_mem (LA.mem v).1 _) hu⟩, Subtype.ext ?_⟩
      simp only [MulMemClass.coe_mul]
      rw [hx', hn]
      simp [zpow_add, zpow_natCast, pow_succ, mul_comm, mul_left_comm]
theorem card_eq_absNorm {L : Fld} [NumberField L] [IsCMField L] {LA : Classicality.LocalDataAtPrime l O E}
    {pa : LA.V → AdelicSymplecticBasics.Pl L} {κa : ∀ v, LA.K v ≃+* AdelicSymplecticBasics.Fv L (pa v)} (h : Classicality.IsLocA LA pa κa) (v : LA.V) :
    Nat.card (LA.Ov v ⧸ Ideal.span {(⟨LA.ϖ v, (LA.mem v).1⟩ : LA.Ov v)}) = Ideal.absNorm (pa v).asIdeal := by
  rw [span_unif]
  have m1 : ∀ x, x ∈ LA.Ov v ↔ κa v x ∈ (pa v).adicCompletionIntegers L := fun x => by
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, h.int]
  let φ : LA.Ov v ≃+* (pa v).adicCompletionIntegers L :=
    { toFun := fun x => ⟨κa v x.1, (m1 _).1 x.2⟩
      invFun := fun y => ⟨(κa v).symm y.1, (m1 _).2 (by simp)⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  have := Nat.card_congr (IsLocalRing.ResidueField.mapEquiv φ).toEquiv
  rw [AutomorphyLiftingStatement.card_res] at this
  exact this
theorem phi_inj {O' : Subring E} {LB : ChangeOfWeight.LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime l O E} (D : PhiModuleTheory.D.LocalDataDictionary O' LB LC) :
    Function.Injective D.φ := by
  intro δ δ' h
  apply Subtype.ext
  ext i j
  apply D.op.injective
  funext w
  apply Subtype.ext
  rw [← D.φ_eq, ← D.φ_eq, h]
end SemistableCompatibility.LocalResidueCardinality
