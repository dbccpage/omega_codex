import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.SaturatedIdeal
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.EndPoint
section

noncomputable section
namespace ChangeOfWeight
namespace PowerIdealIndex

theorem eq_zero_of_pow_mul_eq_zero_of_regular {R : Type} [CommRing R] {a : R} (ha : ∀ x : R, a * x = 0 → x = 0) :
    ∀ m : ℕ, ∀ z : R, a ^ m * z = 0 → z = 0 := by
  intro m
  induction m with
  | zero => intro z hz; simpa using hz
  | succ m ihm =>
    intro z hz
    exact ihm z (ha _ (by rw [← mul_assoc, ← pow_succ']; exact hz))

theorem idx_pow {R : Type} [CommRing R] {a : R} (ha : ∀ x : R, a * x = 0 → x = 0) (n : ℕ) :
    (Ideal.span {a ^ n}).toAddSubgroup.index = (Ideal.span {a}).toAddSubgroup.index ^ n := by
  induction n with
  | zero => simp [Ideal.span_singleton_one]
  | succ n ih =>
    have hinj : Function.Injective (AddMonoidHom.mulLeft (a ^ n)) := by
      intro x y hxy
      have : a ^ n * (x - y) = 0 := by
        rw [mul_sub]; exact sub_eq_zero.2 hxy
      exact sub_eq_zero.1 (eq_zero_of_pow_mul_eq_zero_of_regular ha n _ this)
    have hmap : (Ideal.span {a}).toAddSubgroup.map (AddMonoidHom.mulLeft (a ^ n)) =
        (Ideal.span {a ^ (n + 1)}).toAddSubgroup := by
      ext y
      simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton',
        AddMonoidHom.coe_mulLeft]
      constructor
      · rintro ⟨x, ⟨b, rfl⟩, rfl⟩; exact ⟨b, by ring⟩
      · rintro ⟨b, rfl⟩; exact ⟨b * a, ⟨b, rfl⟩, by ring⟩
    have hrange : (AddMonoidHom.mulLeft (a ^ n)).range = (Ideal.span {a ^ n}).toAddSubgroup := by
      ext y
      simp only [AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton',
        AddMonoidHom.coe_mulLeft]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨x, mul_comm _ _⟩
      · rintro ⟨b, rfl⟩; exact ⟨b, mul_comm _ _⟩
    rw [← hmap, AddSubgroup.index_map_of_injective _ hinj, hrange, ih]
    ring

theorem card_idx {R : Type} [CommRing R] (I : Ideal R) : Nat.card (R ⧸ I) = I.toAddSubgroup.index := rfl

end PowerIdealIndex
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace PowerIdealIndex
section
variable {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]
  (LC : Classicality.LocalDataAtPrime l O E) (v : LC.V)

def coordZ (x : LC.Ov v) (i : Fin (LC.d v)) : ℤ_[l] := ⟨(LC.bs v).repr x i, (LC.int v x).1 x.2 i⟩

theorem coordZ_coe (x : LC.Ov v) (i : Fin (LC.d v)) : ((coordZ LC v x i : ℤ_[l]) : ℚ_[l]) = (LC.bs v).repr x i := rfl

def coordH : LC.Ov v →+ (Fin (LC.d v) → ZMod l) where
  toFun x i := PadicInt.toZMod (coordZ LC v x i)
  map_zero' := by
    funext i
    have : coordZ LC v 0 i = 0 := Subtype.ext (by simp [coordZ_coe])
    simp [this]
  map_add' x y := by
    funext i
    have : coordZ LC v (x + y) i = coordZ LC v x i + coordZ LC v y i := Subtype.ext (by simp [coordZ_coe])
    simp [this]

theorem toZMod_eq_zero (z : ℤ_[l]) : PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

theorem natCast_coe (n : ℕ) : ((n : LC.Ov v) : LC.K v) = algebraMap ℚ_[l] (LC.K v) n := by
  simp

theorem mem_span_l (x : LC.Ov v) :
    x ∈ Ideal.span {(l : LC.Ov v)} ↔ ∀ i, ‖(LC.bs v).repr x i‖ < 1 := by
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, rfl⟩ i
    have e : (((c * (l : LC.Ov v)) : LC.Ov v) : LC.K v) = (l : ℚ_[l]) • (c : LC.K v) := by
      rw [Algebra.smul_def, MulMemClass.coe_mul, natCast_coe, mul_comm]
    rw [e, map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul, Padic.norm_p]
    have h1 : ‖(LC.bs v).repr c i‖ ≤ 1 := (LC.int v c).1 c.2 i
    have h2 : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)
    calc (l : ℝ)⁻¹ * ‖(LC.bs v).repr c i‖ ≤ (l : ℝ)⁻¹ * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact h2
  · intro h
    have hd : ∀ i, (l : ℤ_[l]) ∣ coordZ LC v x i := fun i => (PadicInt.norm_lt_one_iff_dvd _).1 (h i)
    choose w hw using hd
    set y : LC.K v := (l : ℚ_[l])⁻¹ • (x : LC.K v) with hy
    have hr : ∀ i, (LC.bs v).repr y i = (w i : ℚ_[l]) := by
      intro i
      rw [hy, map_smul, Finsupp.smul_apply, smul_eq_mul, ← coordZ_coe, hw i]
      push_cast
      field_simp
    have hyO : y ∈ LC.Ov v := (LC.int v y).2 fun i => by rw [hr i]; exact (w i).2
    refine ⟨⟨y, hyO⟩, Subtype.ext ?_⟩
    rw [MulMemClass.coe_mul, natCast_coe]
    show y * _ = _
    rw [hy, Algebra.smul_def, mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hl0, map_one, one_mul]

theorem card_l : Nat.card (LC.Ov v ⧸ Ideal.span {(l : LC.Ov v)}) = l ^ LC.d v := by
  have hk : (Ideal.span {(l : LC.Ov v)}).toAddSubgroup = (coordH LC v).ker := by
    ext x
    rw [Submodule.mem_toAddSubgroup, mem_span_l, AddMonoidHom.mem_ker, funext_iff]
    refine forall_congr' fun i => ?_
    show _ ↔ PadicInt.toZMod (coordZ LC v x i) = 0
    rw [toZMod_eq_zero]; rfl
  have hs : Function.Surjective (coordH LC v) := by
    intro c
    set x : LC.K v := (LC.bs v).equivFun.symm (fun i => ((c i).val : ℚ_[l])) with hx
    have hr : ∀ i, (LC.bs v).repr x i = ((c i).val : ℚ_[l]) := fun i => by
      rw [← Module.Basis.equivFun_apply, hx, LinearEquiv.apply_symm_apply]
    have hxO : x ∈ LC.Ov v := (LC.int v x).2 fun i => by
      rw [hr i, ← PadicInt.coe_natCast]; exact ((c i).val : ℤ_[l]).2
    refine ⟨⟨x, hxO⟩, funext fun i => ?_⟩
    have : coordZ LC v ⟨x, hxO⟩ i = ((c i).val : ℤ_[l]) := Subtype.ext (by rw [coordZ_coe, hr i, PadicInt.coe_natCast])
    show PadicInt.toZMod (coordZ LC v ⟨x, hxO⟩ i) = c i
    rw [this, map_natCast, ZMod.natCast_zmod_val]
  rw [card_idx, hk, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hs, AddSubgroup.card_top, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]

end
end PowerIdealIndex
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace PowerIdealIndex
section
variable {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]
  (LC : Classicality.LocalDataAtPrime l O E) (v : LC.V)

theorem d_pos : LC.d v ≠ 0 := by
  intro h
  have hs : Subsingleton (LC.K v) := by
    refine ⟨fun a b => (LC.bs v).repr.injective ?_⟩
    ext i
    exact (h ▸ i).elim0
  exact one_ne_zero (Subsingleton.elim (1 : LC.K v) 0)

theorem l_ne : (l : LC.K v) ≠ 0 := by
  rw [← map_natCast (algebraMap ℚ_[l] (LC.K v))]
  exact (map_ne_zero _).2 (by exact_mod_cast (Fact.out : l.Prime).ne_zero)

theorem fac_l : ∃ (m : ℕ) (u : (LC.Ov v)ˣ), (l : LC.Ov v) = (⟨LC.ϖ v, (LC.mem v).1⟩ : LC.Ov v) ^ m * u := by
  obtain ⟨k, u, hu, hu', he⟩ := LC.fac v (Units.mk0 _ (l_ne LC v))
  have he' : (l : LC.K v) = (LC.ϖ v : LC.K v) ^ k * u := by
    have := congrArg Units.val he
    simpa using this
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    refine ⟨m, ⟨⟨u, hu⟩, ⟨_, hu'⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩, Subtype.ext ?_⟩
    simp [he']
  · exfalso
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
    have hinv : ((l : LC.K v))⁻¹ = (LC.ϖ v : LC.K v) ^ n * ((u⁻¹ : (LC.K v)ˣ) : LC.K v) := by
      rw [he', mul_inv, ← zpow_neg, hn, zpow_natCast, Units.val_inv_eq_inv_val]
    have hmem : ((l : LC.K v))⁻¹ ∈ LC.Ov v := by
      rw [hinv]
      exact mul_mem (pow_mem (LC.mem v).1 n) hu'
    have hunit : IsUnit (l : LC.Ov v) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
      simp [mul_inv_cancel₀ (l_ne LC v)]
    have hc := card_l LC v
    rw [Ideal.span_singleton_eq_top.2 hunit, Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩] at hc
    have := (Nat.pow_eq_one.1 hc.symm)
    rcases this with h1 | h1
    · exact (Fact.out : l.Prime).one_lt.ne' h1
    · exact d_pos LC v h1

theorem d_eq {f m : ℕ} {u : (LC.Ov v)ˣ}
    (hc : Nat.card (LC.Ov v ⧸ Ideal.span {(⟨LC.ϖ v, (LC.mem v).1⟩ : LC.Ov v)}) = l ^ f)
    (he : (l : LC.Ov v) = (⟨LC.ϖ v, (LC.mem v).1⟩ : LC.Ov v) ^ m * u) : LC.d v = m * f := by
  have hne : (⟨LC.ϖ v, (LC.mem v).1⟩ : LC.Ov v) ≠ 0 := fun h => (LC.ϖ v).ne_zero (congrArg Subtype.val h)
  have ha : ∀ x : LC.Ov v, (⟨LC.ϖ v, (LC.mem v).1⟩ : LC.Ov v) * x = 0 → x = 0 :=
    fun x h => (mul_eq_zero.1 h).resolve_left hne
  have h1 := card_l LC v
  rw [he, Ideal.span_singleton_mul_right_unit u.isUnit, card_idx, idx_pow ha, ← card_idx, hc, ← pow_mul] at h1
  have h2 : f * m = LC.d v := Nat.pow_right_injective (Fact.out : l.Prime).two_le h1
  rw [← h2, mul_comm]

end
end PowerIdealIndex
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation FramedDeformation.UltralimitQuotients FramedDeformation.PointMovingEquations FramedDeformation.PropagationAssembly

namespace ChangeOfWeight

theorem dimEHolds : ChangeOfWeight.T.PrimeDimensionBound₂ := by
  intro l _ E ϖ b c N d G R₀ R A u J f Λ _ _ _ x j ξ a 𝔮 fd hϖ hc hcN hN hu hQ hx ht hq hJ h0
  obtain ⟨dom, hl, -⟩ := disc_holds l E A u fd hu
  obtain ⟨Q⟩ := (UltralimitQuotients.serEx_holds l E fd).2 R₀ R f
  obtain ⟨K⟩ := UltralimitQuotients.existsChart_holds UltralimitQuotients.split_holds (UltralimitQuotients.proj_holds UltralimitQuotients.derF_holds) UltralimitQuotients.idem_holds
    l E ϖ b N G R₀ R A f Q Λ x j fd hϖ hN dom hl hQ
  have h := UltralimitQuotients.tanR_holds (UltralimitQuotients.relTan_holds UltralimitQuotients.lin_holds UltralimitQuotients.derF_holds)
    l E ϖ b N d G R₀ R A f Q _ K J ξ a fd hϖ
    (fun r a' h => spanAlgebraMapPow_antitone₃ (by omega) (hx _ a' h)) (hJ.trans h0) ht
  have hp : ∀ I : Ideal R.R, I ≤ RingHom.ker ξ → ξ.pt ∈ V R I := fun I hI r hr => by
    have : ξ r = 0 := hI hr
    simp [OPt.pt, this]
  exact ((C.tanDim l E R (J.map f) ξ.pt (d + G) fd (hp _ (hJ.trans h0))).2.1 h 𝔮 hq hJ
    (hp _ h0)).1

end ChangeOfWeight
end
