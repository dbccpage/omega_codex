import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.FamilyValuations
import Gln.Reciprocity.RegularWeight.AbelianVarieties.HeckeIsogenies.CentralMultiplierIsogeny
import Gln.Reciprocity.RegularWeight.Families.CoefficientBaseChange.TransportLemmas
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Reciprocity.RegularWeight.AbelianVarieties.HeckeIsogenies.IsogenyPoints
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.HeckeMapsAndModels
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.FrobeniusCosetAdjustment
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.CentralMultiplierArithmetic
open UnitaryShimuraModels UnitaryShimuraModels.LocalAnnihilatorLattice UnitaryShimuraModels.HeckeRelationCalculus NumberField IsDedekindDomain IwahoriModel.IwahoriLevelModel₂.TorsionValuationIsogeny

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k}

theorem core_gen (l : Loc D w) (A : D.V →+ D.V) (hAz : ∀ (z : D.Z) (v : D.V), A ((z : D.O) • v) = (z : D.O) • A v)
    (C : Matrix (Fin D.N) (Fin D.N) (Kw w)) (hAι : ∀ Y, A (l.ι Y) = l.ι (C * Y)) (hI : IsIntegralMatrix₅ C)
    (m : ℕ) (hm : 0 < m) (hmΛ : ∀ v ∈ D.Λ, m • A v ∈ D.Λ) (K : ℕ) :
    ∃ z : D.Z, D.τ z - 1 ∈ w.asIdeal ^ K ∧ ∀ v ∈ D.Λ, (z : D.O) • A v ∈ D.Λ := by
  obtain ⟨a, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' l.p l.prime.ne_one
  obtain ⟨n, e, s, hes, he⟩ := idem_w l a K
  have hcop : Nat.Coprime m' (l.p ^ (K + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd l.prime).2 hm')))
  have hm0 : 0 < m' := Nat.pos_of_ne_zero fun h => by simp [h] at hm
  set c₁ := m' ^ Nat.totient (l.p ^ (K + 1))
  have hc1 : 1 ≤ c₁ := Nat.one_le_pow _ _ hm0
  obtain ⟨d, hd⟩ : m' ∣ c₁ := dvd_pow_self m' (Nat.totient_pos.2 (pow_pos l.prime.pos _)).ne'
  obtain ⟨q, hq⟩ : l.p ^ (K + 1) ∣ c₁ - 1 := (Nat.modEq_iff_dvd' hc1).1 (Nat.ModEq.pow_totient hcop).symm
  have hq' : c₁ = l.p ^ (K + 1) * q + 1 := by omega
  refine ⟨(c₁ : D.Z) * e, ?_, fun v hv => ?_⟩
  · have e1 : D.τ ((c₁ : D.Z) * e) - 1 =
        ((l.p : 𝓞 k) ^ (K + 1) * (q : 𝓞 k)) * D.τ e + (D.τ e - 1) := by
      rw [map_mul, map_natCast, hq']; push_cast; ring
    rw [e1]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ ?_)) he
    exact Ideal.pow_le_pow_right (Nat.le_succ K) (Ideal.pow_mem_pow l.p_mem _)
  · have hpa : 0 < l.p ^ a := pow_pos l.prime.pos a
    set t : D.V := ((l.p ^ a : ℕ) : ℚ)⁻¹ • v
    have ht : (l.p ^ a) • t = v := div_nsmul _ hpa v
    have hpt : ((l.p ^ a : ℕ) : D.Z) ∈ Ann D t := ann_nat.2 (by rw [ht]; exact hv)
    have hb : l.b₀ ^ (n + a) * e ∈ Ann D t := by
      rw [pow_add, mul_right_comm, hes]
      refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ ?_)
      push_cast at hpt; exact hpt
    have hb' : (l.b₀ : D.O) ^ (n + a) • (e : D.O) • t ∈ D.Λ := by
      have := hb
      rw [mem_Ann, Subring.coe_mul, mul_smul] at this
      push_cast at this; exact this
    have hp' : l.p ^ (n + a) • (e : D.O) • t ∈ D.Λ := by
      rw [pow_add, mul_smul, smul_comm (l.p ^ a) (e : D.O) t, ht]
      exact nsmul_mem (D.Λ.smul_mem _ hv) _
    obtain ⟨Y₀, hY₀⟩ := l.ι_range ((e : D.O) • t) ⟨n + a, hb', hp'⟩
    have hev : (e : D.O) • v = l.ι ((l.p ^ a) • Y₀) + (l.p ^ a) • ((e : D.O) • t - l.ι Y₀) := by
      rw [map_nsmul, smul_sub, add_sub_cancel, smul_comm, ht]
    have hYint : IsIntegralMatrix₅ ((l.p ^ a) • Y₀) := (l.ι_mem _).1 (by
      have := D.Λ.sub_mem (D.Λ.smul_mem (e : D.O) hv) (nsmul_mem hY₀ (l.p ^ a))
      rwa [hev, add_sub_cancel_right] at this)
    rw [Subring.coe_mul, mul_smul, ← hAz e v, hev, map_add, smul_add, hAι, map_nsmul]
    refine D.Λ.add_mem (D.Λ.smul_mem _ ((l.ι_mem _).2 (IwahoriModel.IwahoriLevelModel₂.TorsionValuationIsogeny.integralMatrix_mul_local hI hYint))) ?_
    refine ann_nat.2 ?_
    rw [hd, ← mul_smul, show m' * d * l.p ^ a = d * (l.p ^ a * m') by ring, mul_smul]
    exact nsmul_mem (hmΛ _ hY₀) d

end NonPolarizableAndCovers.CentralMultiplierArithmetic
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.CentralMultiplierArithmetic
open UnitaryShimuraModels UnitaryShimuraModels.LocalAnnihilatorLattice UnitaryShimuraModels.HeckeRelationCalculus NumberField IsDedekindDomain IwahoriModel.IwahoriLevelModel₂.TorsionValuationIsogeny

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k}

theorem iota_cen (l : Loc D w) (z : D.Z) (Y : Matrix (Fin D.N) (Fin D.N) (Kw w)) :
    (z : D.O) • l.ι Y = l.ι (integersToCompletion w (D.τ z) • Y) := by
  rw [← l.ι_lin, l.ρ_cen]; congr 1; ext i j; simp [mul_comm]

theorem iota_inv (l : Loc D w) (M : ℕ) (hM : 0 < M) (Y : Matrix (Fin D.N) (Fin D.N) (Kw w)) :
    (M : ℚ)⁻¹ • l.ι Y = l.ι ((M : Kw w)⁻¹ • Y) := by
  have hM' : (M : Kw w) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hQ : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have h1 : l.ι Y = (M : ℚ) • l.ι ((M : Kw w)⁻¹ • Y) := by
    rw [Nat.cast_smul_eq_nsmul ℚ, ← map_nsmul, ← Nat.cast_smul_eq_nsmul (Kw w), smul_inv_smul₀ hM']
  rw [h1, inv_smul_smul₀ hQ]

end NonPolarizableAndCovers.CentralMultiplierArithmetic

namespace NonPolarizableAndCovers
open UnitaryShimuraModels UnitaryShimuraModels.LocalAnnihilatorLattice UnitaryShimuraModels.HeckeRelationCalculus NumberField IsDedekindDomain IwahoriModel.IwahoriLevelModel₂.TorsionValuationIsogeny NonPolarizableAndCovers.CentralMultiplierArithmetic

theorem arithPi_holds : NonPolarizableAndCovers.ArithPi := by
  intro k _ _ D w l δ cc n hcw hv
  set M : ℕ := l.p ^ n.natAbs with hMdef
  have hM : 0 < M := pow_pos l.prime.pos _
  have hMk : (M : Kw w) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hvM : Valued.v (integersToCompletion w (M : 𝓞 k)) = Valued.v (M : Kw w) := by rw [map_natCast]
  have hv0 : Valued.v (integersToCompletion w (M : 𝓞 k)) ≠ 0 := by rw [hvM]; exact (Valuation.ne_zero_iff _).2 hMk
  set e : ℤ := -WithZero.log (Valued.v (integersToCompletion w (M : 𝓞 k))) with he
  have hve : Valued.v (integersToCompletion w (M : 𝓞 k)) = WithZero.exp (-e) := by rw [he, neg_neg, WithZero.exp_log hv0]
  have hle : (n.natAbs : ℤ) ≤ e := by
    have h1 := val_mem_pow (w := w) (K := n.natAbs) (x := (M : 𝓞 k))
      (by rw [hMdef, Nat.cast_pow]; exact Ideal.pow_mem_pow l.p_mem _)
    rw [hve, WithZero.exp_le_exp] at h1; omega
  have hn : n ≤ e := le_trans Int.le_natAbs hle
  set j := (e - n).toNat
  have hj : (j : ℤ) = e - n := Int.toNat_of_nonneg (by omega)
  set c : Kw w := integersToCompletion w (D.τ l.b₀) ^ j * cc * (M : Kw w)⁻¹ with hcdef
  have hc : Valued.v c = 1 := by
    rw [hcdef, map_mul, map_mul, map_pow, l.b₀_val, hv, map_inv₀, ← hvM, hve, ← WithZero.exp_nsmul,
      ← WithZero.exp_neg, ← WithZero.exp_add, ← WithZero.exp_add, ← WithZero.exp_zero]
    congr 1
    rw [nsmul_eq_mul]; omega
  obtain ⟨m0, hm0, hm0Λ⟩ := D.G_commensurable δ⁻¹
  let A : D.V →+ D.V :=
    { toFun := fun v => (l.b₀ : D.O) ^ j • δ⁻¹ • ((M : ℚ)⁻¹ • v)
      map_zero' := by simp
      map_add' := fun x y => by simp only [smul_add] }
  have hAz : ∀ (z : D.Z) (v : D.V), A ((z : D.O) • v) = (z : D.O) • A v := by
    intro z v
    show (l.b₀ : D.O) ^ j • δ⁻¹ • ((M : ℚ)⁻¹ • (z : D.O) • v) =
      (z : D.O) • (l.b₀ : D.O) ^ j • δ⁻¹ • ((M : ℚ)⁻¹ • v)
    rw [show (M : ℚ)⁻¹ • (z : D.O) • v = (z : D.O) • ((M : ℚ)⁻¹ • v) from
      (map_rat_smul (DistribSMul.toAddMonoidHom D.V (z : D.O)) _ v).symm, D.G_lin δ⁻¹ (z : D.O),
      ← mul_smul, ← mul_smul, Subring.mem_center_iff.1 z.2]
  have hAι : ∀ Y, A (l.ι Y) = l.ι ((c • (1 : Matrix (Fin D.N) (Fin D.N) (Kw w))) * Y) := by
    intro Y
    show (l.b₀ : D.O) ^ j • δ⁻¹ • ((M : ℚ)⁻¹ • l.ι Y) = _
    rw [iota_inv l M hM, l.smul_embedding_eq_localMatrix_mul, hcw, ← coe_pow', iota_cen, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul,
      map_pow, map_pow]
    congr 1
    rw [smul_smul, smul_smul, hcdef, mul_assoc]
  have hC : IsIntegralMatrix₅ (c • (1 : Matrix (Fin D.N) (Fin D.N) (Kw w))) := fun i i' => by
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, hc, one_mul, Matrix.one_apply]
    split_ifs <;> simp
  have hmΛ : ∀ v ∈ D.Λ, (M * m0) • A v ∈ D.Λ := by
    intro v hv
    show (M * m0) • ((l.b₀ : D.O) ^ j • δ⁻¹ • ((M : ℚ)⁻¹ • v)) ∈ D.Λ
    rw [smul_comm (M * m0) _ _, mul_comm M m0, mul_smul, smul_comm M δ⁻¹, div_nsmul M hM v]
    exact D.Λ.smul_mem _ (hm0Λ v hv)
  obtain ⟨z0, hz0, hz0Λ⟩ := core_gen l A hAz _ hAι hC (M * m0) (Nat.mul_pos hM hm0) hmΛ 1
  have hτ1 : Valued.v (integersToCompletion w (D.τ z0)) = 1 := by
    have h1 := val_mem_pow (w := w) hz0
    rw [map_sub, map_one] at h1
    have hlt : Valued.v (integersToCompletion w (D.τ z0) - 1) < 1 :=
      h1.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
    rw [show integersToCompletion w (D.τ z0) = 1 + (integersToCompletion w (D.τ z0) - 1) by ring]
    exact Valuation.map_one_add_of_lt _ hlt
  refine ⟨z0 * l.b₀ ^ j, M, e, hM, hve, ?_, fun v hv => ?_⟩
  · rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hτ1, one_mul, l.b₀_val, ← WithZero.exp_nsmul, ← hj]
    congr 1
    rw [nsmul_eq_mul]; ring
  · rw [Subring.coe_mul, coe_pow', mul_smul]
    exact hz0Λ v hv

end NonPolarizableAndCovers
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace NonPolarizableAndCovers.IsogenyBaseChangeLift
open UnitaryShimuraModels UnitaryShimuraModels.AbS
variable {T T' : Type} [CommRing T] [CommRing T'] {g g' g'' : ℕ}

theorem lift_ex {σ : T →+* T'} {X : AbS T g} {X' : AbS T' g} {Y : AbS T g'} {Y' : AbS T' g'} {gX : X'.A ⟶ X.A}
    {gY : Y'.A ⟶ Y.A} (hX : IsBC σ X X' gX) (hY : IsBC σ Y Y' gY) (φ : Hom X Y) :
    ∃ φ' : Hom X' Y', Hom.m φ' ≫ gY = gX ≫ Hom.m φ := by
  obtain ⟨b, hb⟩ := bcHom_holds T T' σ g g' X X' gX Y Y' gY hX hY
  exact ⟨b φ, (hb φ).1⟩

theorem lift_uniq {σ : T →+* T'} {X : AbS T g} {X' : AbS T' g} {Y : AbS T g'} {Y' : AbS T' g'} {gX : X'.A ⟶ X.A}
    {gY : Y'.A ⟶ Y.A} (hX : IsBC σ X X' gX) (hY : IsBC σ Y Y' gY) {φ : Hom X Y} {a b : Hom X' Y'}
    (ha : Hom.m a ≫ gY = gX ≫ Hom.m φ) (hb : Hom.m b ≫ gY = gX ≫ Hom.m φ) : a = b := by
  obtain ⟨c, hc⟩ := bcHom_holds T T' σ g g' X X' gX Y Y' gY hX hY
  rw [(hc φ).2 a ha, (hc φ).2 b hb]

theorem lift_nsmul {σ : T →+* T'} {X : AbS T g} {X' : AbS T' g} {gX : X'.A ⟶ X.A} (hX : IsBC σ X X' gX) (n : ℕ)
    {w : Hom X' X'} (h : Hom.m w ≫ gX = gX ≫ Hom.m (n • Hom.id X)) : w = n • Hom.id X' := by
  obtain ⟨c, hc⟩ := bcHom_holds T T' σ g g X X' gX X X' gX hX hX
  have e : c (Hom.id X) = Hom.id X' := ((hc _).2 (Hom.id X') (by
    show 𝟙 _ ≫ gX = gX ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])).symm
  rw [(hc _).2 w h, map_nsmul, e]

theorem lift_comp {X X' Y Y' Z Z' : SmallScheme₄} {a : X ⟶ Y} {a' : X' ⟶ Y'} {b : Y ⟶ Z} {b' : Y' ⟶ Z'} {gX : X' ⟶ X}
    {gY : Y' ⟶ Y} {gZ : Z' ⟶ Z} (h : a' ≫ gY = gX ≫ a) (h' : b' ≫ gZ = gY ≫ b) :
    (a' ≫ b') ≫ gZ = gX ≫ a ≫ b := by
  rw [Category.assoc, h', reassoc_of% h]

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D}

theorem lift_pack {σ : T →+* T'} {u : NaiveModuliObject₂ i' T} {u' : NaiveModuliObject₂ i' T'} {v : NaiveModuliObject₂ i T} {v' : NaiveModuliObject₂ i T'}
    {G : u'.X.A ⟶ u.X.A} {G' : v'.X.A ⟶ v.X.A} (hu : u.IsNaiveObjectBaseChange₂ σ u' G) (hv : v.IsNaiveObjectBaseChange₂ σ v' G') {φ : Hom u.X v.X}
    {ψ : Hom v.X u.X} {n : ℕ} (o₁ : IsOrderLinearHom u.ι v.ι φ) (o₂ : IsOrderLinearHom v.ι u.ι ψ) (e₁ : Hom.comp ψ φ = n • Hom.id _)
    (e₂ : Hom.comp φ ψ = n • Hom.id _) :
    ∃ (φ' : Hom u'.X v'.X) (ψ' : Hom v'.X u'.X), Hom.m φ' ≫ G' = G ≫ Hom.m φ ∧ Hom.m ψ' ≫ G = G' ≫ Hom.m ψ ∧
      IsOrderLinearHom u'.ι v'.ι φ' ∧ IsOrderLinearHom v'.ι u'.ι ψ' ∧ Hom.comp ψ' φ' = n • Hom.id _ ∧ Hom.comp φ' ψ' = n • Hom.id _ := by
  obtain ⟨φ', h₁⟩ := lift_ex hu.1 hv.1 φ
  obtain ⟨ψ', h₂⟩ := lift_ex hv.1 hu.1 ψ
  refine ⟨φ', ψ', h₁, h₂, fun b => ?_, fun b => ?_, lift_nsmul hu.1 n ?_, lift_nsmul hv.1 n ?_⟩
  · refine lift_uniq hu.1 hv.1 (φ := Hom.comp φ (End.h (u.ι b))) (lift_comp (hu.2.1 b) h₁) ?_
    rw [o₁ b]
    exact lift_comp h₁ (hv.2.1 b)
  · refine lift_uniq hv.1 hu.1 (φ := Hom.comp ψ (End.h (v.ι b))) (lift_comp (hv.2.1 b) h₂) ?_
    rw [o₂ b]
    exact lift_comp h₂ (hu.2.1 b)
  · rw [← e₁]
    exact lift_comp h₁ h₂
  · rw [← e₂]
    exact lift_comp h₂ h₁
theorem isLevelImageBy_iso_transfer {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {p : InfiniteLevelPoint₂ D s} {u u' : NaiveModuliObject₂ i Ω} {θ : Hom p.X u.X} (h : LevelIsogenyConditions.IsLevelImageBy i p u θ)
    (e : u.Iso u') : ∃ θ', LevelIsogenyConditions.IsLevelImageBy i p u' θ' := by
  obtain ⟨ι, hι, l, q, a1, a2⟩ := e
  obtain ⟨hθ, hl, hp, h1, h2⟩ := h
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  have hL' : Inv u'.u.pol := u'.u.pol_isInvertible
  refine ⟨Hom.comp ι θ, by simp only [Hom.comp_m]; infer_instance, HeckeRelationCalculus.oLinear_comp hl l,
    (UnitaryShimuraModels.Lvc.lIso_pb_iff_pbc_cl_eq hL' (Cl.invertible_tensorPower p.inv _)).2 ?_, fun j => ?_, fun j => ?_⟩
  · rw [Hom.comp_m, ← (UnitaryShimuraModels.Lvc.lIso_pb_iff_pbc_cl_eq hL (Cl.invertible_tensorPower p.inv _)).1 hp, ← (UnitaryShimuraModels.Lvc.lIso_pb_iff_pbc_cl_eq hL' hL).1 q, Cl.picPullback_comp]
  · rw [Hom.comp_m, ← Category.assoc, h1]; exact (Category.assoc _ _ _).trans (congrArg _ (a1 j))
  · rw [Hom.comp_m, ← Category.assoc, h2]; exact (Category.assoc _ _ _).trans (congrArg _ (a2 j))

end NonPolarizableAndCovers.IsogenyBaseChangeLift
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
noncomputable section
namespace NonPolarizableAndCovers
open UnitarySimilitudeShimura UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels LevelIsogenyConditions IsogenyBaseChangeLift

theorem famIsogOf_holds : FamIsogOf := by
  intro ip gi c T L w l ψ i hi S M e hMf hpt δ K' s' s₀ h₁ h₂
  obtain ⟨SK, ε, hε, hεpt⟩ := gi c T L w l ψ i hi S M e hMf hpt
  obtain ⟨j, h, rfl⟩ := (L.sm _).1 s'
  have m1 : ∀ a ∈ cj h (c.b.K j), h⁻¹ * a * h ∈ c.b.K j := by
    rintro _ ⟨a, ha, rfl⟩; simpa [mul_assoc] using ha
  have m2 : ∀ a ∈ c.b.K j, h⁻¹⁻¹ * a * h⁻¹ ∈ cj h (c.b.K j) := fun a ha => ⟨a, ha, by simp⟩
  have k1 : ∀ a ∈ c.b.K j, (h⁻¹ * 1)⁻¹ * a * (h⁻¹ * 1) ∈ c.b.K i := fun a ha => by
    have := h₁ _ (m2 a ha); simpa [mul_assoc] using this
  have k2 : ∀ a ∈ c.b.K j, (h⁻¹ * δ)⁻¹ * a * (h⁻¹ * δ) ∈ c.b.K i := fun a ha => by
    have := h₂ _ (m2 a ha); simpa [mul_assoc] using this
  obtain ⟨Sj⟩ := sh_k Done.shEx rfl j
  obtain ⟨εj, hεj⟩ := iso_ex L rfl Sj
  obtain ⟨a₁, hk₁, -, -, q₁⟩ := exists_heckeMap_eq_transition₂ L Done.genFib Done.heckeMap glue_holds₂ Done.entry rfl Sj SK hεj hε _ (smK L j) s₀ k1
  obtain ⟨a₂, hk₂, -, -, q₂⟩ := exists_heckeMap_eq_transition₂ L Done.genFib Done.heckeMap glue_holds₂ Done.entry rfl Sj SK hεj hε _ (smK L j) s₀ k2
  have inj : Function.Injective (algebraMap (𝓞 c.k) c.k) := RingOfIntegers.coe_injective
  have lv : ∀ g, (∀ a ∈ c.b.K j, g⁻¹ * a * g ∈ c.b.K i) →
      ∀ a ∈ j.K, (c.b.eG.symm g)⁻¹ * a * c.b.eG.symm g ∈ i.K := fun g hg a ha => by
    rw [← mem_K, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]; exact hg _ (mem_K.2 ha)
  obtain ⟨mA, nA, hmA, hdA, hnA, hA⟩ := ip c.k c.D i j _ c.k _ SK Sj a₁ inj (lv _ k1) hk₁
  obtain ⟨mB, nB, hmB, hdB, hnB, hB⟩ := ip c.k c.D i j _ c.k _ SK Sj a₂ inj (lv _ k2) hk₂
  have hm₀ : ∀ g (hg : ∀ a ∈ cj h (c.b.K j), g⁻¹ * a * g ∈ c.b.K i) hg',
      T.t h _ _ s' (smK L j) m1 ≫ T.t (h⁻¹ * g) (c.b.K j) (c.b.K i) (smK L j) s₀ hg' = T.t g _ _ s' s₀ hg := by
    intro g hg hg'
    rw [T.t_comp _ _ _ _ _ _ _ _ _ _ (by simpa using hg)]
    congr 1; simp
  refine ⟨nA / mA * mB, Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hnA hdA) hmA) hmB, ?_⟩
  intro A _ y s u₁ u₂ hy e₁ e₂
  have x₁ : (y ≫ T.t h _ _ s' (smK L j) m1 ≫ εj.hom) ≫ a₁ ≫ SK.c = SK.pt s u₁ := by
    rw [← hεpt A s u₁ (y ≫ T.t 1 _ _ s' s₀ h₁) (by rw [Category.assoc, T.t_over, hy]) (by rw [Category.assoc]; exact e₁)]
    simp only [Category.assoc]; rw [reassoc_of% q₁, reassoc_of% (hm₀ 1 h₁ k1)]
  have x₂ : (y ≫ T.t h _ _ s' (smK L j) m1 ≫ εj.hom) ≫ a₂ ≫ SK.c = SK.pt s u₂ := by
    rw [← hεpt A s u₂ (y ≫ T.t δ _ _ s' s₀ h₂) (by rw [Category.assoc, T.t_over, hy]) (by rw [Category.assoc]; exact e₂)]
    simp only [Category.assoc]; rw [reassoc_of% q₂, reassoc_of% (hm₀ δ h₂ k2)]
  have xf : (y ≫ T.t h _ _ s' (smK L j) m1 ≫ εj.hom) ≫ Sj.f = UnitaryShimuraModels.spm s := by
    rw [Category.assoc, Category.assoc, hεj.1, T.t_over, hy]
  obtain ⟨u, hu⟩ := Sj.pt_surj s ((y ≫ T.t h _ _ s' (smK L j) m1 ≫ εj.hom) ≫ Sj.c) (by rw [Category.assoc]; exact xf)
  obtain ⟨φA, ψA, oA, oA', eA, eA', FA⟩ := hA A (y ≫ T.t h _ _ s' (smK L j) m1 ≫ εj.hom) s u u₁ hu.symm x₁
  obtain ⟨φB, ψB, oB, oB', eB, eB', FB⟩ := hB A (y ≫ T.t h _ _ s' (smK L j) m1 ≫ εj.hom) s u u₂ hu.symm x₂
  refine ⟨Hom.comp φB ψA, HeckeRelationCalculus.oLinear_comp oA' oB, ?_⟩
  intro σ v₁ v₂ g₁ g₂ Φ' q q' θ θ' b₁ b₂ hΦ hq hr L₁ L₂ x
  obtain ⟨q₀, hq₀⟩ := L.surj (T.act (L.cls q) h)
  obtain ⟨u₀, hu₀⟩ := Done.entry _ c.D _ _ j q₀
  have pσ : UnitaryShimuraModels.spm σ ≫ (y ≫ T.t h _ _ s' (smK L j) m1 ≫ εj.hom) ≫ Sj.c = Sj.pt (algebraMap c.k Qb) u₀ := by
    rw [← hεj.2 q₀ u₀ hu₀, hq₀, ← T.pt_t _ _ _ s' (smK L j) m1, ← hq]; simp only [Category.assoc]
  have sv : σ.comp s = algebraMap c.k Qb :=
    SpecialisationMapLemmas.eq_of_specMap_eq₃ (by rw [SpecialisationMapLemmas.specMap_comp₂₄, ← hy, ← Category.assoc, hq]; exact (T.pt _ _).2)
  obtain ⟨w₀, Gw, Cw⟩ := (Done.moduliObjectBaseChange_holds c.k c.D A Qb σ).1 j u
  have hw : Sj.pt (algebraMap c.k Qb) u₀ = Sj.pt (algebraMap c.k Qb) w₀ := by
    rw [← pσ, ← sv, Sj.pt_bc s σ u w₀ Gw Cw, hu]
  obtain ⟨θ₀, hθ₀⟩ := hu₀
  obtain ⟨θw, Lw⟩ := isLevelImageBy_iso_transfer (θ := θ₀) hθ₀ ((Sj.pt_iff _ u₀ w₀).1 hw)
  obtain ⟨αφ, αψ, lA, lA', -, -, eα, -⟩ := lift_pack Cw b₁ oA oA' eA eA'
  obtain ⟨βφ, -, lB, -, -, -, -, -⟩ := lift_pack Cw b₂ oB oB' eB eB'
  have r₁ : UnitaryShimuraModels.Rel (c.b.eG.symm (h⁻¹ * 1)) q₀ q := (L.rel _ _ _).1 (by
    rw [hq₀, ← T.act_mul, MulEquiv.apply_symm_apply, mul_one, mul_inv_cancel, T.act_one])
  have r₂ : UnitaryShimuraModels.Rel (c.b.eG.symm (h⁻¹ * δ)) q₀ q' := (L.rel _ _ _).1 (by
    have := (L.rel _ _ _).2 hr
    rw [MulEquiv.apply_symm_apply] at this
    rw [this, hq₀, ← T.act_mul, MulEquiv.apply_symm_apply, ← mul_assoc, mul_inv_cancel, one_mul])
  have FA' := FA Qb σ (algebraMap c.k Qb) sv.symm w₀ v₁ Gw g₁ αφ q₀ q θw θ Cw b₁ lA r₁ Lw L₁
  have FB' := FB Qb σ (algebraMap c.k Qb) sv.symm w₀ v₂ Gw g₂ βφ q₀ q' θw θ' Cw b₂ lB r₂ Lw L₂
  have eΦ : Φ' = Hom.comp βφ αψ := lift_uniq b₁.1 b₂.1 hΦ (by simp only [Hom.comp_m]; exact lift_comp lA' lB)
  subst eΦ
  obtain ⟨cc, hc⟩ := hdA
  have cd : nA / mA = cc := by rw [hc]; exact Nat.mul_div_cancel_left _ hmA
  obtain ⟨v, hv⟩ : ∃ v : c.D.V, mA • v = c.b.eG.symm δ • x := ⟨(mA : ℚ)⁻¹ • c.b.eG.symm δ • x, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hmA.ne'), one_smul]⟩
  have A' := FA' v
  rw [hv] at A'
  have C : c.b.eG.symm (h⁻¹ * 1) • (nA • v) = cc • c.b.eG.symm (h⁻¹ * δ) • x := by
    rw [hc, mul_comm, mul_smul, hv, smul_comm, smul_smul, ← map_mul, mul_one]
  have E : nA • Hom.app θw _ (q₀.μ.η (c.b.eG.symm (h⁻¹ * 1) • v)) =
      cc • Hom.app θw _ (q₀.μ.η (c.b.eG.symm (h⁻¹ * δ) • x)) := by
    rw [← map_nsmul (Hom.app θw _), ← map_nsmul q₀.μ.η, ← smul_comm, C, map_nsmul q₀.μ.η, map_nsmul (Hom.app θw _)]
  rw [Hom.comp_app, ← A', ← Hom.comp_app αψ, eα, Hom.app_nsmul_id, E, map_nsmul, FB' x, cd, mul_smul]
  simp only [map_nsmul]
end NonPolarizableAndCovers
end
end
section
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
noncomputable section
namespace NonPolarizableAndCovers
namespace GenericIsogenyCore
open UnitarySimilitudeShimura UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels

theorem gen_core {c : UnitaryAlgebraSetting} {T : UnitarySimilitudeShimura.Tower c.C c.I} (L : ShimuraTowerIdentification₂ c T) {w : Pl c.k} {i : Lev c.D} (S : Sh i (sW w))
    {s₀ : 𝓞 c.k →+* c.k} (hs : s₀ = algebraMap _ _) (S' : Sh i s₀) (j : S'.X ⟶ S.X)
    (pb : IsPullback j S'.f S.f (UnitaryShimuraModels.spm (UnitarySimilitudeShimura.LocalizedIntegers.toK w)))
    (hj : ∀ (A : Type) [CommRing A] (s : c.k →+* A) (u : NaiveModuliObject₂ i A) (x : UnitaryShimuraModels.Sp A ⟶ S'.X),
      x ≫ S'.c = S'.pt s u → x ≫ j ≫ S.c = S.pt (s.comp (UnitarySimilitudeShimura.LocalizedIntegers.toK w)) u)
    (Mj : T.S (c.b.K i) ⟶ S.X) (hMj : Mj ≫ S.f = T.f _ ≫ UnitaryShimuraModels.spm (UnitarySimilitudeShimura.LocalizedIntegers.toK w))
    (hpt : ∀ (p : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k)) (u : UnitaryShimuraModels.NaiveModuliObject₂ i Qb), UnitaryShimuraModels.IsImageAtLevel₂ i p u →
      (T.pt (c.b.K i) (L.cls p)).1 ≫ Mj ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) u) :
    ∃ (SK : Sh i (algebraMap (𝓞 c.k) c.k)) (ε : T.S (c.b.K i) ≅ SK.X), IsTowerModelIso L SK ε ∧
      ∀ (A : Type) [CommRing A] (s : c.k →+* A) (u : NaiveModuliObject₂ i A) (x : UnitaryShimuraModels.Sp A ⟶ T.S (c.b.K i)),
        x ≫ T.f _ = UnitaryShimuraModels.spm s → x ≫ Mj ≫ S.c = S.pt (s.comp (UnitarySimilitudeShimura.LocalizedIntegers.toK w)) u → x ≫ ε.hom ≫ SK.c = SK.pt s u := by
  subst hs
  obtain ⟨ε, hε⟩ := iso_ex L rfl S'
  have key : ε.hom ≫ j = Mj := by
    let a := pb.lift Mj (T.f _) hMj
    have ha1 : a ≫ j = Mj := pb.lift_fst _ _ _
    have ha2 : a ≫ S'.f = T.f _ := pb.lift_snd _ _ _
    have : IsProper S'.f := proper_of (UnitaryShimuraModels.Done.genFib c _ _ RingOfIntegers.coe_injective i S')
    have := S'.red
    have := S.cl
    have h := (glue_holds₂ c.k Qb (algebraMap _ _) _ _ S'.f S'.f).1 inferInstance (ε.inv ≫ a) (𝟙 _)
      (by rw [Category.assoc, ha2, ← hε.1, Iso.inv_hom_id_assoc]) (Category.id_comp _) fun x hx => by
        have hy : (x ≫ ε.inv) ≫ T.f _ = UnitaryShimuraModels.spm (algebraMap c.k Qb) := by
          rw [Category.assoc, ← hε.1, Iso.inv_hom_id_assoc]; exact hx
        obtain ⟨q, hq⟩ := T.pt_surj _ (smK L i) ⟨x ≫ ε.inv, hy⟩
        obtain ⟨p, rfl⟩ := L.surj q
        obtain ⟨u, hu⟩ := UnitaryShimuraModels.Done.entry _ c.D _ _ i p
        have e1 : (T.pt (c.b.K i) (L.cls p)).1 = x ≫ ε.inv := congrArg Subtype.val hq
        have e2 := hε.2 p u hu
        rw [e1, Category.assoc, Iso.inv_hom_id_assoc] at e2
        have e3 := hj Qb (algebraMap c.k Qb) u x e2
        have e4 := hpt p u hu
        rw [e1] at e4
        rw [Category.comp_id]
        refine pb.hom_ext ?_ ?_
        · rw [← cancel_mono S.c]
          simp only [Category.assoc] at e4 ⊢
          have ha3 : a ≫ j ≫ S.c = Mj ≫ S.c := by rw [← Category.assoc, ha1]
          rw [ha3, e4, e3]; rfl
        · simp only [Category.assoc]
          rw [ha2, ← hε.1, Iso.inv_hom_id_assoc]
    have : a = ε.hom := by
      have h' := (Iso.inv_comp_eq ε).1 h
      rwa [Category.comp_id] at h'
    rw [← this, ha1]
  refine ⟨S', ε, hε, fun A _ s u x hx hxS => ?_⟩
  obtain ⟨u0, hu0⟩ := S'.pt_surj s (x ≫ ε.hom ≫ S'.c) (by
    simp only [Category.assoc]
    show x ≫ ε.hom ≫ S'.f = _
    rw [hε.1, hx])
  have h1 := hj A s u0 (x ≫ ε.hom) (by rw [Category.assoc, hu0])
  rw [Category.assoc, ← Category.assoc ε.hom, key, hxS] at h1
  have h2 : S'.pt s u0 = S'.pt s u := (S'.pt_iff s u0 u).2 ((S.pt_iff _ u0 u).1 h1.symm)
  rw [← h2, hu0]
end GenericIsogenyCore

open GenericIsogenyCore in
theorem genId_holds : GenId := by
  intro c T L w l ψ i hi S M e hf hpt
  obtain ⟨S', j, pb, hj⟩ := UnitaryShimuraModels.PointsWithModels.gen_ex hi S UnitaryShimuraModels.Done.shEx
  obtain ⟨SK, ε, h1, h2⟩ := gen_core L S (UnitaryShimuraModels.PointsWithModels.toK_comp_eq_algebraMap w) S' j pb hj (M.j ≫ e.hom)
    (by rw [Category.assoc, ← hf]; exact M.pb.w) fun p u h => by simpa only [Category.assoc] using hpt p u h
  exact ⟨SK, ε, h1, fun A _ s u x hx hxS => h2 A s u x hx (by simpa only [Category.assoc] using hxS)⟩
end NonPolarizableAndCovers
end
end
section
open IwahoriModel (Rank)
variable [Rank]
namespace NonPolarizableAndCovers
theorem isogReg_holds : IsogReg := isogReg_of (famIsogOf_holds isogPtsK_holds genId_holds)
end NonPolarizableAndCovers
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
noncomputable section
namespace NonPolarizableAndCovers.IsogenyValuation
open IwahoriModel IwahoriModel.IwahoriLevelModel₂ UnitaryShimuraModels UnitaryShimuraModels.AbS IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors IwahoriModel.LieDeterminantCokernel

theorem ne_of_val {c : Ctx} (hs : Function.Injective (c.𝒪.subtype.comp c.s)) {a : 𝓞 c.k} {n : ℤ}
    (h : Valued.v (integersToCompletion c.w a) = WithZero.exp (-n)) : (c.𝒪.subtype.comp c.s) a ≠ 0 := by
  intro h0
  have : a = 0 := hs (h0.trans (map_zero _).symm)
  rw [this, map_zero, map_zero] at h
  exact WithZero.exp_ne_zero h.symm

theorem low (ar : ArithPi) (hp : HomPi) {c : Ctx} {ν : c.Ω → ℝ} (hν : IsNormalisedRealValuation c ν) {s : 𝓞 c.k →+* c.Ω}
    (es : c.𝒪.subtype.comp c.s = s) (hs : Function.Injective s) {p p' : InfiniteLevelPoint₂ c.D s} (F : LieFr c.D s p.X p.i)
    (F' : LieFr c.D s p'.X p'.i) (hI : ∀ α hα, detF F F' α hα ∈ c.𝒪) {δ : c.D.G} (h : Rel δ p p')
    (hne : isogenyFactor F F' δ ≠ 0) {cc : Kw c.w} {n : ℤ} (hc : c.l.cw δ⁻¹ = cc • 1)
    (hv : Valued.v cc = WithZero.exp (-n)) : (c.D.N : ℝ) * n ≤ ν (isogenyFactor F F' δ) := by
  subst es
  have h1 := ar c.k c.D c.w c.l δ cc n hc hv
  obtain ⟨z, M, e, hM, vM, vz, hz⟩ := h1
  have h2 := hp c.k c.D c.Ω _ p p' F F' δ z M h hM hz
  obtain ⟨θ, hθ, E⟩ := h2
  have z0 := ne_of_val hs vz
  have M0 : (M : c.Ω) ≠ 0 := by exact_mod_cast hM.ne'
  have nz : ν ((c.𝒪.subtype.comp c.s) (c.D.τ z)) = ((e - n : ℤ) : ℝ) := hν.nrm _ _ vz
  have nM : ν (M : c.Ω) = e := by
    have := hν.nrm _ _ vM
    rwa [map_natCast, SubringClass.coe_natCast] at this
  have d0 : detF F F' θ hθ ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at E
    exact mul_ne_zero hne (pow_ne_zero _ z0) E
  have d1 := (hν.int _ d0).2 (hI θ hθ)
  have E' := congrArg ν E
  rw [hν.mul _ _ hne (pow_ne_zero _ z0), hν.mul _ _ (pow_ne_zero _ M0) d0, additiveValuation_pow hν _ z0, additiveValuation_pow hν _ M0, nz, nM] at E'
  push_cast at E'
  linarith

theorem valuation_isogW (ar : ArithPi) (hp : HomPi) {c : Ctx} {ν : c.Ω → ℝ} (hν : IsNormalisedRealValuation c ν) {s : 𝓞 c.k →+* c.Ω}
    (es : c.𝒪.subtype.comp c.s = s) (hs : Function.Injective s) {p p' : InfiniteLevelPoint₂ c.D s} (F : LieFr c.D s p.X p.i)
    (F' : LieFr c.D s p'.X p'.i) (hI : ∀ α hα, detF F F' α hα ∈ c.𝒪) (hI' : ∀ α hα, detF F' F α hα ∈ c.𝒪)
    {δ : c.D.G} (h : Rel δ p p') (h' : Rel δ⁻¹ p' p) {cc : Kw c.w} {n : ℤ} (hc : c.l.cw δ⁻¹ = cc • 1)
    (hv : Valued.v cc = WithZero.exp (-n)) : ν (isogenyFactor F F' δ) = (c.D.N : ℝ) * n := by
  have c0 : cc ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  have n1 := isogenyFactor_ne_zero F F' (relBy_of h) (relBy_of h')
  have n2 := isogenyFactor_ne_zero F' F (relBy_of h') (by rw [inv_inv]; exact relBy_of h)
  have hc' : c.l.cw δ⁻¹⁻¹ = cc⁻¹ • 1 := by
    have e : c.l.cw δ⁻¹⁻¹ * c.l.cw δ⁻¹ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [hc, Matrix.mul_smul, mul_one] at e
    rw [← e, smul_smul, inv_mul_cancel₀ c0, one_smul]
  have hv' : Valued.v cc⁻¹ = WithZero.exp (-(-n)) := by rw [map_inv₀, hv, WithZero.exp_neg (-n)]
  have l1 := low ar hp hν es hs F F' hI h n1 hc hv
  have l2 := low ar hp hν es hs F' F hI' h' n2 hc' hv'
  have m1 := isogenyFactor_mul F F' F (relBy_of h) (relBy_of h')
  rw [mul_inv_cancel, isogenyFactor_eq F F (relBy_id p), frameDet_id] at m1
  have m2 := hν.mul _ _ n1 n2
  rw [← m1, Nat.cast_one, one_pow, div_one, additiveValuation_one hν] at m2
  push_cast at l2
  linarith

open UnitarySimilitudeShimura UnitaryShimuraModels.PointsWithModels Crystallinity Crystallinity.ShimuraVarietyDatum NonPolarizableAndCovers.IntegralFrameAtPoint in
theorem isogPi_of (ar : ArithPi) (hm : HomPi) : IsogPi := by
  intro c T L w l ψ i hi S hp X H hN M loc hs hpr hf ob en e h1 hLv h3 ω om a0 ha0 ν hν hval v p δ a a' cc n hn hc hv
    hU hU'
  have tr : ∀ q b, ⊤ ≤ (M.red v q).1 ⁻¹ᵁ trU e ω b → ⊤ ≤ (Cx.red (X v) hi S hp L H hN q).1 ⁻¹ᵁ ω.U b :=
    fun q b hq => by rw [← h3, Scheme.Hom.comp_preimage]; exact hq
  have k1 := tr _ _ hU
  have k2 := tr _ _ hU'
  have t1 := pt_top L hi hp (X v) H hN e hLv p _ k1
  have t2 := pt_top L hi hp (X v) H hN e hLv _ _ k2
  have nv := FamilyZeroSectionValuation.nv_of (X v) hi hν
  have hr := relBy_lift L (liftOf L) (liftOf_cls L) p δ
  have i1 : Function.Injective (sQ c.k) := (algebraMap c.k Qb).injective.comp RingOfIntegers.coe_injective
  have hc' : l.cw (c.b.eG.symm δ)⁻¹ = cc • 1 := by
    rw [loc.1, map_inv, MulEquiv.apply_symm_apply]; exact hc
  have key := valuation_isogW ar hm (c := (X v).ctx hi) nv (X v).eq i1
    (frameAt L e ω en hLv l ob om a p t1) (frameAt L e ω en hLv l ob om a' (T.act p δ) t2)
    (frameAt_int L hi hp (X v) H hN e ω en hLv ob om p _ a a' k1 k2 t1 t2)
    (frameAt_int L hi hp (X v) H hN e ω en hLv ob om _ p a' a k2 k1 t2 t1) hr (rel_inv L hr) hc' hv
  have fa := isogenyWeight_eq_frameFactor_div L e ω en hLv l ob om a0 ha0 a a' p δ t1 t2
  have g1 : frFam (trG e ω) a0 ha0 ((T.pt (c.b.K i) p).1 ≫ M.j) a ≠ 0 := frFam_ne _ _ _ _ _ (by
    rw [ptOf_eq, Scheme.Hom.comp_preimage] at t1; exact t1)
  have g2 : frFam (trG e ω) a0 ha0 ((T.pt (c.b.K i) (T.act p δ)).1 ≫ M.j) a' ≠ 0 := frFam_ne _ _ _ _ _ (by
    rw [ptOf_eq, Scheme.Hom.comp_preimage] at t2; exact t2)
  have g3 : isogFam L e ω en hLv l ob om a0 ha0 p δ ≠ 0 := isogOf_ne L _ (liftOf_cls L) _ p δ
  have g4 := isogenyFactor_ne_zero (frameAt L e ω en hLv l ob om a p t1) (frameAt L e ω en hLv l ob om a' (T.act p δ) t2)
    (relBy_of hr) (relBy_of (rel_inv L hr))
  rw [eq_div_iff g2] at fa
  have E := congrArg (ν v) fa
  rw [hν.mul v _ _ g4 g2, hν.mul v _ _ g3 g1] at E
  have key' : ν v (isogenyFactor (frameAt L e ω en hLv l ob om a p t1) (frameAt L e ω en hLv l ob om a' (T.act p δ) t2)
    (c.b.eG.symm δ)) = (c.D.N : ℝ) * n := key
  linarith
end NonPolarizableAndCovers.IsogenyValuation
end
end
section
open IwahoriModel (Rank)
variable [Rank]
namespace NonPolarizableAndCovers

theorem isogPi_holds : IsogPi := IsogenyValuation.isogPi_of arithPi_holds homPi_holds
end NonPolarizableAndCovers
end
