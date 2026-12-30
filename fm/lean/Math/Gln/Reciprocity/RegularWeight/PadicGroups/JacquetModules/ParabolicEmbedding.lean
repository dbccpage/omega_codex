import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.CuspidalSupport
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.ProPIwahori
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.ParabolicSubgroups
import Gln.Reciprocity.RegularWeight.PadicGroups.JacquetModules.CommutingActions
import Gln.Reciprocity.RegularWeight.PadicGroups.JacquetModules.JacquetLemma
section
open scoped Matrix NumberField
open IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (cl supp)
noncomputable section
namespace WeightedShifting
namespace PrincipalSeriesEmbedding
open TameTaylorWilesSystems TameTaylorWilesSystems.ParahoricBlocks
open IwahoriCharacters IntegralUnitriangular₂ DoubleCosetRepresentatives₅
open SymplecticTransfer.LB (cv fx action_sub_mem_coinvariantsKer action_mem_coinvariantsKer_of_conj)
variable {x : Pt} {a : ℕ}
theorem principalSeries_embedding_of_eigenfunctional {ρ : Rp (GLv (Fin a) x.v)} (g : ρ.Good) (ξ : Fin a → BaseChangeAndInduction.Chr x) (l : ρ.Y →ₗ[ℂ] ℂ) (l0 : l ≠ 0)
    (h1 : ∀ u ∈ UpperUnipotentGroup₃ x.v a, ∀ z, l (ρ.π u z) = l z)
    (h2 : ∀ (d : Fin a → (Fv x.v)ˣ) z, l (ρ.π (dgU d) z) =
      ((∏ i, (ξ i * nh x.v (SymplecticTransfer.Blocks.rho (borel a) i)) (d i) : ℂˣ) : ℂ) * l z) :
    AutomorphicRepresentationsGL.Lc.Emb (AutomorphicComparison.ParabolicInducedSpace (borel a) (fun i => pc (ξ i)) 0) ρ := by
  refine (AutomorphicRepresentationsGL.Lc.emb_fr g).2 ?_
  let e0 : ∀ i, (pc (ι := (borel a).B i) (ξ i)).Y := fun _ => (1 : ℂ)
  have nz : PiTensorProduct.tprod ℂ e0 ≠ 0 := fun e => by
    let Φ : MultilinearMap ℂ (fun i => (pc (ι := (borel a).B i) (ξ i)).Y) ℂ := MultilinearMap.mkPiAlgebra ℂ (Fin (borel a).r) ℂ
    have := congrArg (PiTensorProduct.lift Φ) e
    rw [PiTensorProduct.lift.tprod, map_zero] at this
    have e1 : Φ e0 = 1 := by
      show (∏ _i : Fin (borel a).r, (1 : ℂ)) = 1
      simp
    rw [e1] at this
    exact one_ne_zero this
  refine ⟨l.smulRight (PiTensorProduct.tprod ℂ e0), fun e => l0 (LinearMap.ext fun z => ?_), fun L p z hp => ?_⟩
  · have := LinearMap.congr_fun e z
    simpa [nz] using this
  · let d : Fin (borel a).r → (Fv x.v)ˣ := fun i => Matrix.GeneralLinearGroup.det (L i)
    have hdv : ∀ i : Fin (borel a).r, (d i : Fv x.v) = p.val i i := fun i => by
      have : Subsingleton ((borel a).B i) := ⟨fun p q => Subtype.ext (p.2.trans q.2.symm)⟩
      show ((L i).val).det = _
      rw [Matrix.det_eq_elem_of_subsingleton _ (⟨i, rfl⟩ : (borel a).B i)]
      exact (hp.2 i _ _).symm
    let d' : Fin a → (Fv x.v)ˣ := d
    have hu : (dgU d')⁻¹ * p ∈ UpperUnipotentGroup₃ x.v a := SymplecticTransfer.mem_unipotentRadicalGL.2 fun i k hik => by
      have hki : k ≤ i := by
        by_contra c
        exact absurd (ns_add_one_le_of_lt (not_le.1 c)) (by omega)
      have e1 : ((dgU d')⁻¹ * p).val i k = (((d' i)⁻¹ : (Fv x.v)ˣ) : Fv x.v) * p.val i k := by
        rw [Units.val_mul, localDiagonal_inv_val, Matrix.diagonal_mul]
      rw [e1]
      rcases hki.lt_or_eq with h | h
      · rw [hp.1 i k h, mul_zero, Matrix.one_apply_ne h.ne']
      · subst h
        rw [show p.val k k = d' k from (hdv k).symm, Matrix.one_apply_eq]; simp
    have e2 : l (ρ.π p z) = ((∏ i, (ξ i * nh x.v (SymplecticTransfer.Blocks.rho (borel a) i)) (d' i) : ℂˣ) : ℂ) * l z := by
      have : p = dgU d' * ((dgU d')⁻¹ * p) := by group
      rw [this, map_mul, Module.End.mul_apply, h2, h1 _ hu]
    have e3 : PiTensorProduct.map (fun i => (pc (ι := (borel a).B i) (ξ i)).π (L i)) (PiTensorProduct.tprod ℂ e0) =
        (∏ i : Fin (borel a).r, ((ξ i (d i) : ℂˣ) : ℂ)) • PiTensorProduct.tprod ℂ e0 := by
      rw [PiTensorProduct.map_tprod]
      have e5 : (fun i => (pc (ι := (borel a).B i) (ξ i)).π (L i) (e0 i)) =
          fun i : Fin (borel a).r => ((ξ i (d i) : ℂˣ) : ℂ) • e0 i := funext fun i => rfl
      rw [e5]
      exact (PiTensorProduct.tprod ℂ).map_smul_univ (fun i : Fin (borel a).r => ((ξ i (d i) : ℂˣ) : ℂ)) e0
    rw [LinearMap.smulRight_apply, LinearMap.smulRight_apply, e2, AutomorphicRepresentationsGL.Lc.act, LinearMap.smul_apply, map_smul, e3,
      smul_smul, smul_smul]
    congr 1
    have e4 : ((∏ i, (ξ i * nh x.v (SymplecticTransfer.Blocks.rho (borel a) i)) (d' i) : ℂˣ) : ℂ) =
        (∏ i : Fin (borel a).r, ((‖(L i).val.det‖ : ℝ) : ℂ) ^ ((0 : Fin (borel a).r → ℂ) i + (borel a).rho i)) *
          ∏ i : Fin (borel a).r, ((ξ i (d i) : ℂˣ) : ℂ) := by
      rw [Units.coe_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun (i : Fin (borel a).r) _ => ?_
      show ((ξ i (d i) : ℂˣ) : ℂ) * (nh x.v (SymplecticTransfer.Blocks.rho (borel a) i) (d i) : ℂ) =
        ((‖(L i).val.det‖ : ℝ) : ℂ) ^ ((0 : ℂ) + (borel a).rho i) * _
      rw [mul_comm, normCharacter_val, zero_add]
      rfl
    rw [e4]; ring

end PrincipalSeriesEmbedding
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AutomorphicComparison (Rp GLv)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ExponentSymmetricValues
variable {x : Pt}
theorem nuVal (s : ℂ) (t : x.Kˣ) : (BaseChangeAndInduction.nu x s t : ℂ) = (x.q : ℂ) ^ (-(WeilDeligneTheory.F.od t : ℂ) * s) := WeilDeligneTheory.E.coe_normQuasicharacter s t
theorem qNormEq : (x.q : ℂ) = (Ideal.absNorm x.v.asIdeal : ℂ) := by
  show ((GaloisComparison.qq x.k x.P : ℕ) : ℂ) = _
  rw [ClassFieldsTheory.R.residueCard_eq_absNorm₄ x.ov]
theorem ord_uniformizer_eq_one {ϖ : x.Kˣ} (h : TameTaylorWilesSystems.Unif ϖ) : WeilDeligneTheory.F.od ϖ = 1 := WeilDeligneTheory.F.completion_ord_eq_iff.2 h
theorem nuUnif {ϖ : x.Kˣ} (h : TameTaylorWilesSystems.Unif ϖ) (s : ℂ) :
    (BaseChangeAndInduction.nu x s ϖ : ℂ) = (Ideal.absNorm x.v.asIdeal : ℂ) ^ (-s) := by
  rw [nuVal, ord_uniformizer_eq_one h, ← qNormEq]; congr 1; push_cast; ring
theorem unitOfTame {t : x.Kˣ} (h : Valued.v ((t : x.K) - 1) < 1) : Valued.v (t : x.K) = 1 := by
  have e : (t : x.K) = ((t : x.K) - 1) + 1 := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact h), map_one]
theorem nuUnit {t : x.Kˣ} (h : Valued.v (t : x.K) = 1) (s : ℂ) : BaseChangeAndInduction.nu x s t = 1 := WeilDeligneTheory.E.normQuasicharacter_eq_one_of_valued_eq_one s h
theorem qGtOne : 1 < Ideal.absNorm x.v.asIdeal := by
  have h0 : Ideal.absNorm x.v.asIdeal ≠ 0 := fun e => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  have h1 : Ideal.absNorm x.v.asIdeal ≠ 1 := fun e => x.v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 e)
  omega
theorem esymmSmul (s : Multiset ℂ) (c : ℂ) (k : ℕ) :
    (s.map fun a => c * a).esymm k = c ^ k * s.esymm k := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, Function.comp_def]
  rw [← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun t ht => ?_)
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id',
    (Multiset.mem_powersetCard.1 ht).2]
def hiEmb (r : ℕ) : Fin r ↪ Fin (2 * r) := ⟨fun j => ⟨r + j.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
theorem hiEmbVal (r : ℕ) (j : Fin r) : ((hiEmb r j : Fin (2 * r)) : ℕ) = r + j.val := rfl
theorem filtHigh (r : ℕ) (f : Fin (2 * r) → ℂ) :
    ((Finset.univ.filter fun i : Fin (2 * r) => r ≤ i.val).val.map f) =
      (Finset.univ : Finset (Fin r)).val.map fun j => f ⟨r + j.val, by omega⟩ := by
  have e : (Finset.univ.filter fun i : Fin (2 * r) => r ≤ i.val) =
      (Finset.univ : Finset (Fin r)).map (hiEmb r) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro h; exact ⟨⟨i.val - r, by omega⟩, Fin.ext (by rw [hiEmbVal]; simp only; omega)⟩
    · rintro ⟨j, rfl⟩; rw [hiEmbVal]; omega
  rw [e, Finset.map_val, Multiset.map_map]; rfl
theorem triNat (k : ℕ) : ((k * (k - 1) / 2 : ℕ) : ℂ) = (k : ℂ) * ((k : ℂ) - 1) / 2 := by
  rcases k with _ | k
  · simp
  · rw [Nat.cast_div (Nat.even_mul_pred_self (k + 1)).two_dvd (by norm_num)]
    push_cast [Nat.add_sub_cancel]; ring
theorem uEigenvalue_ne_zero {r : ℕ} {cU : Fin r → ℂ} (hU : ∀ s, cU s ≠ 0) {i : ℕ} (hi : i ≤ r) : uOperatorEigenvalue cU i ≠ 0 := by
  unfold uOperatorEigenvalue
  split_ifs with h0 h1
  · exact one_ne_zero
  · exact hU _
  · omega
theorem normNu {ϖ : x.Kˣ} (h : TameTaylorWilesSystems.Unif ϖ) (s : ℂ) :
    ‖(BaseChangeAndInduction.nu x s ϖ : ℂ)‖ = (Ideal.absNorm x.v.asIdeal : ℝ) ^ (-s.re) := by
  rw [nuUnif h, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos
    (by exact_mod_cast (lt_trans zero_lt_one qGtOne)), Complex.neg_re]
theorem combine (Q : ℂ) (hQ : Q ≠ 0) (n1 n2 : ℕ) (b d E : ℂ) (h : (n1 : ℂ) + b + (n2 : ℂ) = d) :
    Q ^ n1 * (Q ^ b * E * Q ^ n2) = Q ^ d * E := by
  rw [← h, Complex.cpow_add _ _ hQ, Complex.cpow_add _ _ hQ, Complex.cpow_natCast, Complex.cpow_natCast]; ring
theorem esymmSmulF {ι : Type} (s : Multiset ι) (f : ι → ℂ) (c : ℂ) (k : ℕ) :
    (s.map fun a => c * f a).esymm k = c ^ k * (s.map f).esymm k := by
  rw [← esymmSmul, Multiset.map_map]; rfl
end ExponentSymmetricValues
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AutomorphicComparison (Rp GLv)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ParahoricExponentFunctional
open ExponentSymmetricValues JacquetExponentCharacter
theorem expFnQ_of (hC : ExpCoreQ) : ExpFnQ := by
  intro hJ hL1 hL2 hD hB1 hB2 inst x M ϖ u K ρ y cδ cU cB hg hM hT hK hE hU
  obtain ⟨ξ', z, hc, ht, hv, hmo, hb, l, l0, h1, h2⟩ :=
    hC hJ hL1 hL2 hD hB1 hB2 x M ϖ u K ρ y cδ cU cB hg hM hT hK hE hU
  have hQ : (Ideal.absNorm x.v.asIdeal : ℂ) ≠ 0 := by
    exact_mod_cast (lt_trans zero_lt_one (qGtOne (x := x))).ne'
  refine ⟨xiOf ξ' z, ?_, ⟨l, l0, h1, h2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold xiOf
    split_ifs
    · exact Continuous.mul (hc _) (WeilDeligneTheory.E.continuous_normQuasicharacter _)
    · exact Continuous.mul (WeilDeligneTheory.E.continuous_normQuasicharacter _) (WeilDeligneTheory.E.continuous_normQuasicharacter _)
  · intro i t h
    have hu := unitOfTame h
    unfold xiOf
    split_ifs
    · rw [MonoidHom.mul_apply, ht _ t h, nuUnit hu, one_mul]
    · rw [MonoidHom.mul_apply, nuUnit hu, nuUnit hu, one_mul]
  · intro i h
    obtain ⟨e1, e2, e3⟩ := hv ⟨i, h⟩
    simp only [xiOf, dif_pos h, MonoidHom.mul_apply, Units.val_mul, nuUnit hT.unit, Units.val_one, mul_one]
    refine ⟨e1, e2, ?_⟩
    rw [nuUnif hT.unif]
    have k1 : (Ideal.absNorm x.v.asIdeal : ℂ) ^ (-(-((IwahoriModel.Rank.r : ℂ) / 2))) *
        (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((((2 * IwahoriModel.Rank.r : ℕ) : ℂ) - 1) / 2) =
        (Ideal.absNorm x.v.asIdeal : ℂ) ^ (((IwahoriModel.Rank.r : ℂ) - 1) / 2) * (Ideal.absNorm x.v.asIdeal : ℂ) ^ IwahoriModel.Rank.r := by
      rw [← Complex.cpow_add _ _ hQ, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hQ]
      congr 1; push_cast; ring
    have u0 := uEigenvalue_ne_zero hU (i := i.val) h.le
    rw [mul_assoc, k1, ← mul_assoc]
    simp only [Fin.val_mk] at e3
    rw [e3]
    field_simp
    ring
  · intro i hi t ht'
    simp only [xiOf, dif_neg (not_lt.2 hi), MonoidHom.mul_apply, nuUnit ht', one_mul]
  · intro i j hi hij e
    have hj : IwahoriModel.Rank.r ≤ j.val := le_trans hi (Fin.lt_def.1 hij).le
    have hn := congrArg (fun χ : BaseChangeAndInduction.Chr x => ‖((χ ϖ : ℂˣ) : ℂ)‖) e
    simp only [xiOf, dif_neg (not_lt.2 hi), dif_neg (not_lt.2 hj), MonoidHom.mul_apply, Units.val_mul, norm_mul,
      normNu hT.unif] at hn
    have hQr : (1 : ℝ) < Ideal.absNorm x.v.asIdeal := by exact_mod_cast qGtOne
    have hpos : (0 : ℝ) < Ideal.absNorm x.v.asIdeal := lt_trans zero_lt_one hQr
    have hle : (z ⟨i.val - IwahoriModel.Rank.r, by omega⟩).re ≤ (z ⟨j.val - IwahoriModel.Rank.r, by omega⟩).re :=
      hmo (Fin.mk_le_mk.2 (by have := Fin.lt_def.1 hij; omega))
    set A := (z ⟨i.val - IwahoriModel.Rank.r, by omega⟩).re
    set B := (z ⟨j.val - IwahoriModel.Rank.r, by omega⟩).re
    have key : (Ideal.absNorm x.v.asIdeal : ℝ) ^ (-A) = (Ideal.absNorm x.v.asIdeal : ℝ) ^ (-B + -(1 : ℂ).re) := by
      rw [Real.rpow_add hpos]
      apply mul_right_cancel₀ (Real.rpow_pos_of_pos hpos (-(((IwahoriModel.Rank.r : ℂ) / 2).re))).ne'
      rw [hn]; ring
    have lt := (Real.rpow_lt_rpow_left_iff hQr).2 (show -B + -(1 : ℂ).re < -A by simp only [Complex.one_re]; linarith)
    rw [key] at lt
    exact lt_irrefl _ lt
  · intro k
    rw [filtHigh]
    have hne : ∀ s : ℂ, (Ideal.absNorm x.v.asIdeal : ℂ) ^ s ≠ 0 := fun s h => hQ ((Complex.cpow_eq_zero_iff _ _).1 h).1
    have hfun : ∀ j : Fin IwahoriModel.Rank.r, (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((((2 * IwahoriModel.Rank.r : ℕ) : ℂ) - 1) / 2) /
        ((xiOf ξ' z ⟨IwahoriModel.Rank.r + j.val, by omega⟩ ϖ : ℂˣ) : ℂ) =
        (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((3 * (IwahoriModel.Rank.r : ℂ) - 1) / 2) * (Ideal.absNorm x.v.asIdeal : ℂ) ^ (z j) := by
      intro j
      have ej : ∀ h, z ⟨IwahoriModel.Rank.r + j.val - IwahoriModel.Rank.r, h⟩ = z j := fun h => congrArg z (Fin.ext (by simp))
      simp only [xiOf, dif_neg (show ¬ (IwahoriModel.Rank.r + j.val < IwahoriModel.Rank.r) by omega), MonoidHom.mul_apply, Units.val_mul,
        nuUnif hT.unif, ej]
      rw [div_eq_iff (mul_ne_zero (hne _) (hne _)), ← Complex.cpow_add _ _ hQ, ← Complex.cpow_add _ _ hQ,
        ← Complex.cpow_add _ _ hQ]
      congr 1; push_cast; ring
    rw [Multiset.map_congr rfl (fun j _ => hfun j), esymmSmulF, ← Complex.cpow_nat_mul]
    have hbk := hb k
    rw [div_eq_iff (pow_ne_zero _ hQ)] at hbk
    rw [hbk]
    exact combine _ hQ _ _ _ _ _ (by rw [triNat]; push_cast; ring)
end ParahoricExponentFunctional
end WeightedShifting
end
end
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer.LB (cv)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
def GExFun : Prop := ∀ (x : Pt) (a : ℕ) (ρ : Rp (GLv (Fin a) x.v)) (S : Submodule ℂ ρ.Y) (l₀ : ρ.Y →ₗ[ℂ] ℂ)
  (lam : (Fin a → (TameTaylorWilesSystems.Fv x.v)ˣ) → ℂ), ρ.Good → (∀ d, ∀ v ∈ S, ρ.π (TameTaylorWilesSystems.ParahoricBlocks.dgU d) v ∈ S ⊔ cv ρ.π (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v a)) →
  (∃ v ∈ S, l₀ v ≠ 0) → (∀ v ∈ cv ρ.π (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v a), l₀ v = 0) →
  (∀ d, ∀ v ∈ S, l₀ (ρ.π (TameTaylorWilesSystems.ParahoricBlocks.dgU d) v) = lam d * l₀ v) →
  (∀ d : Fin a → (TameTaylorWilesSystems.Fv x.v)ˣ, (∀ i, Valued.v ((d i : TameTaylorWilesSystems.Fv x.v) - 1) < 1) → lam d = 1) →
  ∃ l : ρ.Y →ₗ[ℂ] ℂ, l ≠ 0 ∧ (∀ g ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v a, ∀ v, l (ρ.π g v) = l v) ∧ ∀ d v, l (ρ.π (TameTaylorWilesSystems.ParahoricBlocks.dgU d) v) = lam d * l v
end WeightedShifting
end
end
section
open SymplecticTransfer.LB (cv)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ParahoricExponentCore
theorem expCoreQ_of (hV : GExVecS) (hF : GExFun) : ExpCoreQ := by
  intro hJ hL1 hL2 hD hB1 hB2 inst x M ϖ u K ρ y cδ cU cB hg hM hT hK hE hU
  obtain ⟨ξ', z, hc, ht, hv, hmo, hb, h1, S, l₀, hS, hn, hk, he⟩ :=
    hV hJ hL1 hL2 hD hB1 hB2 x M ϖ u K ρ y cδ cU cB hg hM hT hK hE hU
  exact ⟨ξ', z, hc, ht, hv, hmo, hb, hF x _ ρ S l₀ _ hg hS hn hk he h1⟩
end ParahoricExponentCore
end WeightedShifting
end
end
section
open SymplecticTransfer.LB (cv)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
theorem expQOf_holds (hV : GExVecS) (hF : GExFun) : ExpQOf := by
  have hF' := ParahoricExponentFunctional.expFnQ_of (ParahoricExponentCore.expCoreQ_of hV hF)
  intro hJ hL1 hL2 hD hB1 hB2 inst x M ϖ u K ρ y cδ cU cB hg hM hT hK hE hU
  obtain ⟨ξ, hc, ⟨l, l0, h1, h2⟩, rest⟩ := hF' hJ hL1 hL2 hD hB1 hB2 x M ϖ u K ρ y cδ cU cB hg hM hT hK hE hU
  exact ⟨ξ, hc, PrincipalSeriesEmbedding.principalSeries_embedding_of_eigenfunctional hg ξ l l0 h1 h2, rest⟩
end WeightedShifting
end
end
section
open SymplecticTransfer.LB (cv action_sub_mem_coinvariantsKer coinvariantsKer_le₂)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace CoinvariantsOfQuotient
variable {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
theorem dblComp (π : Representation ℂ G V) (σ : Representation ℂ H W) (j : H →* G) (q : V →ₗ[ℂ] W)
    (hq : ∀ h v, q (π (j h) v) = σ h (q v)) (Kw : Subgroup H) (δ : H) (v : V) :
    q (π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ j Kw δ) v) = σ.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id H) Kw δ) (q v) := by
  unfold ArithmeticGroupCohomology.dbl
  by_cases hs : (MulAction.orbit Kw (δ : H ⧸ Kw)).Finite
  · rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs, map_sum, map_sum,
      LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Representation.asAlgebraHom_single, one_smul, MonoidHom.id_apply]
    exact hq _ _
  · have e : ∀ (K : Type) [Group K] (f : H →* K), (∑ᶠ h ∈ MulAction.orbit Kw (δ : H ⧸ Kw),
        MonoidAlgebra.single (f h.out) (1 : ℂ)) = 0 := fun K _ f => by
      refine finsum_mem_eq_zero_of_infinite ?_
      have : MulAction.orbit Kw (δ : H ⧸ Kw) ∩ Function.support (fun h : H ⧸ Kw => MonoidAlgebra.single (f h.out) (1 : ℂ)) =
          MulAction.orbit Kw (δ : H ⧸ Kw) := by
        ext h; simp [Finsupp.single_eq_zero]
      rw [this]; exact hs
    rw [e G j, e H (MonoidHom.id H), map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
theorem dblOne (σ : Representation ℂ H W) (Kw : Subgroup H) (v : W) (hv : ∀ k ∈ Kw, σ k v = v) :
    σ.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id H) Kw 1) v = v := by
  unfold ArithmeticGroupCohomology.dbl
  have ho : MulAction.orbit Kw ((1 : H) : H ⧸ Kw) = {((1 : H) : H ⧸ Kw)} := by
    ext c
    simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      change ((k : H) • ((1 : H) : H ⧸ Kw)) = _
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one]
      exact Kw.inv_mem k.2
    · rintro rfl; exact ⟨1, one_smul _ _⟩
  rw [ho, finsum_mem_singleton, Representation.asAlgebraHom_single, one_smul, MonoidHom.id_apply]
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul Kw (1 : H)
  rw [e, one_mul]
  exact hv _ h.2
theorem coinvKer_quotient_le_map (π : Representation ℂ G V) (f : H →* G) (C : Submodule ℂ V) (hC : LocalHarmonicAnalysis.Jac.Inv (π.comp f) C)
    (A : Subgroup H) (B : Subgroup G) (hAB : ∀ a ∈ A, f a ∈ B) :
    cv (LocalHarmonicAnalysis.Jac.quo (π.comp f) C hC) A ≤ (cv π B).map C.mkQ := by
  refine coinvariantsKer_le₂ fun a ha ξ => ?_
  obtain ⟨ξ, rfl⟩ := Submodule.Quotient.mk_surjective C ξ
  rw [LocalHarmonicAnalysis.Jac.quo_mk]
  exact ⟨π (f a) ξ - ξ, action_sub_mem_coinvariantsKer (hAB a ha) ξ, by simp⟩
end CoinvariantsOfQuotient
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer.LB (cv action_sub_mem_coinvariantsKer coinvariantsKer_le₂)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ExponentEigenvector
theorem diS_zero_eq_one {x : Pt} (m : ℕ) (ϖ : (TameTaylorWilesSystems.Fv x.v)ˣ) : TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m 0) = 1 := by
  ext i j
  simp [TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂, TameTaylorWilesSystems.firstS, Matrix.one_apply, Matrix.diagonal]
set_option maxHeartbeats 1000000 in
theorem gExVecS_holds (hTw : TwoAb) (hRad : GExRad) (hPar : GExPar) (hBlk : GExBlk) (hSp : GExTorSplit)
    (hTC : GExTorC) (hTT : GExTorT) (hUG : BorelRadicalGeneration) (hDM : DiamondEigenvaluesRootsOfUnity) (hCt : GExCont) : GExVecS := by
  intro hJ hL1 hL2 hD hB1 hB2 inst x M ϖ u K ρ y cδ cU cB hg hM hT hK hE hU
  obtain ⟨U, hUm⟩ := hRad x
  have hsm : SymplecticTransfer.Smooth ρ.π := hg.1
  obtain ⟨hy, hc1, hc2⟩ := hJ hL1 hL2 x M ϖ u K U ρ y cδ cU cB hsm hT.unif hK hUm hE hU
  obtain ⟨hnorm, hcomm, hUin, hBin⟩ := hBlk x
  have hQ : (Ideal.absNorm x.v.asIdeal : ℂ) ≠ 0 := by
    exact_mod_cast (lt_trans zero_lt_one (ExponentSymmetricValues.qGtOne (x := x))).ne'
  obtain ⟨C, hCdef⟩ : ∃ C : Submodule ℂ ρ.Y, C = cv ρ.π U := ⟨_, rfl⟩
  have hI1 : LocalHarmonicAnalysis.Jac.Inv (ρ.π.comp firstDiagonalBlock) C := fun g ξ hξ => by
    rw [hCdef] at hξ ⊢
    exact SymplecticTransfer.LB.action_mem_coinvariantsKer_of_conj (fun a ha => (hUm _).2 (hnorm g a ((hUm a).1 ha)).1) hξ
  have hI2 : LocalHarmonicAnalysis.Jac.Inv (ρ.π.comp secondDiagonalBlock) C := fun g ξ hξ => by
    rw [hCdef] at hξ ⊢
    exact SymplecticTransfer.LB.action_mem_coinvariantsKer_of_conj (fun a ha => (hUm _).2 (hnorm g a ((hUm a).1 ha)).2) hξ
  obtain ⟨σ₁, hs1, hmk1, hcv1⟩ : ∃ σ₁ : Representation ℂ (GLv (Fin IwahoriModel.Rank.r) x.v) (ρ.Y ⧸ C), SymplecticTransfer.Smooth σ₁ ∧
      (∀ g w, σ₁ g (C.mkQ w) = C.mkQ (ρ.π (firstDiagonalBlock g) w)) ∧
      cv σ₁ (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v IwahoriModel.Rank.r) ≤ (cv ρ.π (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v (2 * IwahoriModel.Rank.r))).map C.mkQ :=
    ⟨_, LocalHarmonicAnalysis.Jac.smooth_quo (LocalHarmonicAnalysis.Jac.smooth_comp hsm firstDiagonalBlock (hCt x).1) hI1, fun _ _ => rfl,
      CoinvariantsOfQuotient.coinvKer_quotient_le_map ρ.π firstDiagonalBlock C hI1 _ _ fun a ha => (hBin a ha).1⟩
  obtain ⟨σ₂, hs2, hmk2⟩ : ∃ σ₂ : Representation ℂ (GLv (Fin IwahoriModel.Rank.r) x.v) (ρ.Y ⧸ C), SymplecticTransfer.Smooth σ₂ ∧
      (∀ g w, σ₂ g (C.mkQ w) = C.mkQ (ρ.π (secondDiagonalBlock g) w)) :=
    ⟨_, LocalHarmonicAnalysis.Jac.smooth_quo (LocalHarmonicAnalysis.Jac.smooth_comp hsm secondDiagonalBlock (hCt x).2) hI2, fun _ _ => rfl⟩
  have hcm : ∀ g h, σ₁ g * σ₂ h = σ₂ h * σ₁ g := fun g h => by
    refine Submodule.linearMap_qext C (LinearMap.ext fun w => ?_)
    simp only [LinearMap.comp_apply, Module.End.mul_apply, Submodule.mkQ_apply]
    rw [← Submodule.mkQ_apply, hmk2, hmk1, hmk1, hmk2, ← SymplecticTransfer.LB.pi_mul, ← SymplecticTransfer.LB.pi_mul, hcomm]
  obtain ⟨v, hvdef⟩ : ∃ v : ρ.Y ⧸ C, v = C.mkQ y := ⟨_, rfl⟩
  have hv0 : v ≠ 0 := fun e => hy ((Submodule.Quotient.mk_eq_zero C).1 (by rw [hvdef] at e; exact e) |> (hCdef ▸ ·))
  have hcM := hDM x M ϖ u K ρ y cδ cU cB hM hT hK hE
  obtain ⟨χ, hχ, hDv⟩ := hD x IwahoriModel.Rank.r M ϖ u cδ hM hT hcM
  have hfix1 : ∀ g ∈ NormFunctor.IwahoriPowerSubgroup (v := x.v) IwahoriModel.Rank.r M, σ₁ g v = v := fun g hg' => by
    rw [hvdef, hmk1, hE.fix _ ((hK _).2 ((hPar x M hM).1 g hg'))]
  have hdia : ∀ s, σ₁ (TameTaylorWilesSystems.diagonalPowerOnSet u {s}) v = cδ s • v := fun s => by
    rw [hvdef, hmk1, ← map_smul]
    exact congrArg C.mkQ (hE.diagonalEigenvalue s)
  obtain ⟨hIso, hop⟩ := hDv (ρ.Y ⧸ C) σ₁ v hfix1 hdia
  obtain ⟨e, hedef⟩ : ∃ e : ℕ → ℂ, e = fun j => uOperatorEigenvalue cU j / (Ideal.absNorm x.v.asIdeal : ℂ) ^ (j * IwahoriModel.Rank.r) := ⟨_, rfl⟩
  have hne : ∀ j ≤ IwahoriModel.Rank.r, e j ≠ 0 := fun j hj => hedef ▸ div_ne_zero (ExponentSymmetricValues.uEigenvalue_ne_zero hU hj) (pow_ne_zero _ hQ)
  obtain ⟨ξ', hc, hξu, hξϖ, hvec⟩ := hB1 x IwahoriModel.Rank.r χ ϖ e (fun j => (hχ j).1) hT.unif hne
  have hkRe : ∀ j ≤ IwahoriModel.Rank.r, TameTaylorWilesSystems.hkR σ₁ (TameTaylorWilesSystems.IwahoriSubgroup₃ x.v IwahoriModel.Rank.r) (TameTaylorWilesSystems.IwahoriSubgroup₃ x.v IwahoriModel.Rank.r)
      (TameTaylorWilesSystems.chB x.v (fun i => i.val) χ) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS IwahoriModel.Rank.r j)) v = e j • v := by
    intro j hj
    rw [← (hop j hj)]
    rcases j with _ | s
    · rw [ExponentEigenvector.diS_zero_eq_one, CoinvariantsOfQuotient.dblOne σ₁ _ v hfix1, hedef]
      simp [uOperatorEigenvalue]
    · have h1 := hc1 ⟨s, by omega⟩
      have h2 : C.mkQ _ = 0 := (Submodule.Quotient.mk_eq_zero C).2 (by rw [hCdef]; exact h1)
      have h3 : cU ⟨s, by omega⟩ • v = (Ideal.absNorm x.v.asIdeal : ℂ) ^ (((s : ℕ) + 1) * IwahoriModel.Rank.r) •
          σ₁.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (NormFunctor.IwahoriPowerSubgroup (v := x.v) IwahoriModel.Rank.r M)
            (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS IwahoriModel.Rank.r ((s : ℕ) + 1)))) v := by
        rw [hvdef, ← CoinvariantsOfQuotient.dblComp ρ.π σ₁ firstDiagonalBlock C.mkQ (fun h w => (hmk1 h w).symm), ← map_smul, ← map_smul,
          ← sub_eq_zero, ← map_sub]
        exact h2
      have hq : (Ideal.absNorm x.v.asIdeal : ℂ) ^ (((s : ℕ) + 1) * IwahoriModel.Rank.r) ≠ 0 := pow_ne_zero _ hQ
      have h4 := congrArg (fun w => ((Ideal.absNorm x.v.asIdeal : ℂ) ^ (((s : ℕ) + 1) * IwahoriModel.Rank.r))⁻¹ • w) h3
      simp only [smul_smul, inv_mul_cancel₀ hq, one_smul] at h4
      rw [← h4, hedef]
      congr 1
      simp only [uOperatorEigenvalue, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero s), dif_pos (show s < IwahoriModel.Rank.r by omega)]
      field_simp
  have hfix2 : ∀ g ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin IwahoriModel.Rank.r), σ₂ g v = v := fun g hg' => by
    rw [hvdef, hmk2, hE.fix _ ((hK _).2 ((hPar x M hM).2 g hg'))]
  have htk : ∀ k : Fin (IwahoriModel.Rank.r + 1), σ₂.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x.v (Fin IwahoriModel.Rank.r))
      (UnitaryTraceFormula.tk x.v IwahoriModel.Rank.r k)⁻¹) v = (cB k / (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((k : ℕ) * IwahoriModel.Rank.r)) • v := by
    intro k
    have h2 : C.mkQ _ = 0 := (Submodule.Quotient.mk_eq_zero C).2 (by rw [hCdef]; exact hc2 k)
    have h3 : cB k • v = (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((k : ℕ) * IwahoriModel.Rank.r) •
        σ₂.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x.v (Fin IwahoriModel.Rank.r)) (UnitaryTraceFormula.tk x.v IwahoriModel.Rank.r k)⁻¹) v := by
      rw [hvdef, ← CoinvariantsOfQuotient.dblComp ρ.π σ₂ secondDiagonalBlock C.mkQ (fun h w => (hmk2 h w).symm), ← map_smul, ← map_smul,
        ← sub_eq_zero, ← map_sub]
      exact h2
    have hq : (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((k : ℕ) * IwahoriModel.Rank.r) ≠ 0 := pow_ne_zero _ hQ
    rw [div_eq_inv_mul, ← smul_smul, h3, smul_smul, inv_mul_cancel₀ hq, one_smul]
  obtain ⟨z, Wq, l₀, hmo, hb, ⟨w, hwW, hw0⟩, hl0, hW⟩ := hTw x IwahoriModel.Rank.r (ρ.Y ⧸ C) σ₁ σ₂ v χ ϖ e
    (fun k => cB k / (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((k : ℕ) * IwahoriModel.Rank.r)) ξ' IwahoriModel.Rank.pos hs1 hs2 hcm hv0 hIso hkRe
    (fun y' hy1 hy2 => hvec _ σ₁ y' hs1 hy1 hy2) hfix2 htk
  have htame : ∀ i (t : x.Kˣ), Valued.v ((t : x.K) - 1) < 1 → ξ' i t = 1 := fun i t ht => by
    have h5 := hξu i t (ExponentSymmetricValues.unitOfTame ht)
    rw [(hχ i).1.2.2 _ ht] at h5
    exact Units.val_eq_one.1 h5
  have htameX : ∀ i (t : x.Kˣ), Valued.v ((t : x.K) - 1) < 1 → JacquetExponentCharacter.xiOf ξ' z i t = 1 := by
    intro i t h
    have hu := ExponentSymmetricValues.unitOfTame h
    unfold JacquetExponentCharacter.xiOf
    split_ifs
    · rw [MonoidHom.mul_apply, htame _ t h, ExponentSymmetricValues.nuUnit hu, one_mul]
    · rw [MonoidHom.mul_apply, ExponentSymmetricValues.nuUnit hu, ExponentSymmetricValues.nuUnit hu, one_mul]
  have hdg : ∀ d w, C.mkQ (ρ.π (TameTaylorWilesSystems.ParahoricBlocks.dgU d) w) = σ₁ (TameTaylorWilesSystems.ParahoricBlocks.dgU fun i : Fin IwahoriModel.Rank.r => d ⟨i, by omega⟩)
      (σ₂ (TameTaylorWilesSystems.ParahoricBlocks.dgU fun i : Fin IwahoriModel.Rank.r => d ⟨IwahoriModel.Rank.r + i, by omega⟩) (C.mkQ w)) := fun d w => by
    rw [hmk2, hmk1, ← SymplecticTransfer.LB.pi_mul, ← hSp x d]
  have hcvall : ∀ w ∈ cv ρ.π (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v (2 * IwahoriModel.Rank.r)),
      C.mkQ w ∈ cv σ₁ (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v IwahoriModel.Rank.r) ⊔ cv σ₂ (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v IwahoriModel.Rank.r) := by
    intro w hw
    refine (coinvariantsKer_le₂ (S := (cv σ₁ (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v IwahoriModel.Rank.r) ⊔ cv σ₂ (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v IwahoriModel.Rank.r)).comap C.mkQ)
      (fun n hn ξ => ?_)) hw
    obtain ⟨a, b, c, ha, hb', hc', rfl⟩ := hUG x n hn
    have e1 : ρ.π (a * firstDiagonalBlock b * secondDiagonalBlock c) ξ - ξ =
        (ρ.π a (ρ.π (firstDiagonalBlock b) (ρ.π (secondDiagonalBlock c) ξ)) - ρ.π (firstDiagonalBlock b) (ρ.π (secondDiagonalBlock c) ξ)) +
          ((ρ.π (firstDiagonalBlock b) (ρ.π (secondDiagonalBlock c) ξ) - ρ.π (secondDiagonalBlock c) ξ) + (ρ.π (secondDiagonalBlock c) ξ - ξ)) := by
      rw [map_mul, map_mul]; simp only [Module.End.mul_apply]; abel
    have z1 : C.mkQ (ρ.π a (ρ.π (firstDiagonalBlock b) (ρ.π (secondDiagonalBlock c) ξ)) - ρ.π (firstDiagonalBlock b) (ρ.π (secondDiagonalBlock c) ξ)) = 0 :=
      (Submodule.Quotient.mk_eq_zero C).2 (by rw [hCdef]; exact action_sub_mem_coinvariantsKer ((hUm a).2 ha) _)
    rw [Submodule.mem_comap, e1, map_add, map_add, z1, zero_add]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [map_sub, ← hmk1]; exact action_sub_mem_coinvariantsKer hb' _
    · rw [map_sub, ← hmk2]; exact action_sub_mem_coinvariantsKer hc' _
  refine ⟨ξ', z, hc, htame, fun i => ⟨by rw [hξu i u hT.unit]; exact (hχ i).2, hcM i, ?_⟩, hmo, hb,
    fun d hd => hTT x _ _ d htameX hd, Wq.comap C.mkQ, l₀ ∘ₗ C.mkQ, ?_, ?_, ?_, ?_⟩
  · have h6 := hξϖ i
    rw [hedef] at h6
    exact h6
  · intro d w hw
    have hm := (hW (fun i : Fin IwahoriModel.Rank.r => d ⟨i, by omega⟩) (fun i : Fin IwahoriModel.Rank.r => d ⟨IwahoriModel.Rank.r + i, by omega⟩) _ hw).1
    rw [← hdg] at hm
    obtain ⟨a, ha, c, hcc, hac⟩ := Submodule.mem_sup.1 hm
    obtain ⟨c', hc'm, rfl⟩ := hcv1 hcc
    refine Submodule.mem_sup.2 ⟨ρ.π (TameTaylorWilesSystems.ParahoricBlocks.dgU d) w - c', ?_, c', hc'm, sub_add_cancel _ _⟩
    rw [Submodule.mem_comap, map_sub, ← hac, add_sub_cancel_right]
    exact ha
  · obtain ⟨w', rfl⟩ := Submodule.mkQ_surjective C w
    exact ⟨w', hwW, hw0⟩
  · intro w hw
    exact hl0 _ (hcvall w hw)
  · intro d w hw
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hdg, (hW (fun i : Fin IwahoriModel.Rank.r => d ⟨i, by omega⟩) (fun i : Fin IwahoriModel.Rank.r => d ⟨IwahoriModel.Rank.r + i, by omega⟩) _ hw).2, hTC x ξ' z d]
end ExponentEigenvector
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
theorem gExFun_holds : GExFun := fun _x _a _ρ S l₀ lam hg hS hne hc he h1 =>
  StableEigenspaceSup.main_aux hg.1 hg.2 S l₀ lam hS hne hc he h1
end WeightedShifting
end
end
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphicComparison (GLv)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TorusBlockValues

theorem leftBlock_val [IwahoriModel.Rank] {A : Type} [CommRing A] (g : GL (Fin IwahoriModel.Rank.r) A) :
    ((firstDiagonalBlock g : GL (Fin (2 * IwahoriModel.Rank.r)) A) : Matrix (Fin (2 * IwahoriModel.Rank.r)) (Fin (2 * IwahoriModel.Rank.r)) A) =
      Matrix.reindex (finCongr (two_mul IwahoriModel.Rank.r)).symm (finCongr (two_mul IwahoriModel.Rank.r)).symm
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (g : Matrix _ _ A) 0 0 1)) := rfl

theorem rightBlock_val [IwahoriModel.Rank] {A : Type} [CommRing A] (g : GL (Fin IwahoriModel.Rank.r) A) :
    ((secondDiagonalBlock g : GL (Fin (2 * IwahoriModel.Rank.r)) A) : Matrix (Fin (2 * IwahoriModel.Rank.r)) (Fin (2 * IwahoriModel.Rank.r)) A) =
      Matrix.reindex (finCongr (two_mul IwahoriModel.Rank.r)).symm (finCongr (two_mul IwahoriModel.Rank.r)).symm
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 0 0 (g : Matrix _ _ A))) := rfl

end TorusBlockValues
end WeightedShifting

namespace WeightedShifting
namespace TorusBlockValues

theorem continuous_leftBlock [IwahoriModel.Rank] (x : Pt) :
    Continuous (firstDiagonalBlock : GLv (Fin IwahoriModel.Rank.r) x.v →* GLv (Fin (2 * IwahoriModel.Rank.r)) x.v) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · show Continuous fun g : GLv (Fin IwahoriModel.Rank.r) x.v => Units.val (firstDiagonalBlock g)
    simp_rw [leftBlock_val]
    exact ((Units.continuous_val.matrix_fromBlocks continuous_const continuous_const
      continuous_const).matrix_reindex _ _).matrix_reindex _ _
  · show Continuous fun g : GLv (Fin IwahoriModel.Rank.r) x.v => Units.val (firstDiagonalBlock g)⁻¹
    simp_rw [← map_inv, leftBlock_val]
    exact ((Units.continuous_coe_inv.matrix_fromBlocks continuous_const continuous_const
      continuous_const).matrix_reindex _ _).matrix_reindex _ _

theorem continuous_rightBlock [IwahoriModel.Rank] (x : Pt) :
    Continuous (secondDiagonalBlock : GLv (Fin IwahoriModel.Rank.r) x.v →* GLv (Fin (2 * IwahoriModel.Rank.r)) x.v) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · show Continuous fun g : GLv (Fin IwahoriModel.Rank.r) x.v => Units.val (secondDiagonalBlock g)
    simp_rw [rightBlock_val]
    exact ((continuous_const.matrix_fromBlocks continuous_const continuous_const
      Units.continuous_val).matrix_reindex _ _).matrix_reindex _ _
  · show Continuous fun g : GLv (Fin IwahoriModel.Rank.r) x.v => Units.val (secondDiagonalBlock g)⁻¹
    simp_rw [← map_inv, rightBlock_val]
    exact ((continuous_const.matrix_fromBlocks continuous_const continuous_const
      Units.continuous_coe_inv).matrix_reindex _ _).matrix_reindex _ _

theorem vOne {x : Pt} (t : x.K) (h : Valued.v (t - 1) < 1) : Valued.v t = 1 := by
  have e : t = (t - 1) + 1 := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact h), map_one]

theorem normOne {x : Pt} (t : x.K) (h : Valued.v (t - 1) < 1) : ‖t‖ = 1 := by
  have hv := vOne t h
  refine le_antisymm (Valued.toNormedField.norm_le_one_iff.2 hv.le) (not_lt.1 fun hl => ?_)
  have := Valued.toNormedField.norm_lt_one_iff.1 hl
  rw [hv] at this
  exact lt_irrefl _ this

theorem torusCharacter_eq_one_of_tame (x : Pt) (a : ℕ) (ξ : Fin a → BaseChangeAndInduction.Chr x) (d : Fin a → (TameTaylorWilesSystems.Fv x.v)ˣ)
    (hξ : ∀ i (t : x.Kˣ), Valued.v ((t : x.K) - 1) < 1 → ξ i t = 1)
    (hd : ∀ i, Valued.v ((d i : TameTaylorWilesSystems.Fv x.v) - 1) < 1) : torC ξ d = 1 := by
  unfold torC
  rw [Finset.prod_eq_one fun i _ => ?_, Units.val_one]
  rw [MonoidHom.mul_apply, hξ i (d i) (hd i), one_mul]
  ext
  rw [TameTaylorWilesSystems.ParahoricBlocks.normCharacter_val, normOne (x := x) (d i : TameTaylorWilesSystems.Fv x.v) (hd i)]
  simp

end TorusBlockValues
end WeightedShifting
end
end
section
namespace WeightedShifting

theorem gExCont_holds : GExCont := fun x => ⟨TorusBlockValues.continuous_leftBlock x, TorusBlockValues.continuous_rightBlock x⟩

theorem gExTorT_holds : GExTorT := TorusBlockValues.torusCharacter_eq_one_of_tame

end WeightedShifting
end
