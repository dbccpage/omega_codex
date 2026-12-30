import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.TorsionPointValuations
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.MonogenicCotangent
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.CentralMultiplier
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.FrobeniusSymmetricTensors
import Gln.Functoriality.SmallRank.ModuliSpaces.ShimuraIntegralModels.SplitPlaces
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.FrobeniusCosetAdjustment
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.FamilyZeroSectionValuation
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels Crystallinity Crystallinity.ShimuraVarietyDatum

theorem zero_le_zv (c : Ctx) (ν : c.Ω → ℝ) {B : c.B} {p : c.P} (M : c.M B p) (y : c.D.V) : 0 ≤ zv c ν M y :=
  Real.sSup_nonneg fun _ hr => hr.1

theorem isIntegralExtensionPoint_zero (c : Ctx) {B : c.B} {p : c.P} (M : c.M B p) (y : c.D.V) (hy : y ∈ c.D.Λ) : IsIntegralExtensionPoint c M y 0 := by
  unfold IsIntegralExtensionPoint
  rw [(p.μ.ker y).2 hy, FrobeniusSymmetricTensors.zero_comp_baseChange₃ M.bc]
  refine (FrobeniusSymmetricTensors.zero_val _ _ _ _ ?_).symm
  rw [← specMap_comp₂₈, ← specMap_comp₂₈]
  congr 1
  ext x
  simp [B.inc_val]

theorem zv_eq_zero_of_mem_lattice (c : Ctx) (ν : c.Ω → ℝ) {B : c.B} {p : c.P} (M : c.M B p) (y : c.D.V) (hy : y ∈ c.D.Λ) :
    zv c ν M y = 0 := by
  unfold zv
  apply Real.sSup_of_not_bddAbove
  rintro ⟨b, hb⟩
  have h1 : |b| + 1 ∈ {r : ℝ | 0 ≤ r ∧ ∀ z, IsIntegralExtensionPoint c M y z →
      spm (Ideal.Quotient.mk (Iν c ν r)) ≫ z.1 = spm (Ideal.Quotient.mk (Iν c ν r)) ≫ (0 : M.u.X.Pt (spm B.inc)).1} :=
    ⟨by positivity, fun z hz => by rw [ZeroSectionValuation.integral_point_unique c B p M y z 0 hz (isIntegralExtensionPoint_zero c M y hy)]⟩
  have := hb h1
  linarith [le_abs_self b]

theorem col_mem {c : UnitaryAlgebraSetting} {w : Pl c.k} (l : Loc c.D w) (y : Fin c.D.N → Ew c.k w) (hy : IsIntegralVector₆ y) : l.col y ∈ c.D.Λ := by
  refine (l.ι_mem _).2 fun i j => ?_
  simp only [Matrix.of_apply]
  split_ifs
  · exact hy i
  · simp

theorem famValZ_holds : FamValZ := by
  intro c T L w l ψ i hi S hp X H hN M loc spl hpj hM ν hν v p
  unfold torsionPointValuation
  apply zv_eq_zero_of_mem_lattice
  have e := (QuotientAddGroup.mk_surjective (0 : TorsionPointQuotient c.k w c.D.N)).choose_spec
  exact col_mem l _ ((QuotientAddGroup.eq_zero_iff _).1 e)

theorem famVal_of (vz : FamValZ) (vp : FamValP) (va : FamValA) : FamVal := by
  intro c T L w l ψ i hi S hp X H hN M loc spl hpj hM ν hν
  exact ⟨fun v p x => zero_le_zv _ _ _ _, vz c T L w l ψ i hi S hp X H hN M loc spl hpj hM ν hν,
    vp c T L w l ψ i hi S hp X H hN M loc spl hpj hM ν hν, va c T L w l ψ i hi S hp X H hN M loc spl hpj hM ν hν⟩

theorem zv_congr_of_eta_eq (c : Ctx) (ν : c.Ω → ℝ) {B : c.B} {p : c.P} (M : c.M B p) {y y' : c.D.V}
    (h : p.μ.η y = p.μ.η y') : zv c ν M y = zv c ν M y' := by
  unfold zv IsIntegralExtensionPoint
  rw [h]

theorem col_sub {c : UnitaryAlgebraSetting} {w : Pl c.k} (l : Loc c.D w) (y y' : Fin c.D.N → Ew c.k w) :
    l.col y - l.col y' = l.col (y - y') := by
  unfold Loc.col
  rw [← map_sub]
  congr 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.of_apply, Pi.sub_apply]
  split_ifs <;> simp

theorem familyValuation_mk {c : UnitaryAlgebraSetting} {T : UnitarySimilitudeShimura.Tower c.C c.I} (L : ShimuraTowerIdentification₂ c T) {w : Pl c.k} {l : Loc c.D w} {i : Lev c.D}
    (hi : l.Good i) (S : Sh i (sW w)) (hp : IsProper S.f) (X : ∀ v, Cx l v) (H : PointsWithModels.Hy) (hN : HNd l)
    (ν : UnitarySimilitudeShimura.Over c.k w → Qb → ℝ) (v : UnitarySimilitudeShimura.Over c.k w) (p : T.Pt) (y : Fin c.D.N → Ew c.k w) :
    torsionPointValuation L hi S hp X H hN ν v p (y : TorsionPointQuotient c.k w c.D.N) =
      zv ((X v).ctx hi) (ν v) ((Cx.fam (X v) hi S hp L H hN).M p) (l.col y) := by
  unfold torsionPointValuation
  apply zv_congr_of_eta_eq
  have e := (QuotientAddGroup.mk_surjective (y : TorsionPointQuotient c.k w c.D.N)).choose_spec
  have h := QuotientAddGroup.eq.1 e.symm
  rw [neg_add_eq_sub] at h
  rw [← sub_eq_zero, ← map_sub, ((Cx.fam (X v) hi S hp L H hN).P p).μ.ker, col_sub]
  exact col_mem l _ h

theorem nv_of {c : UnitaryAlgebraSetting} {w : Pl c.k} {l : Loc c.D w} {v : UnitarySimilitudeShimura.Over c.k w} (X : Cx l v) {i : Lev c.D}
    (hi : l.Good i) {ν : UnitarySimilitudeShimura.Over c.k w → Qb → ℝ} (hν : NuAx ν) : IsNormalisedRealValuation (X.ctx hi) (ν v) where
  mul := hν.mul v
  int a ha := (hν.int v a ha).trans ⟨by rintro ⟨x, rfl⟩; rw [← X.val]; exact (X.e x).2,
    fun h => ⟨X.e.symm ⟨a, h⟩, by rw [← X.val]; simp⟩⟩
  nrm a n h := by
    have e : (((X.ctx hi).s a : X.𝒪) : Qb) = algebraMap c.k Qb (a : c.k) := RingHom.congr_fun X.eq a
    rw [e]
    exact hν.nrm v (a : c.k) n h

theorem int_of_col {c : UnitaryAlgebraSetting} {w : Pl c.k} (l : Loc c.D w) (y : Fin c.D.N → Ew c.k w) (h : l.col y ∈ c.D.Λ) :
    IsIntegralVector₆ y := fun i => by
  have := (l.ι_mem _).1 h i 0
  simp only [Matrix.of_apply, ↓reduceIte] at this
  exact this

theorem familyValuation_pos_of_zeroSection (zp : ZeroSectionValuationPos) : FamValP := by
  intro c T L w l ψ i hi S hp X H hN M loc spl hpj hM ν hν v p x hx
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [familyValuation_mk, hM.W]
  have hy : l.col y ∉ c.D.Λ := fun h => hx ((QuotientAddGroup.eq_zero_iff y).2 (int_of_col l y h))
  rw [(zp ((X v).ctx hi) (ν v) _ _ ((Cx.fam (X v) hi S hp L H hN).M p) (l.col y) (nv_of (X v) hi hν) hy).2]
  have et0 : l.Et 0 := ⟨(1 : ℕ), LocalAnnihilatorLattice.etaleCentral_natCast l fun e => l.prime.one_lt.ne' (Nat.dvd_one.1 e), by simp⟩
  have ws := ((H.ws ((X v).ctx hi) _ _ ((Cx.fam (X v) hi S hp L H hN).M p)).2.2.2.1 0
    (Matrix.of fun i j => if j = 0 then y i else 0) et0)
  rw [zero_add] at ws
  unfold Loc.col
  rw [ws]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨a, ha, z, hz, e⟩ := h 0
    refine ⟨a, ha, QuotientAddGroup.eq.2 ?_⟩
    have e' : y = a + z := by
      funext i
      have := congrFun e i
      simp only [Matrix.of_apply, ↓reduceIte] at this
      exact this
    have : -y + a = -z := by rw [e']; abel
    rw [this]
    exact (standardLattice c.k w c.D.N).neg_mem hz
  · rintro ⟨a, ha, e⟩
    refine ⟨c.D.Λ.zero_mem, fun j => ?_⟩
    by_cases hj : j = 0
    · subst hj
      refine ⟨a, ha, y - a, ?_, ?_⟩
      · have h := (standardLattice c.k w c.D.N).neg_mem (QuotientAddGroup.eq.1 e)
        rw [neg_add, neg_neg, ← sub_eq_add_neg] at h
        exact h
      · funext i
        simp only [Matrix.of_apply, ↓reduceIte, Pi.add_apply, Pi.sub_apply]
        abel
    · refine ⟨0, Submodule.zero_mem _, 0, fun i => by simp, ?_⟩
      funext i
      simp [Matrix.of_apply, hj]
end IwahoriModel.IwahoriLevelModel₂.FamilyZeroSectionValuation
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels Crystallinity Crystallinity.ShimuraVarietyDatum

namespace TorsionValuationIsogeny

def TorsionValuationMonoOfRel : Prop := ∀ (c : Ctx) (ν : c.Ω → ℝ) (B B' : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B' p') (δ : c.D.G)
  (y : Fin c.D.N → Kw c.w), IsNormalisedRealValuation c ν → Rel δ p p' → IsIntegralMatrix₅ (c.l.cw δ⁻¹) → c.l.col (c.l.cw δ⁻¹ *ᵥ y) ∉ c.D.Λ →
  zv c ν M (c.l.col y) ≤ zv c ν M' (c.l.col (c.l.cw δ⁻¹ *ᵥ y))


theorem famValA_of (zr : TorsionValuationMonoOfRel) : FamValA := by
  intro c T L w l ψ i hi S hp X H hN M loc spl hpj hM ν hν v p δ y hI hV
  obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
  have cw := loc.1
  rw [← map_inv, ← cw] at hI hV ⊢
  rw [FamilyZeroSectionValuation.familyValuation_mk, FamilyZeroSectionValuation.familyValuation_mk]
  exact zr ((X v).ctx hi) (ν v) _ _ _ _ _ _ δ y (FamilyZeroSectionValuation.nv_of (X v) hi hν) ((Cx.fam (X v) hi S hp L H hN).rel' p δ) hI
    (fun h => hV (FamilyZeroSectionValuation.int_of_col l _ h))
end TorsionValuationIsogeny
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitaryShimuraModels UnitaryShimuraModels.AbS

namespace TorsionValuationIsogeny

def TorsionValuationModelIndep : Prop := ∀ (c : Ctx) (ν : c.Ω → ℝ) (B B₂ : c.B) (p : c.P) (M : c.M B p) (M₂ : c.M B₂ p) (y : c.D.V),
  IsNormalisedRealValuation c ν → zv c ν M y = zv c ν M₂ y

def ArithZ : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (w : FinitePlace₂ k) (l : Loc D w) (δ : D.G) (m : ℕ),
  0 < m → (∀ v ∈ D.Λ, m • δ⁻¹ • v ∈ D.Λ) → IsIntegralMatrix₅ (l.cw δ⁻¹) → ∀ u : Fin D.N → Kw w,
  ∃ z : D.Z, (∀ i, Valued.v ((integersToCompletion w (D.τ z) - 1) * u i) ≤ 1) ∧ ∀ v ∈ D.Λ, (z : D.O) • δ⁻¹ • v ∈ D.Λ


theorem torsionValuation_le_of_hom (zp : ZeroSectionValuationPos) (zc : TorsionValuationModelIndep) (dbc : ModelUniquenessDescent) (c : Ctx) (ν : c.Ω → ℝ) (B B' : c.B) (p p' : c.P)
    (M : c.M B p) (M' : c.M B' p') (φ : Hom p.X p'.X) (y y' : c.D.V) (hν : IsNormalisedRealValuation c ν) (hy' : y' ∉ c.D.Λ)
    (h : Hom.app φ _ (p.μ.η y) = p'.μ.η y') : zv c ν M y ≤ zv c ν M' y' := by
  obtain ⟨B₂, hSH, h1, h2, -⟩ := (dbc c).1 B B' ∅
  obtain ⟨M₂, -, -⟩ := (dbc c).2.1 B B₂ p M h1
  obtain ⟨M₂', -, -⟩ := (dbc c).2.1 B' B₂ p' M' h2
  obtain ⟨φ₀, hφ₀⟩ := (dbc c).2.2.2 B₂ _ _ M₂.u.X M₂'.u.X p.X p'.X M₂.gA M₂'.gA φ hSH M₂.bc M₂'.bc
  rw [zc c ν B B₂ p M M₂ y hν, zc c ν B' B₂ p' M' M₂' y' hν]
  refine ZeroSectionValuation.zeroSectionValuationMono_of' zp c ν B₂ p p' M₂ M₂' φ₀ y y' hν hy' ?_
  rw [← hφ₀, ← Category.assoc, ← Hom.app_val, h]

theorem col_mem' {k : Type} [Field k] [NumberField k] {D : Dat k} [NeZero D.N] {w : FinitePlace₂ k} (l : Loc D w)
    (y : Fin D.N → Kw w) (hy : IntV y) : l.col y ∈ D.Λ := by
  refine (l.ι_mem _).2 fun i j => ?_
  simp only [Matrix.of_apply]
  split_ifs
  · exact hy i
  · simp

theorem col_sub' {k : Type} [Field k] [NumberField k] {D : Dat k} [NeZero D.N] {w : FinitePlace₂ k} (l : Loc D w)
    (y y' : Fin D.N → Kw w) : l.col y - l.col y' = l.col (y - y') := by
  unfold Loc.col
  rw [← map_sub]
  congr 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.of_apply, Pi.sub_apply]
  split_ifs <;> simp

theorem col_mul {k : Type} [Field k] [NumberField k] {D : Dat k} [NeZero D.N] {w : FinitePlace₂ k} (l : Loc D w)
    (δ : D.G) (y : Fin D.N → Kw w) : δ • l.col y = l.col (l.cw δ *ᵥ y) := by
  unfold Loc.col
  rw [l.smul_embedding_eq_localMatrix_mul]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct]
  split_ifs <;> simp

theorem col_z {k : Type} [Field k] [NumberField k] {D : Dat k} [NeZero D.N] {w : FinitePlace₂ k} (l : Loc D w)
    (z : D.Z) (y : Fin D.N → Kw w) : (z : D.O) • l.col y = l.col (integersToCompletion w (D.τ z) • y) := by
  unfold Loc.col
  rw [← l.ι_lin, l.ρ_cen]
  congr 1
  ext i j
  rw [Matrix.scalar_apply, Matrix.mul_diagonal]
  simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · exact mul_comm _ _
  · exact zero_mul _

theorem torsionValuationMonoOfRel_of (zp : ZeroSectionValuationPos) (zc : TorsionValuationModelIndep) (az : ArithZ) (dbc : ModelUniquenessDescent) (isog : IsogOf) (fac : Factor) : TorsionValuationMonoOfRel := by
  intro c ν B B' p p' M M' δ y hν h hI hV
  set u := c.l.cw δ⁻¹ *ᵥ y
  have hm : ∃ m : ℕ, 0 < m ∧ ∀ v ∈ c.D.Λ, m • δ⁻¹ • v ∈ c.D.Λ := by
    obtain ⟨m, -, -, φ, hm, -, -, -, -, hη⟩ := h
    refine ⟨m, hm, fun v hv => (p'.μ.ker _).1 ?_⟩
    rw [← hη, smul_inv_smul, (p.μ.ker v).2 hv, map_zero]
  obtain ⟨m, hm, hmΛ⟩ := hm
  obtain ⟨z, hz1, hz⟩ := az c.k c.D c.w c.l δ m hm hmΛ hI u
  obtain ⟨φ, hφ⟩ := TorsionValuationIsogeny.hom_z isog fac h z hz
  have hd : c.l.col u - c.l.col (integersToCompletion c.w (c.D.τ z) • u) ∈ c.D.Λ := by
    rw [col_sub']
    refine col_mem' c.l _ fun i => ?_
    have e : (u - integersToCompletion c.w (c.D.τ z) • u) i = -((integersToCompletion c.w (c.D.τ z) - 1) * u i) := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, Valuation.map_neg]
    exact hz1 i
  have hη : p'.μ.η (c.l.col (integersToCompletion c.w (c.D.τ z) • u)) = p'.μ.η (c.l.col u) := by
    rw [← sub_eq_zero, ← map_sub, p'.μ.ker]
    have := c.D.Λ.neg_mem hd
    rwa [neg_sub] at this
  have hy' : c.l.col (integersToCompletion c.w (c.D.τ z) • u) ∉ c.D.Λ := fun h' => hV (by
    have := c.D.Λ.add_mem hd h'
    rwa [sub_add_cancel] at this)
  rw [← FamilyZeroSectionValuation.zv_congr_of_eta_eq c ν M' hη]
  refine torsionValuation_le_of_hom zp zc dbc c ν B B' p p' M M' φ _ _ hν hy' ?_
  have e : c.l.col y = δ • c.l.col u := by
    rw [col_mul]
    show c.l.col y = c.l.col (c.l.cw δ *ᵥ (c.l.cw δ⁻¹ *ᵥ y))
    rw [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]
  rw [e, hφ, col_z]
end TorsionValuationIsogeny
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.TorsionValuationIsogeny
open UnitaryShimuraModels UnitaryShimuraModels.LocalAnnihilatorLattice UnitaryShimuraModels.HeckeRelationCalculus NumberField IsDedekindDomain

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k}

theorem integralMatrix_mul_local {A B : Matrix (Fin D.N) (Fin D.N) (Kw w)} (hA : IsIntegralMatrix₅ A) (hB : IsIntegralMatrix₅ B) : IsIntegralMatrix₅ (A * B) :=
  fun i j => by
    rw [Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun x _ => ?_
    rw [map_mul]
    exact mul_le_one' (hA i x) (hB x j)

theorem idem_w (l : Loc D w) (a K : ℕ) : ∃ (n : ℕ) (e s : D.Z), (l.b₀ : D.Z) ^ n * e = (l.p : D.Z) ^ a * s ∧
    D.τ e - 1 ∈ w.asIdeal ^ K := by
  obtain ⟨k₀, hk, s, hs⟩ := fin_idem l.b₀ (N := l.p ^ a) (pow_ne_zero _ l.prime.ne_zero)
  set f := l.b₀ ^ k₀
  have hi : IsIdempotentElem (Ideal.Quotient.mk (Ideal.span {((l.p ^ a : ℕ) : D.Z)}) f) := by
    show _ * _ = _
    rw [← map_mul, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨s, by rw [← hs]; ring⟩
  have hi' := hi.pow (n := K + 1)
  have h2 : f ^ (K + 1) * (1 - f ^ (K + 1)) ∈ Ideal.span {((l.p ^ a : ℕ) : D.Z)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, map_one, map_pow, mul_sub, mul_one, ← sq, hi'.pow_succ_eq 1,
      sub_self]
  obtain ⟨s', hs'⟩ := Ideal.mem_span_singleton'.1 h2
  refine ⟨k₀ * (K + 1), 1 - f ^ (K + 1), s', ?_, ?_⟩
  · rw [pow_mul, ← hs']; push_cast; ring
  · have hb := tau_b0 l
    rw [map_sub, map_one, sub_sub_cancel_left, map_pow, map_pow]
    refine (Ideal.neg_mem_iff _).2 (Ideal.pow_le_pow_right (show K ≤ k₀ * (K + 1) by nlinarith) ?_)
    rw [← pow_mul]
    exact Ideal.pow_mem_pow hb _

theorem arith_core (l : Loc D w) (δ : D.G) (m : ℕ) (hm : 0 < m) (hmΛ : ∀ v ∈ D.Λ, m • δ⁻¹ • v ∈ D.Λ)
    (hI : IsIntegralMatrix₅ (l.cw δ⁻¹)) (K : ℕ) :
    ∃ z : D.Z, D.τ z - 1 ∈ w.asIdeal ^ K ∧ ∀ v ∈ D.Λ, (z : D.O) • δ⁻¹ • v ∈ D.Λ := by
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
    rw [Subring.coe_mul, mul_smul, ← G_z δ⁻¹ e v, hev, smul_add, smul_add, l.smul_embedding_eq_localMatrix_mul, smul_nsmul']
    refine D.Λ.add_mem (D.Λ.smul_mem _ ((l.ι_mem _).2 (integralMatrix_mul_local hI hYint))) ?_
    refine ann_nat.2 ?_
    rw [hd, ← mul_smul, show m' * d * l.p ^ a = d * (l.p ^ a * m') by ring, mul_smul]
    exact nsmul_mem (hmΛ _ hY₀) d

theorem val_mem_pow {x : 𝓞 k} {K : ℕ} (h : x ∈ w.asIdeal ^ K) :
    Valued.v (integersToCompletion w x) ≤ WithZero.exp (-(K : ℤ)) := by
  show Valued.v (algebraMap k (Kw w) (algebraMap (𝓞 k) k x)) ≤ _
  have := (HeightOneSpectrum.intValuation_le_pow_iff_mem w x K).2 h
  rw [← HeightOneSpectrum.valuation_of_algebraMap (K := k)] at this
  rwa [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at this

theorem arithZ_holds : ArithZ := by
  intro k _ _ D w l δ m hm hmΛ hI u
  have hg : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)
  choose n hn using fun i => val_pow_le (Valued.v (u i)) hg
  obtain ⟨z, hz, hz'⟩ := arith_core l δ m hm hmΛ hI (∑ i, n i)
  refine ⟨z, fun i => ?_, hz'⟩
  have h1 := val_mem_pow hz
  rw [map_sub, map_one] at h1
  rw [map_mul, mul_comm]
  refine le_trans (mul_le_mul' le_rfl (h1.trans ?_)) (hn i)
  rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, smul_neg, nsmul_eq_mul, mul_one, neg_le_neg_iff]
  exact_mod_cast Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
end IwahoriModel.IwahoriLevelModel₂.TorsionValuationIsogeny
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.TorsionValuationIsogeny
open UnitaryShimuraModels UnitaryShimuraModels.AbS

def zeroCongruenceRadii (c : Ctx) (ν : c.Ω → ℝ) {B : c.B} {p : c.P} (M : c.M B p) (y : c.D.V) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ ∀ z, IsIntegralExtensionPoint c M y z →
    spm (Ideal.Quotient.mk (Iν c ν r)) ≫ z.1 = spm (Ideal.Quotient.mk (Iν c ν r)) ≫ (0 : M.u.X.Pt (spm B.inc)).1}

theorem inc_comp (c : Ctx) {B B₃ : c.B} (h : B.O ≤ B₃.O) : B₃.inc.comp (Subring.inclusion h) = B.inc :=
  RingHom.ext fun x => Subtype.ext (by simp [B.inc_val, B₃.inc_val])

theorem sub_comp (c : Ctx) (B : c.B) :
    spm c.𝒪.subtype ≫ spm B.inc = spm (algebraMap c.Ω c.Ω) ≫ spm B.O.subtype := by
  rw [← specMap_comp₂₈, ← specMap_comp₂₈]
  congr 1
  exact RingHom.ext fun x => by simp [B.inc_val]

theorem exists_isBC_factorisation (bcx : AbelianSchemeBaseChangeExists) (c : Ctx) {B B₃ : c.B} (h : B.O ≤ B₃.O) {p : c.P} (M : c.M B p) :
    ∃ (X₃ : AbS B₃.O c.D.g) (g₃ : X₃.A ⟶ M.u.X.A) (gX : p.X.A ⟶ X₃.A), IsBC (Subring.inclusion h) M.u.X X₃ g₃ ∧
      IsBC B₃.O.subtype X₃ p.X gX ∧ gX ≫ g₃ = M.gA := by
  obtain ⟨X₃, g₃, hb⟩ := bcx _ _ (Subring.inclusion h) _ M.u.X
  have w : M.gA ≫ M.u.X.f = (p.X.f ≫ spm B₃.O.subtype) ≫ spm (Subring.inclusion h) := by
    rw [M.bc.pb.w, Category.assoc, ← specMap_comp₂₈]; rfl
  refine ⟨X₃, g₃, hb.pb.lift _ _ w, hb, ?_, hb.pb.lift_fst _ _ w⟩
  refine IsBC.cancel hb ?_ (hb.pb.lift_snd _ _ w)
  rw [hb.pb.lift_fst _ _ w]
  exact M.bc

theorem zeroCongruenceRadii_sub (dbc : ModelUniquenessDescent) (bcx : AbelianSchemeBaseChangeExists) (c : Ctx) (ν : c.Ω → ℝ) {B B₂ : c.B} {p : c.P} (M : c.M B p)
    (M₂ : c.M B₂ p) (y : c.D.V) : zeroCongruenceRadii c ν M y ⊆ zeroCongruenceRadii c ν M₂ y := by
  rintro r ⟨hr, H⟩
  refine ⟨hr, fun z₂ hz₂ => ?_⟩
  obtain ⟨B₃, hSH, h1, h2, -⟩ := (dbc c).1 B B₂ ∅
  obtain ⟨X₃, g₃, gX, hb, hbX, hg⟩ := exists_isBC_factorisation bcx c h1 M
  obtain ⟨Y₃, h₃, hY, hb₂, hbY, hh⟩ := exists_isBC_factorisation bcx c h2 M₂
  obtain ⟨φ₀, hφ₀⟩ := (dbc c).2.2.2 B₃ _ _ X₃ Y₃ p.X p.X gX hY (Hom.id p.X) hSH hbX hbY
  have hid : Hom.m (Hom.id p.X) = 𝟙 _ := rfl
  rw [hid, Category.id_comp] at hφ₀
  obtain ⟨z, hz⟩ := ZeroSectionValuation.exists_isIntegralExtensionPoint c M y
  have w : z.1 ≫ M.u.X.f = spm B₃.inc ≫ spm (Subring.inclusion h1) := by rw [z.2, ← specMap_comp₂₈, inc_comp]
  set l := hb.pb.lift z.1 (spm B₃.inc) w
  have hw2 : (l ≫ Hom.m φ₀ ≫ h₃) ≫ M₂.u.X.f = spm B₂.inc := by
    rw [Category.assoc, Category.assoc, hb₂.pb.w, ← Category.assoc (Hom.m φ₀), Hom.over φ₀, ← Category.assoc,
      hb.pb.lift_snd, ← specMap_comp₂₈, inc_comp]
  let z' : M₂.u.X.Pt (spm B₂.inc) := ⟨l ≫ Hom.m φ₀ ≫ h₃, hw2⟩
  have hl2 : spm c.𝒪.subtype ≫ l = (p.μ.η y).1 ≫ gX := by
    apply hb.pb.hom_ext
    · rw [Category.assoc, hb.pb.lift_fst, Category.assoc, hg]
      exact hz
    · rw [Category.assoc, hb.pb.lift_snd, Category.assoc, hbX.pb.w, ← Category.assoc, (p.μ.η y).2, sub_comp]
  have hz' : IsIntegralExtensionPoint c M₂ y z' := by
    show spm c.𝒪.subtype ≫ l ≫ Hom.m φ₀ ≫ h₃ = (p.μ.η y).1 ≫ M₂.gA
    rw [← Category.assoc, hl2, Category.assoc, ← Category.assoc gX, ← hφ₀, hh]
  rw [ZeroSectionValuation.integral_point_unique c B₂ p M₂ y z₂ z' hz₂ hz']
  have e1 : 𝟙 _ ≫ spm B.inc = spm B₃.inc ≫ spm (Subring.inclusion h1) := by
    rw [Category.id_comp, ← specMap_comp₂₈, inc_comp]
  have e2 : 𝟙 _ ≫ spm B₂.inc = spm B₃.inc ≫ spm (Subring.inclusion h2) := by
    rw [Category.id_comp, ← specMap_comp₂₈, inc_comp]
  have hl : spm (Ideal.Quotient.mk (Iν c ν r)) ≫ l =
      spm (Ideal.Quotient.mk (Iν c ν r)) ≫ (0 : X₃.Pt (spm B₃.inc)).1 := by
    apply hb.pb.hom_ext
    · rw [Category.assoc, Category.assoc, hb.pb.lift_fst, H z hz, FrobeniusSymmetricTensors.zero_comp_baseChange₃ hb,
        FrobeniusSymmetricTensors.zero_val M.u.X _ _ (𝟙 _) e1, Category.id_comp]
    · rw [Category.assoc, Category.assoc, hb.pb.lift_snd, (0 : X₃.Pt (spm B₃.inc)).2]
  show spm (Ideal.Quotient.mk (Iν c ν r)) ≫ l ≫ Hom.m φ₀ ≫ h₃ = _
  rw [← Category.assoc, hl, Category.assoc, ← Category.assoc _ (Hom.m φ₀), ← Hom.app_val, map_zero,
    FrobeniusSymmetricTensors.zero_comp_baseChange₃ hb₂, FrobeniusSymmetricTensors.zero_val M₂.u.X _ _ (𝟙 _) e2, Category.id_comp]

theorem torsionValuationModelIndep_of (dbc : ModelUniquenessDescent) (bcx : AbelianSchemeBaseChangeExists) : TorsionValuationModelIndep := by
  intro c ν B B₂ p M M₂ y hν
  show sSup (zeroCongruenceRadii c ν M y) = sSup (zeroCongruenceRadii c ν M₂ y)
  rw [Set.Subset.antisymm (zeroCongruenceRadii_sub dbc bcx c ν M M₂ y) (zeroCongruenceRadii_sub dbc bcx c ν M₂ M y)]
end IwahoriModel.IwahoriLevelModel₂.TorsionValuationIsogeny
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.TorsionValuationIsogeny
open UnitaryShimuraModels

theorem famValA_of_isogOf_factor_bcEx (zp : ZeroSectionValuationPos) (dbc : ModelUniquenessDescent) (isog : IsogOf) (fac : Factor) (bcx : AbelianSchemeBaseChangeExists) : FamValA :=
  famValA_of (torsionValuationMonoOfRel_of zp (torsionValuationModelIndep_of dbc bcx) arithZ_holds dbc isog fac)
end IwahoriModel.IwahoriLevelModel₂.TorsionValuationIsogeny
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.ModelExistenceWithDegree
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels Crystallinity Crystallinity.ShimuraVarietyDatum UnitaryShimuraModels.Done

theorem hyDone : PointsWithModels.Hy := ⟨⟨moduliObjectBaseChange_holds, shEx, levelStructureCalculus_holds₂, entry, relCalc, modelUniquenessDescent_holds, specL_holds, clos_holds⟩, redCalc, wSpec,
  igCalc, igRed, liftUniq, liftEx, locAlg_holds⟩

theorem modelExistsWithDegreeData_of (nu : NuEx) (mf : ModelExistsWithFamily) (fv : FamVal) (ft : FamilyFrameDeterminants) (fm : FamMat) (fw : FamMatW) :
    ModelExistsWithDegreeData := by
  intro c T L w l ψ i S loc spl hpj hi
  have hp := proper_of hpj
  have X : ∀ v, Cx l v := fun v => (nonempty_of_existsLocalSetting hi S hp existsLocalSetting_holds v).some
  obtain ⟨-, -, hN, -, -⟩ := (pelDatumDictionary_holds₂ c.k c.E₀ c.B c.C c.I.φ c.D c.b c.base).2.2.2.2 w l ψ loc spl
  obtain ⟨M, hM⟩ := mf c T L w l ψ i hi S hp X hyDone hN loc spl hpj
  obtain ⟨ν, hν⟩ := nu c.k w
  have hv := fv c T L w l ψ i hi S hp X hyDone hN M loc spl hpj hM ν hν
  obtain ⟨Θ⟩ := ft c T L w l ψ i hi S hp X hyDone hN M loc spl hpj hM ν hν hv
  exact ⟨M, ⟨Θ.deg hν hv⟩, fm c T L w l ψ i hi S hp X hyDone hN M loc spl hpj hM,
    fw c T L w l ψ i hi S hp X hyDone hN M loc spl hpj hM⟩

theorem modelExistsWithDegreeData_of' (nu : NuEx) (zp : ZeroSectionValuationPos) (va : FamValA) (ft : FamilyFrameDeterminants) (fm : FamMat)
    (fw : FamMatW) : ModelExistsWithDegreeData :=
  modelExistsWithDegreeData_of nu ModelFamilyExistence.modelExistsWithFamily_holds (FamilyZeroSectionValuation.famVal_of FamilyZeroSectionValuation.famValZ_holds (FamilyZeroSectionValuation.familyValuation_pos_of_zeroSection zp) va) ft fm fw
end IwahoriModel.IwahoriLevelModel₂.ModelExistenceWithDegree
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel
namespace IwahoriLevelModel₂
open UnitarySimilitudeShimura UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels Crystallinity Crystallinity.ShimuraVarietyDatum

theorem levJ_of_tor (ts : TorSec) (hi' : IsogenyReduction) (rc : RelCalc) (f0 : IsogenyDeterminedByVisibleKernel) : IgusaReductionAtPrincipalLevel := by
  intro c T L w l ψ i hi S hp X H hN M hloc hspl hpj hff Z m J v q q' hJ hq hq' hrd
  obtain ⟨θ, hθ⟩ := ts c T L w l ψ i hi S hp X H hN M hloc hspl hpj hff Z m J v q q' hJ hrd
  obtain ⟨ϖ, hϖ⟩ := IwahoriLevelReduction.exV (k := c.k) (w := w) m
  have gq := (hff.Ig v q q).1 hq
  have gq' := (hff.Ig v q' q').1 hq'
  have fixJ : ∀ y, (i.Pts y ∨ y = l.ι (ϖ⁻¹ • (1 : Matrix (Fin c.D.N) (Fin c.D.N) (Kw w)))) →
      ∀ δ : c.D.G, c.b.eG δ ∈ J → δ • y - y ∈ c.D.Λ := by
    intro y hy δ hδ
    rw [← SetLike.mem_coe, hJ] at hδ
    rcases hy with (⟨j, rfl⟩ | ⟨r, rfl⟩) | rfl
    · exact (mem_K.1 hδ.1).2.1 j
    · exact (mem_K.1 hδ.1).2.2 r
    · rw [l.smul_embedding_eq_localMatrix_mul, ← map_sub, l.ι_mem, Matrix.mul_smul, Matrix.mul_one, ← smul_sub]
      intro r s
      have e := hδ.2 r s
      rw [← hloc.1 δ] at e
      rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hϖ]
      calc (WithZero.exp (-(m : ℤ)))⁻¹ * Valued.v ((l.cw δ - 1) r s)
          ≤ (WithZero.exp (-(m : ℤ)))⁻¹ * WithZero.exp (-(m : ℤ)) := mul_le_mul' le_rfl e
        _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
  obtain ⟨a, ha, hP, hL, hI⟩ := IwahoriLevelReduction.igusa_reduction_torsion_matching H.ws hi' rc f0 i hi _ _ θ gq.1 gq'.1 m ϖ hϖ
    ⟨hθ.1, fun y hy => hθ.2 y (fixJ y hy)⟩
  refine ⟨c.b.eG a, mem_K.2 ha, fun r hr => ?_, fun r s hr _ => ?_, ?_⟩
  · rw [← hloc.1]; exact hP r hr
  · rw [← hloc.1]; exact hL r s hr
  · exact (hff.Ig v _ _).2 ⟨(Cx.fam (X v) hi S hp L H hN).std_act H gq.1 hP, gq'.1,
      hI _ _ _ ((Cx.fam (X v) hi S hp L H hN).rel' q a)⟩
end IwahoriLevelModel₂
end IwahoriModel
end
end
