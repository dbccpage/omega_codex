import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.TorsionPointValuations
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.PointsBaseChange
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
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
open UnitarySimilitudeShimura

def FrobAdj : Prop := AllFam fun c T L w l ψ i hi S hp X H hN M =>
  ∀ (Z : ITower M) (m a : ℕ) (J : Subgroup (UnitarySimilitudeGroupType c.B c.C)) (v : Over c.k w) (p : T.Pt) (d e b : UnitarySimilitudeGroupType c.B c.C)
    (σ : primeResidueField v.P →+* primeResidueField v.P), (J : Set (UnitarySimilitudeGroupType c.B c.C)) = PrincipalLevelAt (c.b.K i) ψ m → M.Ig v p p →
    (∀ x, σ x = x ^ Nat.card (𝓞 c.k ⧸ w.asIdeal) ^ a) → AtW w d →
    (∀ i j, i ≠ j → cw ψ d i j = 0) → (∀ i, i ≠ 0 → cw ψ d i i = 1) → Valued.v (cw ψ d 0 0) = WithZero.exp (a : ℤ) →
    IsOppositeCentral c.E₀ w (((qw w : ℚ) ^ a)⁻¹) e → b ∈ c.b.K i →
    Z.rd J v (T.act (T.act p (d * e)) b) = spectrumMap₂ σ ≫ Z.rd J v p →
    ∃ b' ∈ c.b.K i, InP ψ b' ∧ IsOneModOnQuotient ψ m b' ∧ Z.rd J v (T.act (T.act p (d * e)) b') = Z.rd J v (T.act (T.act p (d * e)) b)

theorem integralMatrix_localComponent_of_mem_level {c : UnitaryShimuraModels.UnitaryAlgebraSetting} {w : Pl c.k} {l : UnitaryShimuraModels.Loc c.D w} {ψ : Spl c.B c.D.N w} (hloc : c.b.IsLoc l ψ) (i : UnitaryShimuraModels.Lev c.D) :
    ∀ δ ∈ c.b.K i, UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (cw ψ δ) := by
  intro g hg
  obtain ⟨δ, hδ, rfl⟩ := Subgroup.mem_map.1 hg
  have h1 : l.ι 1 ∈ c.D.Λ := (l.ι_mem 1).2 fun r s => by
    by_cases h : r = s <;> simp [Matrix.one_apply, h]
  have h2 := (hδ.1 (l.ι 1)).2 h1
  rw [l.smul_embedding_eq_localMatrix_mul, Matrix.mul_one, l.ι_mem] at h2
  show UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (UnitarySimilitudeShimura.cw ψ (c.b.eG δ))
  rw [← hloc.1 δ]
  exact h2

theorem frobeniusAtPrincipalLevel_of_cosetAdjustment (fa : FrobAdj) : FrobeniusAtPrincipalLevel := by
  intro c T L w l ψ i hi S hp X H hN M hloc hspl hpj hff Z m a J v p d e σ hJ hIp hσ hAt hd1 hd2 hd3 hcz
  obtain ⟨b, hb, h⟩ := IwahoriLevelReduction.igusa_frobenius_twist_reduction_eq_up_to_level (UnitaryShimuraModels.PointsWithModels.smK L i) (integralMatrix_localComponent_of_mem_level hloc i) Z hJ hIp hσ hAt hd1 hd2 hd3 hcz
  obtain ⟨b', hb', hP, hL, h'⟩ :=
    fa c T L w l ψ i hi S hp X H hN M hloc hspl hpj hff Z m a J v p d e b σ hJ hIp hσ hAt hd1 hd2 hd3 hcz hb h
  exact ⟨b', hb', hP, hL, h'.trans h⟩
end IwahoriLevelModel₂
end IwahoriModel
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

def IgusaReductionCongruence : Prop := AllFam fun c T L w l ψ i hi S hp X H hN M =>
  ∀ (Z : ITower M) (m : ℕ) (J : Subgroup (UnitarySimilitudeGroupType c.B c.C)) (v : Over c.k w) (q q' : T.Pt) (a : UnitarySimilitudeGroupType c.B c.C),
    (J : Set (UnitarySimilitudeGroupType c.B c.C)) = PrincipalLevelAt (c.b.K i) ψ m → M.Ig v q q → M.Ig v q' q' → Z.rd J v q = Z.rd J v q' →
    a ∈ c.b.K i → InP ψ a → M.Ig v (T.act q a) q' → IsOneModOnQuotient ψ m a

theorem igusaReductionAtPrincipalLevel_of_congruence (lw : IgusaReductionCongruence) : IgusaReductionAtPrincipalLevel := by
  intro c T L w l ψ i hi S hp X H hN M hloc hspl hpj hff Z m J v q q' hJ hq hq' hrd
  have hT : T.sm (c.b.K i) := UnitaryShimuraModels.PointsWithModels.smK L i
  have hLv : IsOpenCompactConjugateInto (c.b.K i) J := IwahoriLevelReduction.lv_of_eq_principalLevel hT hJ
  have hJK : ∀ a ∈ J, a ∈ c.b.K i := fun a ha => by
    rw [← SetLike.mem_coe, hJ] at ha; exact ha.1
  have hred := IwahoriLevelReduction.red_eq_of_reduction_eq_at_level hT hLv hJK Z v q q' hrd
  obtain ⟨a, haK, haP, hIg⟩ := (M.ig_red v q q' hq hq').1 hred
  exact ⟨a, haK, haP, lw c T L w l ψ i hi S hp X H hN M hloc hspl hpj hff Z m J v q q' a hJ hq hq' hrd haK haP hIg, hIg⟩
end IwahoriLevelModel₂
end IwahoriModel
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

def TorSec : Prop := AllFam fun c T L w l ψ i hi S hp X H hN M =>
  ∀ (Z : ITower M) (m : ℕ) (J : Subgroup (UnitarySimilitudeGroupType c.B c.C)) (v : Over c.k w) (q q' : T.Pt),
    (J : Set (UnitarySimilitudeGroupType c.B c.C)) = PrincipalLevelAt (c.b.K i) ψ m → Z.rd J v q = Z.rd J v q' →
    ∃ θ, IntegralPointModel.Match ((Cx.fam (X v) hi S hp L H hN).M q) ((Cx.fam (X v) hi S hp L H hN).M q')
      (fun y => ∀ δ : c.D.G, c.b.eG δ ∈ J → δ • y - y ∈ c.D.Λ) θ
end IwahoriLevelModel₂

namespace IwahoriLevelReduction
open UnitarySimilitudeShimura UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels UnitaryShimuraModels.IgusaReduction Cl IntegralPointsContraction Lvc LocalAnnihilatorLattice

theorem igusa_reduction_torsion_matching (ws : SpecialisationMapProperties) (hi : IsogenyReduction) (rc : RelCalc) (f0 : IsogenyDeterminedByVisibleKernel) {c : Ctx} (i : Lev c.D) (gd : c.l.Good i)
    {B B' : c.B} {p p' : c.P} (M : c.M B p) (M' : c.M B' p') (θ : Hom M.v.X M'.v.X) (h : M.Std c.l)
    (h' : M'.Std c.l) (m : ℕ) (ϖ : Kw c.w) (hϖ : Valued.v ϖ = WithZero.exp (-(m : ℤ)))
    (hM : M.Match M' (fun y => i.Pts y ∨ y = c.l.ι (ϖ⁻¹ • (1 : Matrix (Fin c.D.N) (Fin c.D.N) (Kw c.w)))) θ) :
    ∃ a ∈ i.K, c.l.InP a ∧ (∀ r s, r ≠ 0 → Valued.v ((c.l.cw a - 1) r s) ≤ WithZero.exp (-(m : ℤ))) ∧
      ∀ (B'' : c.B) (q : c.P) (N : c.M B'' q), Rel a p q → N.IsSameIgusaPoint c.l M' := by
  obtain ⟨hθ, hm⟩ := hM
  have := hθ.1
  obtain ⟨a, h1, h2⟩ := exG M M' ws θ hθ h h'
  have fx : ∀ y, i.Pts y → a • y - y ∈ c.D.Λ := fun y hy => by
    have he := pts_et c.l gd hy
    refine (spD M ws h).et (et_sub c.l (et_act c.l h1 he) he) (app_inj θ _ ?_)
    rw [map_sub, map_sub, h2 y (visible_of_etale c.l he), hm y (.inl hy), sub_self, map_zero]
  refine ⟨a, ⟨h1, fun j => fx _ (.inl ⟨j, rfl⟩), fun r => fx _ (.inr ⟨r, rfl⟩)⟩,
    fun j hj => zero_of_all c.l fun x => ?_, fun r s hr => ?_, fun B'' q N hr => ?_⟩
  · have := h2 _ (visible_local_embedding c.l (Matrix.single 0 0 x))
    rw [((spD M' ws h').low _).2 fun i j hi => by simp [hi.symm], c.l.smul_embedding_eq_localMatrix_mul,
      map_eq_zero_iff _ (app_inj θ _), (spD M ws h).low] at this
    simpa using this j 0 hj
  · have e := h2 _ (visible_local_embedding c.l (ϖ⁻¹ • (1 : Matrix (Fin c.D.N) (Fin c.D.N) (Kw c.w))))
    rw [← hm _ (.inr rfl)] at e
    have e2 := app_inj θ _ e
    rw [← sub_eq_zero, c.l.smul_embedding_eq_localMatrix_mul, ← map_sub, ← map_sub, (spD M ws h).low, ← sub_one_mul] at e2
    have := e2 r s hr
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hϖ] at this
    have hp : (0 : WithZero (Multiplicative ℤ)) < WithZero.exp (-(m : ℤ)) := WithZero.exp_pos
    calc Valued.v ((c.l.cw a - 1) r s) = WithZero.exp (-(m : ℤ)) * ((WithZero.exp (-(m : ℤ)))⁻¹ *
        Valued.v ((c.l.cw a - 1) r s)) := by rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
      _ ≤ WithZero.exp (-(m : ℤ)) * 1 := mul_le_mul' le_rfl this
      _ = _ := mul_one _
  · obtain ⟨χ, g1, g2⟩ := exists_iso_comp_level_action M N ws hi rc f0 h1 hr M'.v θ hθ
    exact ⟨χ, g1, fun y hy => (g2 y).trans (h2 y hy)⟩
end IwahoriLevelReduction
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel
namespace FrobeniusCosetAdjustment
open UnitarySimilitudeShimura UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels IwahoriModel.IwahoriLevelModel₂

theorem vle_iff {k : Fld} [NumberField k] {w : Pl k} {m : ℕ} {ϖ : Ew k w} (hϖ : Valued.v ϖ = WithZero.exp (-(m : ℤ)))
    (a : Ew k w) : Valued.v (ϖ⁻¹ * a) ≤ 1 ↔ Valued.v a ≤ WithZero.exp (-(m : ℤ)) := by
  rw [map_mul, map_inv₀, hϖ, inv_mul_le_iff₀ WithZero.exp_pos, mul_one]

def addPt {k : Fld} [NumberField k] {D : Dat k} (i : Lev D) (y : D.V) (n : ℕ) (hn : 0 < n) (hy : n • y ∈ D.Λ) :
    Lev D where
  n := i.n
  t := i.t
  r := i.r + 1
  m := i.m * n
  x := Fin.snoc i.x y
  hn := i.hn
  ht := i.ht
  hm := Nat.mul_pos i.hm hn
  hx := fun s => by
    refine Fin.lastCases ?_ (fun s => ?_) s
    · rw [Fin.snoc_last, mul_smul]; exact nsmul_mem hy _
    · rw [Fin.snoc_castSucc, mul_comm, mul_smul]; exact nsmul_mem (i.hx s) _

theorem mem_addPt {k : Fld} [NumberField k] {D : Dat k} (i : Lev D) (y : D.V) (n : ℕ) (hn : 0 < n)
    (hy : n • y ∈ D.Λ) (δ : D.G) : δ ∈ (addPt i y n hn hy).K ↔ δ ∈ i.K ∧ δ • y - y ∈ D.Λ := by
  show (_ ∧ _ ∧ ∀ s : Fin (i.r + 1), δ • Fin.snoc i.x y s - Fin.snoc i.x y s ∈ D.Λ) ↔ (_ ∧ _ ∧ _) ∧ _
  rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  tauto

theorem principal_level_is_moduli_level {c : UnitaryAlgebraSetting} {w : Pl c.k} {l : Loc c.D w} {ψ : Spl c.B c.D.N w} (hloc : c.b.IsLoc l ψ) (i : Lev c.D)
    (m : ℕ) {J : Subgroup (UnitarySimilitudeGroupType c.B c.C)} (hJ : (J : Set (UnitarySimilitudeGroupType c.B c.C)) = PrincipalLevelAt (c.b.K i) ψ m) :
    ∃ i' : Lev c.D, J = c.b.K i' := by
  obtain ⟨ϖ, hϖ⟩ := IwahoriLevelReduction.exV (k := c.k) (w := w) m
  let y0 : c.D.V := l.ι (ϖ⁻¹ • (1 : Matrix (Fin c.D.N) (Fin c.D.N) (Kw w)))
  obtain ⟨n, hn, hy⟩ := c.D.tors y0
  refine ⟨addPt i y0 n hn hy, ?_⟩
  ext g
  obtain ⟨δ, rfl⟩ := c.b.eG.surjective g
  rw [← SetLike.mem_coe, hJ]
  have h1 : c.b.eG δ ∈ c.b.K (addPt i y0 n hn hy) ↔ δ ∈ (addPt i y0 n hn hy).K :=
    Subgroup.mem_map_iff_mem (f := c.b.eG.toMonoidHom) c.b.eG.injective
  have hK : c.b.eG δ ∈ c.b.K i ↔ δ ∈ i.K := Subgroup.mem_map_iff_mem (f := c.b.eG.toMonoidHom) c.b.eG.injective
  have e : l.cw δ * (ϖ⁻¹ • (1 : Matrix (Fin c.D.N) (Fin c.D.N) (Kw w))) - ϖ⁻¹ • 1 = ϖ⁻¹ • (l.cw δ - 1) := by
    rw [Matrix.mul_smul, Matrix.mul_one, smul_sub]
  refine Iff.trans ?_ h1.symm
  rw [mem_addPt]
  refine and_congr hK ?_
  show (∀ r s, Valued.v ((cw ψ (c.b.eG δ) - 1) r s) ≤ _) ↔ _
  rw [l.smul_embedding_eq_localMatrix_mul, ← map_sub, l.ι_mem, e, ← hloc.1 δ]
  exact forall_congr' fun r => forall_congr' fun s => by
    rw [Matrix.smul_apply, smul_eq_mul]; exact (vle_iff hϖ _).symm

theorem small_level_of_eq_principalLevel {c : UnitaryAlgebraSetting} {T : UnitarySimilitudeShimura.Tower c.C c.I} (L : ShimuraTowerIdentification₂ c T) {w : Pl c.k} {l : Loc c.D w} {ψ : Spl c.B c.D.N w}
    (hloc : c.b.IsLoc l ψ) (i : Lev c.D) (m : ℕ) {J : Subgroup (UnitarySimilitudeGroupType c.B c.C)}
    (hJ : (J : Set (UnitarySimilitudeGroupType c.B c.C)) = PrincipalLevelAt (c.b.K i) ψ m) : T.sm J := by
  obtain ⟨i', rfl⟩ := principal_level_is_moduli_level hloc i m hJ
  exact UnitaryShimuraModels.PointsWithModels.smK L i'
end FrobeniusCosetAdjustment
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel
namespace FrobeniusCosetAdjustment
open UnitarySimilitudeShimura UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels Crystallinity Crystallinity.ShimuraVarietyDatum IwahoriModel.IwahoriLevelModel₂

theorem matchK {c : UnitaryAlgebraSetting} {T : UnitarySimilitudeShimura.Tower c.C c.I} {L : ShimuraTowerIdentification₂ c T} {w : Pl c.k} {l : Loc c.D w} {ψ : Spl c.B c.D.N w}
    {i : Lev c.D} {hi : l.Good i} {S : Sh i (sW w)} {hp : IsProper S.f} {X : ∀ v, Cx l v} {H : PointsWithModels.Hy} {hN : HNd l}
    {M : UnitarySimilitudeShimura.Model T c.E₀ (c.b.K i) ψ} (hff : FromFam L hi S hp X H hN M) (Z : ITower M) (m : ℕ)
    (J : Subgroup (UnitarySimilitudeGroupType c.B c.C)) (v : Over c.k w) (q q' : T.Pt) (hJ : (J : Set (UnitarySimilitudeGroupType c.B c.C)) = PrincipalLevelAt (c.b.K i) ψ m)
    (hrd : Z.rd J v q = Z.rd J v q') :
    ∃ θ, IntegralPointModel.Match ((Cx.fam (X v) hi S hp L H hN).M q) ((Cx.fam (X v) hi S hp L H hN).M q') i.Pts θ := by
  have hT : T.sm (c.b.K i) := UnitaryShimuraModels.PointsWithModels.smK L i
  have hLv : IsOpenCompactConjugateInto (c.b.K i) J := IwahoriLevelReduction.lv_of_eq_principalLevel hT hJ
  have hJK : ∀ a ∈ J, a ∈ c.b.K i := fun a ha => by
    rw [← SetLike.mem_coe, hJ] at ha; exact ha.1
  have hred := IwahoriLevelReduction.red_eq_of_reduction_eq_at_level hT hLv hJK Z v q q' hrd
  obtain ⟨e, -, -, he⟩ := hff.iso
  have hc : Cx.red (X v) hi S hp L H hN q = Cx.red (X v) hi S hp L H hN q' :=
    Subtype.ext (by rw [← he, ← he, hred])
  have hz := (Cx.red_iff (X v) hi S hp L H hN q q').1 hc
  exact ((H.rc _ ((X v).primeProjectiveModelSetting hi S hp)).2.2.2.2.2.1 _ _ _ _ _ _ _ _
    ((Cx.fam (X v) hi S hp L H hN).hz q) ((Cx.fam (X v) hi S hp L H hN).hz q')).1 hz
end FrobeniusCosetAdjustment
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel
namespace FrobeniusCosetAdjustment
open UnitaryShimuraModels UnitaryShimuraModels.AbS Cl IntegralPointsContraction Lvc LocalAnnihilatorLattice IgusaReduction

theorem exists_specialization_eq_of_torsion (ws : SpecialisationMapProperties) {c : Ctx} {i : Lev c.D} (gd : c.l.Good i) {B : c.B} {p : c.P} (M : c.M B p)
    (x : M.v.X.P c.κ) (hx : i.n • x = 0) : ∃ z, i.n • z ∈ c.D.Λ ∧ M.sp z = x := by
  have n0 : 0 < i.n := by have := i.hn; omega
  obtain ⟨y, -, hy⟩ := (ws c B p M).2.2.1 x ⟨_, n0, hx⟩ ⟨i.n, 0, gd.1, by rw [hx]; exact map_zero _⟩
  obtain ⟨N, hN, hNy⟩ := c.D.tors y
  obtain ⟨a, N', hN', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' c.l.p c.l.prime.one_lt.ne'
  have hcop : IsCoprime (i.n : ℤ) ((c.l.p ^ a : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_right _ ((Nat.coprime_comm).1
      ((Nat.Prime.coprime_iff_not_dvd c.l.prime).2 gd.1)))
  obtain ⟨u, v, huv⟩ := hcop
  set z : c.D.V := v • (c.l.p ^ a) • y with hz
  have hEt : c.l.Et z := ⟨(N' : c.D.Z), LocalAnnihilatorLattice.etaleCentral_natCast c.l hN', by
    have e : ((N' : c.D.Z) : c.D.O) = (N' : c.D.O) := by norm_cast
    rw [e, Nat.cast_smul_eq_nsmul, hz, smul_comm, ← mul_smul, mul_comm]
    exact zsmul_mem hNy _⟩
  have hsp : M.sp z = x := by
    rw [hz, map_zsmul, map_nsmul, hy, ← natCast_zsmul, ← mul_smul]
    have : v * ((c.l.p ^ a : ℕ) : ℤ) = 1 - u * i.n := by linarith
    rw [this, sub_smul, one_smul, mul_smul, natCast_zsmul, hx, smul_zero, sub_zero]
  refine ⟨z, ?_, hsp⟩
  have h0 := ((ws c B p M).2.2.2.1 (i.n • z) 0 (IgusaPoints.et_nsmul c.l _ hEt)).1 (by
    rw [map_zero, add_zero, map_nsmul, hsp, hx])
  exact h0.1

theorem agreeTor (ws : SpecialisationMapProperties) {c : Ctx} {i : Lev c.D} (gd : c.l.Good i) {B B' : c.B} {p p' : c.P} (M : c.M B p)
    (M' : c.M B' p') (θ θ' : Hom M.v.X M'.v.X) (hθ : ∀ y, i.Pts y → Hom.app θ _ (M.sp y) = M'.sp y)
    (hθ' : ∀ y, i.Pts y → Hom.app θ' _ (M.sp y) = M'.sp y) (x : M.v.X.P c.κ) (hx : i.n • x = 0) :
    Hom.app θ _ x = Hom.app θ' _ x := by
  obtain ⟨z, hz, rfl⟩ := exists_specialization_eq_of_torsion ws gd M x hx
  have n0 : 0 < i.n := by have := i.hn; omega
  obtain ⟨cf, w, hw, e⟩ := c.D.e_span i.n (i.n • z) n0 hz
  have hq : z = ∑ j, cf j • ((i.n : ℚ)⁻¹ • c.D.e j) + w := by
    have hn : (i.n : ℚ) ≠ 0 := by positivity
    have : (i.n : ℚ) • z = (i.n : ℚ) • (∑ j, cf j • ((i.n : ℚ)⁻¹ • c.D.e j) + w) := by
      rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, e, smul_add, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hn, one_smul]
    exact smul_right_injective _ hn this
  have key : ∀ φ : Hom M.v.X M'.v.X, (∀ y, i.Pts y → Hom.app φ _ (M.sp y) = M'.sp y) →
      Hom.app φ _ (M.sp z) = ∑ j, cf j • M'.sp ((i.n : ℚ)⁻¹ • c.D.e j) := fun φ hφ => by
    rw [hq, map_add, map_sum, (ws c B p M).2.1 w hw, add_zero, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, map_zsmul, hφ _ (.inl ⟨j, rfl⟩)]
  rw [key θ hθ, key θ' hθ']
theorem special_fibre_iso_unique_of_match (ws : SpecialisationMapProperties) {c : Ctx} {i : Lev c.D} (gd : c.l.Good i) {B B' : c.B} {p p' : c.P}
    (M : c.M B p) (M' : c.M B' p') (θ θ' : Hom M.v.X M'.v.X) (hθ : M.Match M' i.Pts θ) (hθ' : M.Match M' i.Pts θ') :
    θ = θ' := by
  have := hθ.1.1
  have := hθ'.1.1
  obtain ⟨θi, hθi⟩ := Lvc.exists_inv θ'
  let χ : Hom M.v.X M.v.X := Hom.comp θi θ
  have hχm : Hom.m χ = Hom.m θ ≫ inv (Hom.m θ') := by simp only [χ, Hom.comp_m, hθi]
  have : IsIso (Hom.m χ) := by rw [hχm]; infer_instance
  obtain ⟨a⟩ := nonempty_iso_of_locIso hθ.1.2.2
  obtain ⟨b⟩ := nonempty_iso_of_locIso hθ'.1.2.2
  obtain ⟨e⟩ := nonempty_iso_of_locIso M.bcv.2.2
  let E : pb (Hom.m χ) M.v.L ≅ M.v.L :=
    (Scheme.Modules.pullbackCongr hχm).app _ ≪≫ ((Scheme.Modules.pullbackComp _ _).app _).symm ≪≫
      (Scheme.Modules.pullback (Hom.m θ)).mapIso ((Scheme.Modules.pullback (inv (Hom.m θ'))).mapIso b.symm ≪≫
        (Scheme.Modules.pullbackComp _ _).app _ ≪≫
        (Scheme.Modules.pullbackCongr (IsIso.inv_hom_id (Hom.m θ'))).app _ ≪≫
        (Scheme.Modules.pullbackId _).app _) ≪≫ a
  have fix : ∀ x : M.v.X.P c.κ, i.n • x = 0 → Hom.app χ _ x = x := fun x hx => by
    have hid : Hom.comp θi θ' = Hom.id _ := Hom.ext' (by rw [Hom.comp_m, hθi, IsIso.hom_inv_id]; rfl)
    rw [Hom.comp_app, agreeTor ws gd M M' θ θ' hθ.2 hθ'.2 x hx, ← Hom.comp_app, hid, HeckeRelationCalculus.hom_app_id]
  have hχ := aut_id M.v.X (pb M.gv M.u.L) (invertible_pullback _ M.u.inv)
    (Scheme.Modules.ClosedImmersionBySections.pullback_of_isPullback _ _ M.bcv.1.pb M.va) χ
    ((Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).2
      ⟨(Scheme.Modules.pullback _).mapIso e ≪≫ E ≪≫ e.symm⟩) i.n i.hn (nat_ne gd.1) fix
  have h1 : Hom.m θ ≫ inv (Hom.m θ') = 𝟙 _ := by rw [← hχm, hχ]; rfl
  exact Hom.ext' (by rw [(IsIso.comp_inv_eq _).1 h1, Category.id_comp])
end FrobeniusCosetAdjustment
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS
open scoped Classical
noncomputable section
variable [Rank]
namespace IwahoriModel.LieDeterminantCokernel
open IwahoriModel.IwahoriLevelModel₂

theorem additiveValuation_one {c : Ctx} {ν : c.Ω → ℝ} (h : IsNormalisedRealValuation c ν) : ν 1 = 0 := by
  have := h.mul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at this
  linarith

theorem additiveValuation_unit {c : Ctx} {ν : c.Ω → ℝ} (h : IsNormalisedRealValuation c ν) (u : c.𝒪ˣ) : ν ((u : c.𝒪) : c.Ω) = 0 := by
  have hu : ((u : c.𝒪) : c.Ω) ≠ 0 := by
    intro h0; exact u.ne_zero (Subtype.ext (by simpa using h0))
  have hv : (((u⁻¹ : c.𝒪ˣ) : c.𝒪) : c.Ω) ≠ 0 := by
    intro h0; exact (u⁻¹).ne_zero (Subtype.ext (by simpa using h0))
  have h1 := (h.int _ hu).2 (u : c.𝒪).2
  have h2 := (h.int _ hv).2 ((u⁻¹ : c.𝒪ˣ) : c.𝒪).2
  have h3 := h.mul _ _ hu hv
  have h4 : ((u : c.𝒪) : c.Ω) * (((u⁻¹ : c.𝒪ˣ) : c.𝒪) : c.Ω) = 1 :=
    congrArg (fun x : c.𝒪 => (x : c.Ω)) u.mul_inv
  rw [h4, additiveValuation_one h] at h3
  linarith

theorem additiveValuation_neg {c : Ctx} {ν : c.Ω → ℝ} (h : IsNormalisedRealValuation c ν) (a : c.Ω) (ha : a ≠ 0) : ν (-a) = ν a := by
  have h1 : (((-1 : c.𝒪ˣ) : c.𝒪) : c.Ω) = -1 := by simp
  have h2 := h.mul (((-1 : c.𝒪ˣ) : c.𝒪) : c.Ω) a (by rw [h1]; exact neg_ne_zero.2 one_ne_zero) ha
  rw [additiveValuation_unit h, h1, neg_one_mul] at h2
  linarith

theorem additiveValuation_pow {c : Ctx} {ν : c.Ω → ℝ} (h : IsNormalisedRealValuation c ν) (a : c.Ω) (ha : a ≠ 0) (n : ℕ) :
    ν (a ^ n) = n * ν a := by
  induction n with
  | zero => simp [additiveValuation_one h]
  | succ n ih =>
    rw [pow_succ, h.mul _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

theorem additiveValuation_multiset_prod {c : Ctx} {ν : c.Ω → ℝ} (h : IsNormalisedRealValuation c ν) (s : Multiset c.Ω) (hs : ∀ a ∈ s, a ≠ 0) :
    ν s.prod = (s.map ν).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [additiveValuation_one h]
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ b ∈ s, b ≠ 0 := fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have hp : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 => hs' 0 h0 rfl)
    rw [Multiset.prod_cons, h.mul _ _ ha hp, ih hs', Multiset.map_cons, Multiset.sum_cons]

theorem additiveValuation_unit_mul_derivative_pow {c : Ctx} {ν : c.Ω → ℝ} (h : IsNormalisedRealValuation c ν) (pd : PolyDer) (s : Multiset c.𝒪) (u : c.𝒪ˣ) (N : ℕ)
    (h0 : (0 : c.𝒪) ∈ s) (h1 : (0 : c.𝒪) ∉ s.erase 0) :
    ν (((u : c.𝒪) : c.Ω) * ((((s.map fun a => Polynomial.X - Polynomial.C a).prod.derivative).eval 0 : c.𝒪) : c.Ω) ^ N)
      = N * ((s.erase 0).map fun a : c.𝒪 => ν a.1).sum := by
  have hc : ((((s.map fun a => Polynomial.X - Polynomial.C a).prod.derivative).eval 0 : c.𝒪) : c.Ω) =
      ((s.erase 0).map fun a : c.𝒪 => -a.1).prod := by
    rw [pd c.𝒪 s h0]
    push_cast
    simp only [Multiset.map_map]
    congr 2
    congr
    exact Subsingleton.elim _ _
  have hne : ∀ a ∈ (s.erase 0).map (fun a : c.𝒪 => -a.1), a ≠ 0 := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
    intro hz
    apply h1
    have : a = 0 := Subtype.ext (by simpa using hz)
    exact this ▸ ha
  have hp : ((s.erase 0).map fun a : c.𝒪 => -a.1).prod ≠ 0 := Multiset.prod_ne_zero (fun hz => hne 0 hz rfl)
  have hu : ((u : c.𝒪) : c.Ω) ≠ 0 := by
    intro hz; exact u.ne_zero (Subtype.ext (by simpa using hz))
  rw [hc, h.mul _ _ hu (pow_ne_zero _ hp), additiveValuation_unit h, zero_add, additiveValuation_pow h _ hp, additiveValuation_multiset_prod h _ hne, Multiset.map_map]
  congr 2
  apply Multiset.map_congr rfl
  intro a ha
  have : (a : c.Ω) ≠ 0 := fun hz => h1 ((Subtype.ext (by simpa using hz) : a = 0) ▸ ha)
  exact additiveValuation_neg h _ this

end IwahoriModel.LieDeterminantCokernel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS
open scoped Classical
noncomputable section
variable [Rank]
namespace IwahoriModel.LieDeterminantCokernel
open IwahoriModel.IwahoriLevelModel₂

def KerMono : Prop := ∀ (c : Ctx) (ν : c.Ω → ℝ) (B : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B p')
  (φ : Hom M.u.X M'.u.X) (d : M.u.X.Lie) (d' : M'.u.X.Lie) (Dv : c.D.O →+* Module.End B.O d.V)
  (Dv' : c.D.O →+* Module.End B.O d'.V) (Dφ : d.V →ₗ[B.O] d'.V)
  (e : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V))))
  (e' : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V))))
  (hmap : ∀ x ∈ LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V)),
    Dφ x ∈ LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V)))
  (F : Finset (Fin c.D.N → Kw c.w)),
  IsNormalisedRealValuation c ν → (∀ b, Lie.IsDifferentialOf d d (End.h (M.u.i b)) (Dv b)) → (∀ b, Lie.IsDifferentialOf d' d' (End.h (M'.u.i b)) (Dv' b)) →
  Lie.IsDifferentialOf d d' φ Dφ → IsOrderLinearHom M.u.i M'.u.i φ → HasQuasiInverse φ →
  (∀ y ∈ F, ∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) →
  (∀ y ∈ F, ∀ y' ∈ F, IntV (y - y') → y = y') →
  (∀ y, (∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) → ∃ y' ∈ F, IntV (y - y')) →
  ∃ (x : (Fin c.D.N → Kw c.w) → c.𝒪) (u : c.𝒪ˣ),
    (∀ y ∈ F, 0 < zv c ν M (c.l.col y) → x y ≠ 0 ∧ ν (x y : c.Ω) = zv c ν M (c.l.col y)) ∧
    (((LinearMap.toMatrix e e' (Dφ.restrict hmap)).det : B.O) : c.Ω) = ((u : c.𝒪) : c.Ω) *
      (((((0 ::ₘ (F.filter fun y => 0 < zv c ν M (c.l.col y)).val.map x).map
        fun a => Polynomial.X - Polynomial.C a).prod.derivative).eval 0 : c.𝒪) : c.Ω) ^ c.D.N

theorem zv_valuation_nonneg (c : Ctx) (ν : c.Ω → ℝ) {B : c.B} {p : c.P} (M : c.M B p) (y : c.D.V) : 0 ≤ zv c ν M y :=
  Real.sSup_nonneg fun _ hr => hr.1

end IwahoriModel.LieDeterminantCokernel
end
end
