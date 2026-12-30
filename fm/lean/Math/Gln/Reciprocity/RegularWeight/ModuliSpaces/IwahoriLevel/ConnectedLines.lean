import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.FrobeniusCosetAdjustment
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.IntegralEchelonForm
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriLevel.TorsionSections
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.ForgetfulMapEtale
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.LiftExistence
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.DrinfeldHomomorphism
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriLevel.TwistedReductionFrobenius
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyKernels.KernelSpecialisation
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel
namespace IwahoriLevelReduction
open UnitarySimilitudeShimura UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels UnitaryShimuraModels.IgusaReduction Cl IntegralPointsContraction Lvc LocalAnnihilatorLattice

theorem et_zero {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w) : l.Et 0 :=
  ⟨1, ⟨by rw [map_one]; exact fun h => w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), 1, 0, 0, by simp⟩,
    by rw [smul_zero]; exact zero_mem _⟩

theorem exLevK (la : LocAlg) {k : Type} [Field k] [NumberField k] {D : Dat k} [NeZero D.N] {w : FinitePlace₂ k} (l : Loc D w)
    {i : Lev D} (gd : l.Good i) {Y Y' : Matrix (Fin D.N) (Fin D.N) (Kw w)} (h1 : Y * Y' = 1) (h2 : Y' * Y = 1)
    (hY : UnitaryShimuraModels.IsIntegralMatrix₅ Y) (hY' : UnitaryShimuraModels.IsIntegralMatrix₅ Y') : ∃ g ∈ i.K, l.cw g = Y := by
  obtain ⟨g, e1, e2, e3⟩ := l.sec ⟨Y, Y', h1, h2⟩ 0
  have e1 : l.cw g = Y := e1
  have hinv : l.cw g⁻¹ = Y' := by
    have e : l.cw g⁻¹ * l.cw g = 1 := by rw [← map_mul]; simp
    calc l.cw g⁻¹ = l.cw g⁻¹ * (l.cw g * Y') := by rw [e1, h1, mul_one]
      _ = _ := by rw [← mul_assoc, e, one_mul]
  have sim : D.Sim g 1 := by simpa using e2
  have hL := (la _ D w l).2.2.2.2.1 g sim e3 (e1 ▸ hY) (hinv ▸ hY')
  have h8 := (la _ D w l).2.2.2.2.2.2.2.1 g 1 e3 (fun y hy => by simpa using (hL y).2 hy)
  exact ⟨g, ⟨hL, fun j => by simpa using h8 _ (pts_et l gd (Or.inl ⟨j, rfl⟩)),
    fun s => by simpa using h8 _ (pts_et l gd (Or.inr ⟨s, rfl⟩))⟩, e1⟩
end IwahoriLevelReduction
namespace IwahoriLevelModel₂
open UnitarySimilitudeShimura UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels Crystallinity Crystallinity.ShimuraVarietyDatum

theorem famMatW_of (ts : TorSec) : FamMatW := by
  intro c T L w l ψ i hi S hp X H hN M hloc hspl hpj hff Z m J v p p' hJ hrd
  obtain ⟨θ, hθ⟩ := ts c T L w l ψ i hi S hp X H hN M hloc hspl hpj hff Z m J v p p' hJ hrd
  have key : ∀ q, ∀ y : Fin c.D.N → Kw w, ((Cx.fam (X v) hi S hp L H hN).M q).sp (l.col y) = 0 ↔
      ∃ a ∈ (Cx.fam (X v) hi S hp L H hN).W q, ∃ z, UnitaryShimuraModels.IntV z ∧ y = a + z := by
    intro q y
    have := (H.ws _ _ _ ((Cx.fam (X v) hi S hp L H hN).M q)).2.2.2.1 0
      (Matrix.of fun i j => if j = 0 then y i else 0) (IwahoriLevelReduction.et_zero l)
    rw [zero_add] at this
    refine this.trans ⟨fun h => ?_, fun h => ⟨zero_mem _, fun j => ?_⟩⟩
    · obtain ⟨a, ha, z, hz, e⟩ := h.2 0
      exact ⟨a, ha, z, hz, by simpa using e⟩
    · by_cases hj : j = 0
      · subst hj; exact h
      · exact ⟨0, zero_mem _, 0, fun _ => by simp, by ext i; simp [hj]⟩
  have fixJ : ∀ y : Fin c.D.N → Kw w, (∀ i, Valued.v (y i) ≤ WithZero.exp (m : ℤ)) →
      ∀ δ : c.D.G, c.b.eG δ ∈ J → δ • l.col y - l.col y ∈ c.D.Λ := by
    intro y hy δ hδ
    rw [← SetLike.mem_coe, hJ] at hδ
    rw [Loc.col, l.smul_embedding_eq_localMatrix_mul, ← map_sub, l.ι_mem]
    rw [show ∀ A B : Matrix (Fin c.D.N) (Fin c.D.N) (Kw w), A * B - B = (A - 1) * B from
      fun A B => by rw [Matrix.sub_mul, Matrix.one_mul]]
    intro r s
    rw [Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun t _ => ?_
    rw [map_mul]
    have e := hδ.2 r t
    rw [← hloc.1 δ] at e
    by_cases hs : s = 0
    · simp only [Matrix.of_apply, hs, if_true]
      calc Valued.v ((l.cw δ - 1) r t) * Valued.v (y t) ≤ WithZero.exp (-(m : ℤ)) * WithZero.exp (m : ℤ) := by
            exact mul_le_mul' e (hy t)
        _ = 1 := by rw [← WithZero.exp_add]; simp
    · simp [hs]
  have hiso := hθ.1.1
  have eqv : ∀ y : Fin c.D.N → Kw w, (∀ i, Valued.v (y i) ≤ WithZero.exp (m : ℤ)) →
      ((∃ a ∈ (Cx.fam (X v) hi S hp L H hN).W p, ∃ z, UnitaryShimuraModels.IntV z ∧ y = a + z) ↔
        ∃ a ∈ (Cx.fam (X v) hi S hp L H hN).W p', ∃ z, UnitaryShimuraModels.IntV z ∧ y = a + z) := by
    intro y hy
    refine (key p y).symm.trans (Iff.trans ⟨fun h => ?_, fun h => UnitaryShimuraModels.Lvc.app_inj θ _ ?_⟩ (key p' y))
    · rw [← hθ.2 _ (fixJ y hy), h, map_zero]
    · rw [hθ.2 _ (fixJ y hy), h, map_zero]
  have hr : Module.finrank (Kw w) ((Cx.fam (X v) hi S hp L H hN).W p) =
      Module.finrank (Kw w) ((Cx.fam (X v) hi S hp L H hN).W p') := by
    have c1 : Nat.card {x : ((Cx.fam (X v) hi S hp L H hN).M p).v.X.P ((X v).ctx hi).κ // Loc.Tor l ((Cx.fam (X v) hi S hp L H hN).M p).v.i 1 x} =
        UnitaryShimuraModels.qw w ^ (c.D.N * (c.D.N - Module.finrank (Kw w) ((Cx.fam (X v) hi S hp L H hN).W p))) := (H.ws _ _ _ ((Cx.fam (X v) hi S hp L H hN).M p)).2.2.2.2.2
    have c2 : Nat.card {x : ((Cx.fam (X v) hi S hp L H hN).M p').v.X.P ((X v).ctx hi).κ // Loc.Tor l ((Cx.fam (X v) hi S hp L H hN).M p').v.i 1 x} =
        UnitaryShimuraModels.qw w ^ (c.D.N * (c.D.N - Module.finrank (Kw w) ((Cx.fam (X v) hi S hp L H hN).W p'))) := (H.ws _ _ _ ((Cx.fam (X v) hi S hp L H hN).M p')).2.2.2.2.2
    have tor : ∀ x : ((Cx.fam (X v) hi S hp L H hN).M p).v.X.P ((X v).ctx hi).κ, Loc.Tor l ((Cx.fam (X v) hi S hp L H hN).M p).v.i 1 x ↔
        Loc.Tor l ((Cx.fam (X v) hi S hp L H hN).M p').v.i 1 (Hom.app θ _ x) := fun x =>
      ⟨fun h => ⟨by rw [← UnitaryShimuraModels.Lvc.app_orderActionOnPoints hθ.1.2.1, h.1, map_zero], by rw [← map_nsmul, h.2, map_zero]⟩,
        fun h => ⟨UnitaryShimuraModels.Lvc.app_inj θ _ (by rw [UnitaryShimuraModels.Lvc.app_orderActionOnPoints hθ.1.2.1, h.1, map_zero]),
          UnitaryShimuraModels.Lvc.app_inj θ _ (by rw [map_nsmul, h.2, map_zero])⟩⟩
    have ce : Nat.card {x : ((Cx.fam (X v) hi S hp L H hN).M p).v.X.P ((X v).ctx hi).κ // Loc.Tor l ((Cx.fam (X v) hi S hp L H hN).M p).v.i 1 x} =
        Nat.card {x : ((Cx.fam (X v) hi S hp L H hN).M p').v.X.P ((X v).ctx hi).κ // Loc.Tor l ((Cx.fam (X v) hi S hp L H hN).M p').v.i 1 x} :=
      Nat.card_congr ((Equiv.ofBijective _ ⟨UnitaryShimuraModels.Lvc.app_inj θ _, UnitaryShimuraModels.Lvc.app_surj θ _⟩).subtypeEquiv fun x => tor x)
    rw [ce, c2] at c1
    have := Nat.pow_right_injective (two_le_residueCard₅ w) c1
    have h1 : Module.finrank (UnitaryShimuraModels.Kw w) ((Cx.fam (X v) hi S hp L H hN).W p) ≤ c.D.N := (Cx.fam (X v) hi S hp L H hN).W_le H p
    have h2 : Module.finrank (UnitaryShimuraModels.Kw w) ((Cx.fam (X v) hi S hp L H hN).W p') ≤ c.D.N := (Cx.fam (X v) hi S hp L H hN).W_le H p'
    have h0 : 0 < c.D.N := Nat.pos_of_ne_zero (NeZero.ne _)
    have := Nat.eq_of_mul_eq_mul_left h0 this
    omega
  obtain ⟨Y, Y', h1, h2, hY, hY', hY1, hW⟩ := IwahoriLevelReduction.exLine m _ _ hr eqv
  obtain ⟨δ, hδ, hc⟩ := IwahoriLevelReduction.exLevK H.la l hi h1 h2 hY hY'
  refine ⟨c.b.eG δ, ?_, ?_⟩
  · rw [← SetLike.mem_coe, hJ]
    exact ⟨mem_K.2 hδ, fun r s => by rw [← hloc.1 δ, hc]; exact hY1 r s⟩
  · rw [hff.W, hff.W]
    have := (Cx.fam (X v) hi S hp L H hN).W_act H p δ
    rw [hc] at this
    exact hW.trans this.symm
end IwahoriLevelModel₂
end IwahoriModel
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain IsLocalRing
open scoped Classical
noncomputable section
namespace ReciprocityAssembly
namespace PolarizedBaseChange
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Md UnitaryShimuraModels.ReductionValuativeLifting IwahoriModel.IwahoriLevelModel₂

section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {j : Lev D} {A E : Type} [CommRing A] [CommRing E]
theorem polarized_baseChange_of_baseChange {φ : A →+* E} {u : NaiveModuliObject₂ j A} {v : NaiveModuliObject₂ j E} {g : v.X.A ⟶ u.X.A} (h : u.IsNaiveObjectBaseChange₂ φ v g) {t : ℕ}
    (hu : KEq u.X u.u.pol t) (hv : KEq v.X v.u.pol t) : (forgetLevelObject u hu).IsPolarisedObjectBaseChange φ (forgetLevelObject v hv) g :=
  ⟨h.1, h.2.1, lIso_of_nonempty_iso h.2.2.1⟩

theorem kernelEq_of_baseChange (ob : ModuliObjectBaseChange) {φ : A →+* E} {u : NaiveModuliObject₂ j A} {v : NaiveModuliObject₂ j E} {g : v.X.A ⟶ u.X.A} (h : u.IsNaiveObjectBaseChange₂ φ v g)
    {t : ℕ} (hu : KEq u.X u.u.pol t) : KEq v.X v.u.pol t :=
  ((ob k D A E φ).2.2 u.X v.X g u.ι v.ι h.1 h.2.1).2 _ _ t u.u.pol_isInvertible v.u.pol_isInvertible
    (lIso_of_nonempty_iso h.2.2.1) hu

theorem baseChange_comp_of_isIsoBy₂ {t : ℕ} {φ : A →+* E} {u : PObj D t A} {v w : PObj D t E} {g : v.X.A ⟶ u.X.A} {θ : Hom w.X v.X}
    (h : u.IsPolarisedObjectBaseChange φ v g) (hθ : PObj.IsIsoBy w v θ) : u.IsPolarisedObjectBaseChange φ w (Hom.m θ ≫ g) := by
  have h1 : v.IsPolarisedObjectBaseChange (RingHom.id E) w (Hom.m θ) :=
    ⟨ShimuraModelExistence.isBaseChange_id_of_isIso θ hθ.1, fun b => congrArg Hom.m (hθ.2.1 b), hθ.2.2⟩
  exact DrinfeldHomomorphismPoints.moduli_baseChange_comp h h1
end

variable {c : Ctx}
theorem specialization_eq_of_generic_levelStructure (H : Hy) {j : Lev c.D} (hj : j.t = c.t) {B B₂ : c.B} {p : c.P} (M : c.M B p) (v : NaiveModuliObject₂ j B₂.O)
    (hk : KEq v.X v.u.pol c.t) (ko : KottwitzCondition₂ c.D B₂.s₀ v.X v.ι) (o : NaiveModuliObject₂ j c.Ω) (go : o.X.A ⟶ v.X.A)
    (hb : v.IsNaiveObjectBaseChange₂ B₂.O.subtype o go) (hl : UnitaryShimuraModels.IsImageAtLevel₂ j p o) :
    ∃ g : M.v.X.A ⟶ v.X.A, (forgetLevelObject v hk).IsPolarisedObjectBaseChange ((residue _).comp B₂.inc) M.v g ∧
      ∀ (y : c.D.V) (x : Sp B₂.O ⟶ v.X.A), x ≫ v.X.f = 𝟙 _ →
        ((∃ b, y = (j.n : ℚ)⁻¹ • c.D.e b ∧ x = (v.u.P b).1) ∨ ∃ b, y = j.x b ∧ x = (v.Q b).1) →
        (M.sp y).1 ≫ g = spm ((residue _).comp B₂.inc) ≫ x := by
  obtain ⟨θ, hθ, hlin, hL, hP, hQ⟩ := hl
  obtain ⟨w, gw, hbw⟩ := (H.ob c.k c.D B₂.O c.κ ((residue c.𝒪).comp B₂.inc)).1 j v
  have hkw := kernelEq_of_baseChange H.ob hbw hk
  have lin : ∀ b, Hom.m (End.h (p.i b)) ≫ Hom.m θ ≫ go = (Hom.m θ ≫ go) ≫ Hom.m (End.h (v.ι b)) := fun b => by
    have h1 := congrArg Hom.m (hlin b)
    simp only [Hom.comp_m] at h1
    rw [← Category.assoc, h1, Category.assoc, hb.2.1 b, Category.assoc]
  have pol : LocallyIsomorphicOnBase p.X (pb (Hom.m θ ≫ go) v.u.pol) (tp p.L c.t) := by
    have ht : tp p.L j.t = tp p.L c.t := by rw [hj]
    rw [ht] at hL
    have hw : Hom.m θ ≫ o.X.f = p.X.f ≫ 𝟙 _ := by rw [Hom.over, Category.comp_id]
    have a1 := lIso_pb_of_lIso (Hom.m θ) (𝟙 _) hw (lIso_of_nonempty_iso (X := o.X) hb.2.2.1)
    have a4 : Nonempty (pb (Hom.m θ) (pb go v.u.pol) ≅ pb (Hom.m θ ≫ go) v.u.pol) :=
      pullback_pullback_iso _ _ _ rfl v.u.pol_isInvertible
    exact lIso_transitive (lIso_of_nonempty_iso (Nonempty.map Iso.symm a4)) (lIso_transitive a1 hL)
  let N : c.M B₂ p := modelOfBaseChange B₂ p (forgetLevelObject v hk) v.u.pol_veryAmple ko (Hom.m θ ≫ go) (isBaseChange_iso_comp hb.1 θ hθ) lin pol
    (forgetLevelObject w hkw) gw (polarized_baseChange_of_baseChange hbw hk hkw)
  have hm := (H.db c).2.2.1 B B₂ p M N
  obtain ⟨ε, h1, h2⟩ := hm
  refine ⟨Hom.m ε ≫ N.gv, baseChange_comp_of_isIsoBy₂ N.bcv h1, fun y x hx hy => ?_⟩
  have hy' : (p.μ.η y).1 ≫ Hom.m θ ≫ go = spm B₂.O.subtype ≫ x := by
    rcases hy with ⟨b, rfl, rfl⟩ | ⟨b, rfl, rfl⟩
    · have := (hP b).trans ((congrArg (· ≫ _) specMap_algebraMap_field_self).trans (Category.id_comp _))
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ go) this).trans (hb.2.2.2.1 b))
    · have := (hQ b).trans ((congrArg (· ≫ _) specMap_algebraMap_field_self).trans (Category.id_comp _))
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ go) this).trans (hb.2.2.2.2 b))
  have hs := N.specialisation_spec y
  obtain ⟨z, z1, z2, z3⟩ := hs
  have := v.X.bundle.proper
  have hz : (spm B₂.inc ≫ x) ≫ v.X.f = spm B₂.inc := by rw [Category.assoc, hx, Category.comp_id]
  have z4 : spm c.𝒪.subtype ≫ z = spm c.𝒪.subtype ≫ spm B₂.inc ≫ x :=
    z2.trans (hy'.trans (by rw [specMap_subtype_eq_comp, Category.assoc]))
  have hu : z = spm B₂.inc ≫ x := (existsUnique_valuative_lift c.𝒪 v.X.f (spm c.𝒪.subtype ≫ spm B₂.inc ≫ x) (spm B₂.inc)
    (by rw [Category.assoc, hz])).unique ⟨z1, z4⟩ ⟨hz, rfl⟩
  have e := congrArg Subtype.val (h2 y trivial)
  rw [Hom.app_val] at e
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ N.gv) e).trans (z3.symm.trans ?_))
  rw [hu, AbS.specMap_comp₂₈, Category.assoc]
end PolarizedBaseChange

open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Md UnitaryShimuraModels.ReductionValuativeLifting IwahoriModel.IwahoriLevelModel₂ PolarizedBaseChange in
theorem chartObj : IwahoriModel.IwahoriLevelModel₂.ChartObj := by
  intro c h j A _ ρ u hk β B p M o go H hj hρ hβ ko hb hl
  have : LocallyOfFiniteType (spm ρ) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 hρ
  obtain ⟨B₂, r₀, y₀, -, e1, e2, e3⟩ := exists_over h H.db (spm ρ) (spm β) (by rw [← AbS.specMap_comp₂₈, hβ])
  obtain ⟨β₀, rfl⟩ : ∃ φ : A →+* B₂.O, spm φ = y₀ := ⟨(Spec.preimage y₀).hom, Spec.map_preimage y₀⟩
  have f3 : B₂.inc.comp β₀ = β := by
    rw [← AbS.specMap_comp₂₈] at e3
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e3)
  obtain ⟨v, gv, hv⟩ := (H.ob c.k c.D A B₂.O β₀).1 j u
  have hkv := kernelEq_of_baseChange H.ob hv hk
  have hs₀ : β₀.comp (ρ.comp h.s₀) = B₂.s₀ := by
    refine RingHom.ext fun a => inc_inj B₂ ?_
    have h1 := RingHom.congr_fun B₂.s_eq a
    have h2 := RingHom.congr_fun f3 (ρ (h.s₀ a))
    have h3 := RingHom.congr_fun h.hs a
    have h4 := RingHom.congr_fun hβ (h.s₀ a)
    simp only [RingHom.comp_apply] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h4, h3]
  have kv := ((H.ob c.k c.D A B₂.O β₀).2.2 u.X v.X gv u.ι v.ι hv.1 hv.2.1).1 (ρ.comp h.s₀)
    ((ReductionValuativeLifting.ok h).2.2.map ρ) ko
  rw [hs₀] at kv
  obtain ⟨o', go', ho'⟩ := (H.ob c.k c.D B₂.O c.Ω B₂.O.subtype).1 j v
  have f4 : B₂.O.subtype.comp β₀ = c.𝒪.subtype.comp β := by
    rw [← f3]; exact RingHom.ext fun a => (B₂.inc_val _).symm
  obtain ⟨θ, -, hθ⟩ := HeckeMaps.localBaseChange_cancel (ψ := RingHom.id _) ((HeckeMaps.localBaseChange_of_baseChange hv).comp (HeckeMaps.localBaseChange_of_baseChange ho') f4)
    (HeckeMaps.localBaseChange_of_baseChange hb) (RingHom.id_comp _)
  have hl' := IntegralClosureCorrespondence.lv_of_iso hl (NaiveObjectLocalBaseChange.iso_iff.2 ⟨θ, hθ⟩)
  obtain ⟨g, g1, g2⟩ := specialization_eq_of_generic_levelStructure H hj M v hkv kv o' go' ho' hl'
  have f5 : ((residue _).comp B₂.inc).comp β₀ = (residue _).comp β := by rw [RingHom.comp_assoc, f3]
  refine ⟨g ≫ gv, f5 ▸ DrinfeldHomomorphismPoints.moduli_baseChange_comp (polarized_baseChange_of_baseChange hv hk hkv) g1, fun b => ?_, fun b => ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ gv) (g2 _ _ (v.u.P b).2 (.inl ⟨b, rfl, rfl⟩))).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hv.2.2.2.1 b)).trans ?_)
    rw [← f5, AbS.specMap_comp₂₈ β₀, Category.assoc]; rfl
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ gv) (g2 _ _ (v.Q b).2 (.inr ⟨b, rfl, rfl⟩))).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hv.2.2.2.2 b)).trans ?_)
    rw [← f5, AbS.specMap_comp₂₈ β₀, Category.assoc]
end ReciprocityAssembly
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain IsLocalRing
open scoped Classical
noncomputable section
namespace ReciprocityAssembly
namespace SeparatedPointEquality

theorem exists_ringHom_ne_zero_comp_eq_of_finiteType {K B Ω : Type} [Field K] [CommRing B] [IsReduced B] [Field Ω] [IsAlgClosed Ω] (s : K →+* B)
    (hs : s.FiniteType) (e : K →+* Ω) (a : B) (ha : a ≠ 0) : ∃ φ : B →+* Ω, φ a ≠ 0 ∧ φ.comp s = e := by
  letI := s.toAlgebra
  letI := e.toAlgebra
  haveI : Algebra.FiniteType K B := hs
  haveI : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := K)
  have hj : (⊥ : Ideal B).jacobson = ⊥ := IsJacobsonRing.out ‹_› (Ideal.isRadical_bot)
  have : a ∉ (⊥ : Ideal B).jacobson := by rw [hj]; simpa using ha
  rw [Ideal.jacobson, Ideal.mem_sInf] at this
  push Not at this
  obtain ⟨m, ⟨-, hm⟩, ham⟩ := this
  letI := Ideal.Quotient.field m
  haveI : Module.Finite K (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (B ⧸ m)
  let ψ : (B ⧸ m) →ₐ[K] Ω := IsAlgClosed.lift
  refine ⟨ψ.toRingHom.comp (Ideal.Quotient.mk m), ?_, RingHom.ext fun z => ψ.commutes z⟩
  intro h
  exact ham (Ideal.Quotient.eq_zero_iff_mem.1 (ψ.toRingHom.injective (h.trans (map_zero _).symm)))

theorem ringPart {O K A A' Ω : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] [CommRing A] [IsReduced A] [CommRing A'] [Algebra A A'] [Field Ω] [IsAlgClosed Ω]
    (e : K →+* Ω) (ρ : O →+* A) (hρ : ρ.FiniteType) (ϖ : O) (hϖ : Irreducible ϖ) [IsLocalization.Away (ρ ϖ) A'] :
    ∃ s : K →+* A', s.comp (algebraMap O K) = (algebraMap A A').comp ρ ∧
      (∀ a : A', a ≠ 0 → ∃ φ : A' →+* Ω, φ a ≠ 0 ∧ φ.comp s = e) ∧
      ∀ β : A →+* Ω, β.comp ρ = e.comp (algebraMap O K) →
        ∃ γ : A' →+* Ω, γ.comp (algebraMap A A') = β ∧ γ.comp s = e := by
  have hu : ∀ y : nonZeroDivisors O, IsUnit (((algebraMap A A').comp ρ) y) := fun y => by
    obtain ⟨n, u, h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.coe_ne_zero y) hϖ
    rw [h, map_mul, map_pow]
    exact (u.isUnit.map _).mul ((IsLocalization.Away.algebraMap_isUnit (S := A') (ρ ϖ)).pow n)
  have h1 := IsLocalization.lift_comp (S := K) hu
  refine ⟨IsLocalization.lift hu, h1, fun a ha => ?_, fun β hβ => ?_⟩
  · haveI : IsReduced A' := isReduced_localizationPreserves (Submonoid.powers (ρ ϖ)) A' ‹_›
    refine exists_ringHom_ne_zero_comp_eq_of_finiteType _ (RingHom.FiniteType.of_comp_finiteType (f := algebraMap O K) ?_) e a ha
    rw [h1]
    refine RingHom.FiniteType.comp ?_ hρ
    haveI := IsLocalization.Away.finitePresentation (S := A') (ρ ϖ)
    exact RingHom.finiteType_algebraMap.2 inferInstance
  · have hb : IsUnit (β (ρ ϖ)) := by
      have := RingHom.congr_fun hβ ϖ
      simp only [RingHom.comp_apply] at this
      rw [this, isUnit_iff_ne_zero, map_ne_zero, map_ne_zero_iff _ (IsFractionRing.injective O K)]
      exact hϖ.ne_zero
    have h2 := IsLocalization.Away.lift_comp (S := A') (ρ ϖ) hb
    refine ⟨_, h2, IsLocalization.ringHom_ext (nonZeroDivisors O) ?_⟩
    rw [RingHom.comp_assoc, h1, ← RingHom.comp_assoc, h2, hβ]

theorem factor {Z : UnitaryShimuraModels.SmallScheme₄} {U : Z.Opens} (hU : IsAffineOpen U) {R : Type} [CommRing R] [IsLocalRing R]
    (y : UnitaryShimuraModels.Sp R ⟶ Z) (hy : y (closedPoint R) ∈ U) : ∃ β : Γ(Z, U) →+* R, UnitaryShimuraModels.spm β ≫ hU.fromSpec = y := by
  have h0 := Scheme.preimage_eq_top_of_closedPoint_mem y hy
  have H : Set.range y ⊆ Set.range hU.fromSpec := by
    rw [IsAffineOpen.range_fromSpec]; rintro _ ⟨p, rfl⟩
    exact h0.ge (show p ∈ (⊤ : (UnitaryShimuraModels.Sp R).Opens) from trivial)
  exact ⟨(Spec.preimage (IsOpenImmersion.lift hU.fromSpec y H)).hom, ((IsOpenImmersion.lift_fac hU.fromSpec y H).symm.trans (by
      congr 1; exact (Spec.map_preimage _).symm)).symm⟩

theorem specMap_injective₁₃ {T T' : Type} [CommRing T] [CommRing T'] {a b : T →+* T'} (h : UnitaryShimuraModels.spm a = UnitaryShimuraModels.spm b) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem same_pt {Z : UnitaryShimuraModels.SmallScheme₄} {R : Type} [CommRing R] [IsLocalRing R] (y y' : UnitaryShimuraModels.Sp R ⟶ Z)
    (σ : ResidueField R →+* ResidueField R)
    (h : UnitaryShimuraModels.spm (residue R) ≫ y' = UnitaryShimuraModels.spm σ ≫ UnitaryShimuraModels.spm (residue R) ≫ y) : y' (closedPoint R) = y (closedPoint R) := by
  have e : ∀ z : UnitaryShimuraModels.Sp (ResidueField R), UnitaryShimuraModels.spm (residue R) z = closedPoint R := fun z => by
    have : z = closedPoint (ResidueField R) := Subsingleton.elim (α := PrimeSpectrum (ResidueField R)) _ _
    rw [this]
    exact comap_closedPoint (residue R)
  have := congrArg (fun m : UnitaryShimuraModels.Sp (ResidueField R) ⟶ Z => m (closedPoint (ResidueField R))) h
  simp only [Scheme.Hom.comp_apply, e] at this
  exact this
end SeparatedPointEquality

open UnitarySimilitudeShimura UnitaryShimuraModels IwahoriModel.IwahoriLevelModel₂ SeparatedPointEquality in
theorem chart_holds₂ : IwahoriModel.IwahoriLevelModel₂.Chart := by
  intro k _ w Z Y f g j V v y y' σ hft hred hn hpb hV hσ
  obtain ⟨U, hU, hyU, hUV⟩ := exists_isAffineOpen_mem_and_subset (x := y.1 (closedPoint _)) (U := V)
    (hV (show closedPoint _ ∈ (⊤ : (UnitaryShimuraModels.Sp (ClosureValuationRing v.P)).Opens) from trivial))
  obtain ⟨β, hβ⟩ := factor hU y.1 hyU
  obtain ⟨β', hβ'⟩ := factor hU y'.1 (by rw [same_pt y.1 y'.1 σ hσ]; exact hyU)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : LocalizedIntegers w →+* Γ(Z, U), ρ = ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv ≫ f.appLE ⊤ U le_top).hom :=
    ⟨_, rfl⟩
  have hf : hU.fromSpec ≫ f = UnitaryShimuraModels.spm ρ := hρ ▸ ShimuraModelExistence.fromSpec_f f hU
  have hρt : ρ.FiniteType := by
    have h1 : (f.appLE ⊤ U le_top).hom.FiniteType :=
      Scheme.Hom.finiteType_appLE f (isAffineOpen_top _) hU le_top
    have h2 : (Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv.hom.FiniteType :=
      RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv).2
    exact hρ ▸ h1.comp h2
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (LocalizedIntegers w)
  letI : Algebra (LocalizedIntegers w) k := (LocalizedIntegers.toK w).toAlgebra
  haveI : IsFractionRing (LocalizedIntegers w) k := UnitaryShimuraModels.GenericFibreUniqueness.localRing_frac w
  have hic : IsIntegrallyClosedIn Γ(Z, U) (Localization.Away (ρ ϖ)) :=
    @hn U hU ϖ hϖ.ne_zero _ _ _ (by subst hρ; exact Localization.isLocalization)
  obtain ⟨s, s1, s2, s3⟩ := ringPart (A' := Localization.Away (ρ ϖ)) (algebraMap k Qb) ρ hρt ϖ hϖ
  have s1' : s.comp (LocalizedIntegers.toK w) = (algebraMap _ (Localization.Away (ρ ϖ))).comp ρ := s1
  have b1 : ∀ (z : UnitarySimilitudeShimura.Pts f v.toO) (b : Γ(Z, U) →+* ClosureValuationRing v.P), UnitaryShimuraModels.spm b ≫ hU.fromSpec = z.1 → b.comp ρ = v.toO :=
    fun z b hb => specMap_injective₁₃ (by rw [AbS.specMap_comp₂₈, ← hf, ← Category.assoc, hb, z.2])
  have b2 : ∀ b : Γ(Z, U) →+* ClosureValuationRing v.P, b.comp ρ = v.toO →
      ((ClosureValuationRing.toQ v.P).comp b).comp ρ = (algebraMap k Qb).comp (LocalizedIntegers.toK w) := fun b hb => by
    rw [RingHom.comp_assoc, hb]; exact UnitaryShimuraModels.GenericFibreUniqueness.toQ_comp_toO₂ v
  obtain ⟨γ, c1, c2⟩ := s3 _ (b2 β (b1 y β hβ))
  obtain ⟨γ', c1', c2'⟩ := s3 _ (b2 β' (b1 y' β' hβ'))
  have hw : (UnitaryShimuraModels.spm (algebraMap _ (Localization.Away (ρ ϖ))) ≫ hU.fromSpec) ≫ f = UnitaryShimuraModels.spm s ≫ UnitaryShimuraModels.spm (LocalizedIntegers.toK w) := by
    rw [Category.assoc, hf, ← AbS.specMap_comp₂₈, ← AbS.specMap_comp₂₈, s1']
  refine ⟨Γ(Z, U), Localization.Away (ρ ϖ), inferInstance, inferInstance, inferInstance, ρ, s, hU.fromSpec,
    hpb.lift _ _ hw, β, β', γ, γ', hρt, hic, hf, fun p _ => hUV ?_, hpb.lift_snd _ _ _, hpb.lift_fst _ _ _, s1', s2,
    hβ, hβ', b1 y β hβ, b1 y' β' hβ', specMap_injective₁₃ ?_, c1, c1', c2, c2'⟩
  · have : hU.fromSpec p ∈ Set.range hU.fromSpec := ⟨p, rfl⟩
    rwa [IsAffineOpen.range_fromSpec] at this
  · rw [← cancel_mono hU.fromSpec, AbS.specMap_comp₂₈, AbS.specMap_comp₂₈, AbS.specMap_comp₂₈]
    simp only [Category.assoc]
    rw [hβ, hβ', hσ]
end ReciprocityAssembly
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain IsLocalRing
open scoped Classical
noncomputable section
namespace ReciprocityAssembly
namespace ForgetLevelTorsion
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Md IwahoriModel.IwahoriLevelModel₂
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i j : Lev D} {A E : Type} [CommRing A] [CommRing E]

def forgetAux (u : NaiveModuliObject₂ (levExt i j) A) (h : ∀ s, i.m • u.Q (Fin.castAdd j.r s) = 0) : NaiveModuliObject₂ i A where
  u := u.u
  theta := u.theta
  ι := u.ι
  nrm := u.nrm
  ros := u.ros
  Q s := u.Q (Fin.castAdd j.r s)
  Q_tors := h

theorem level_forget_of_level_ext {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {p : InfiniteLevelPoint₂ D s}
    {u : NaiveModuliObject₂ (levExt i j) Ω} (h) (e : IsImageAtLevel₂ (levExt i j) p u) : IsImageAtLevel₂ i p (forgetAux u h) := by
  obtain ⟨θ, a, b, c, d, f⟩ := e
  refine ⟨θ, a, b, c, d, fun r => ?_⟩
  have := f (Fin.castAdd _ r)
  simp only [levExt, Fin.append_left] at this
  exact this

theorem smul_castAdd_eq_zero_of_level {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {p : InfiniteLevelPoint₂ D s}
    {u : NaiveModuliObject₂ (levExt i j) Ω} (e : IsImageAtLevel₂ (levExt i j) p u) (r : Fin i.r) :
    i.m • u.Q (Fin.castAdd j.r r) = 0 := by
  obtain ⟨θ, -, -, -, -, f⟩ := e
  have hf := f (Fin.castAdd _ r)
  simp only [levExt, Fin.append_left] at hf
  have hs : spm (algebraMap Ω Ω) = 𝟙 (Sp Ω) := by rw [Algebra.algebraMap_self]; simp
  have h0 : 𝟙 (Sp Ω) ≫ spm (algebraMap Ω Ω) = 𝟙 (Sp Ω) := by rw [hs, Category.id_comp]
  have hq : u.Q (Fin.castAdd _ r) = Pt.res u.X (𝟙 _) h0 (Hom.app θ _ (p.μ.η (i.x r))) := by
    apply Subtype.ext
    simp only [Pt.res_val, Hom.app_val, Category.id_comp]
    erw [hf, hs, Category.id_comp]
  rw [hq, ← map_nsmul, ← map_nsmul, ← map_nsmul, (p.μ.ker _).2 (i.hx r), map_zero, map_zero]

theorem baseChange_forget {φ : A →+* E} {u : NaiveModuliObject₂ (levExt i j) A} {u' : NaiveModuliObject₂ (levExt i j) E} {gA : u'.X.A ⟶ u.X.A} (h h')
    (b : u.IsNaiveObjectBaseChange₂ φ u' gA) : (forgetAux u h).IsNaiveObjectBaseChange₂ φ (forgetAux u' h') gA :=
  ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1, fun s => b.2.2.2.2 _⟩

theorem point_comp_of_baseChange (ob : ModuliObjectBaseChange) {l : Lev D} {R : Type} [CommRing R] (S : Mod l R) {s : R →+* A} {ζ : A →+* E}
    {uC : NaiveModuliObject₂ l A} {u : NaiveModuliObject₂ l E} {b : u.X.A ⟶ uC.X.A} (h : NaiveObjectLocalBaseChange ζ uC u b) :
    S.pt (ζ.comp s) u = spm ζ ≫ S.pt s uC := by
  obtain ⟨u₁, g₁, b₁⟩ := (ob k D A E ζ).1 _ uC
  obtain ⟨θ, -, hθ⟩ := HeckeMaps.localBaseChange_cancel (ψ := RingHom.id _) h (HeckeMaps.localBaseChange_of_baseChange b₁) (RingHom.id_comp _)
  rw [← S.pt_bc s ζ uC u₁ g₁ b₁]
  exact ((S.pt_iff _ u₁ u).2 (NaiveObjectLocalBaseChange.iso_iff.2 ⟨θ, hθ⟩)).symm

theorem tors_down {g : ℕ} {X : AbS A g} (y : X.Pt (𝟙 _)) (m : ℕ)
    (h : ∀ b : A, b ≠ 0 → ∃ (K : Type) (_ : Field K) (φ : A →+* K) (X' : AbS K g) (gA : X'.A ⟶ X.A)
      (y' : X'.Pt (𝟙 _)), φ b ≠ 0 ∧ IsBC φ X X' gA ∧ y'.1 ≫ gA = spm φ ≫ y.1 ∧ m • y' = 0) : m • y = 0 := by
  have := X.bundle.proper
  refine Subtype.ext (ReductionValuativeLifting.eq_of_pts X.f (m • y).1 (0 : X.Pt (𝟙 _)).1
    ((m • y).2.trans (0 : X.Pt (𝟙 _)).2.symm) fun b hb => ?_)
  obtain ⟨K, _, φ, X', gA, y', h1, h2, h3, h4⟩ := h b hb
  refine ⟨K, inferInstance, φ, h1, ?_⟩
  have e : Obj.pu h2 (𝟙 _) (spm φ) (Category.id_comp _) y' = Pt.res X (spm φ) (Category.comp_id _) y :=
    Subtype.ext h3
  have e2 : Pt.res X (spm φ) (Category.comp_id _) (m • y) = Pt.res X (spm φ) (Category.comp_id _) 0 := by
    rw [map_nsmul, ← e, ← map_nsmul, h4, map_zero, map_zero]
  exact congrArg Subtype.val e2

theorem exists_torsion_points_baseChange_objAdd (u' : NaiveModuliObject₂ (levExt i j) A) (h) (u : NaiveModuliObject₂ i A) (e : (forgetAux u' h).Iso u) :
    ∃ (q : Fin j.r → u.X.Pt (𝟙 _)) (hq : ∀ b, (i.m * j.m) • q b = 0) (θ : _),
      NaiveObjectLocalBaseChange (RingHom.id A) u' (objAdd j u q hq) θ := by
  obtain ⟨θ, h0, h1, h2, h3, h4⟩ := e
  have hq : ∀ b, (i.m * j.m) • Hom.app θ (𝟙 _) (u'.Q (Fin.natAdd i.r b)) = 0 := fun b => by
    rw [← map_nsmul]
    have := u'.Q_tors (Fin.natAdd i.r b)
    erw [this, map_zero]
  refine ⟨fun b => Hom.app θ (𝟙 _) (u'.Q (Fin.natAdd i.r b)), hq, ?_⟩
  have e' : u'.Iso (objAdd j u (fun b => Hom.app θ (𝟙 _) (u'.Q (Fin.natAdd i.r b))) hq) := by
    refine ⟨θ, h0, h1, h2, h3, fun s => ?_⟩
    refine Fin.addCases (fun a => ?_) (fun a => ?_) s
    · exact (h4 a).trans (congrArg Subtype.val (Fin.append_left _ _ a)).symm
    · exact (congrArg Subtype.val (Fin.append_right u.Q
        (fun b => Hom.app θ (𝟙 _) (u'.Q (Fin.natAdd i.r b))) a)).symm
  obtain ⟨a, ha⟩ := NaiveObjectLocalBaseChange.iso_iff.1 e'
  exact ha.symm
end ForgetLevelTorsion

open UnitarySimilitudeShimura UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Md UnitaryShimuraModels.PointsWithModels IwahoriModel.IwahoriLevelModel₂ ForgetLevelTorsion in
theorem generic_section_holds : IwahoriModel.IwahoriLevelModel₂.GenSec := by
  intro c T L i j R _ S r a A _ s x u H ha hx hsep hu
  have hs₀ : Function.Injective (algebraMap (𝓞 c.k) c.k) := IsFractionRing.injective _ _
  obtain ⟨S'⟩ := HeckeMaps.nonempty_shimuraModel H.sh hs₀ (levExt i j)
  obtain ⟨e, he1, he2⟩ := L.iso (levExt i j) S'
  obtain ⟨u', hu'⟩ := S'.pt_surj s (x ≫ e.hom ≫ S'.c) (by
    rw [← hx, ← he1]; simp only [Category.assoc])
  have key : ∀ (φ : A →+* Qb) (p : InfiniteLevelPoint₂ c.D (sQ c.k)) (o : NaiveModuliObject₂ (levExt i j) Qb) (g : o.X.A ⟶ u'.X.A),
      φ.comp s = algebraMap c.k Qb → UnitaryShimuraModels.spm φ ≫ x = (T.pt _ (L.cls p)).1 → NaiveObjectLocalBaseChange φ u' o g →
      UnitaryShimuraModels.IsImageAtLevel₂ (levExt i j) p o := fun φ p o g h1 h2 h3 => by
    obtain ⟨o₁, ho₁⟩ := H.ent c.k c.D Qb _ (levExt i j) p
    have a1 := he2 p o₁ ho₁
    have a2 := point_comp_of_baseChange H.ob S'.toMod (s := s) h3
    rw [h1, hu', ← Category.assoc, h2, a1] at a2
    exact IntegralClosureCorrespondence.lv_of_iso ho₁ ((S'.pt_iff _ _ _).1 a2.symm)
  have ex : ∀ φ : A →+* Qb, φ.comp s = algebraMap c.k Qb → ∃ (p : InfiniteLevelPoint₂ c.D (sQ c.k)) (o : NaiveModuliObject₂ (levExt i j) Qb)
      (g : o.X.A ⟶ u'.X.A), UnitaryShimuraModels.spm φ ≫ x = (T.pt _ (L.cls p)).1 ∧ u'.IsNaiveObjectBaseChange₂ φ o g ∧ UnitaryShimuraModels.IsImageAtLevel₂ (levExt i j) p o :=
    fun φ h1 => by
    obtain ⟨t, ht⟩ := T.pt_surj _ (UnitaryShimuraModels.PointsWithModels.smK L (levExt i j)) ⟨UnitaryShimuraModels.spm φ ≫ x, by
      rw [Category.assoc, hx, ← AbS.specMap_comp₂₈, h1]⟩
    obtain ⟨p, rfl⟩ := L.surj t
    obtain ⟨o, g, hb⟩ := (H.ob c.k c.D A Qb φ).1 _ u'
    have h2 := (congrArg Subtype.val ht).symm
    exact ⟨p, o, g, h2, hb, key φ p o g h1 h2 (HeckeMaps.localBaseChange_of_baseChange hb)⟩
  have ht : ∀ b, i.m • u'.Q (Fin.castAdd j.r b) = 0 := fun b => by
    refine tors_down (X := u'.X) _ _ fun z hz => ?_
    obtain ⟨φ, h1, h2⟩ := hsep z hz
    obtain ⟨p, o, g, -, h4, h5⟩ := ex φ h2
    exact ⟨Qb, inferInstance, φ, o.X, g, o.Q (Fin.castAdd j.r b), h1, h4.1, h4.2.2.2.2 _, smul_castAdd_eq_zero_of_level h5 b⟩
  have hsp : IsSeparated S.π := by
    obtain ⟨m, N, h, j, hf, hj, hq, e⟩ := S.qp
    rw [← e]; infer_instance
  have hpt : S.pt (s.comp r) (forgetAux u' ht) = S.pt (s.comp r) u := by
    refine ReductionValuativeLifting.eq_of_pts S.π _ _ ((S.pt_over _ _).trans (S.pt_over _ _).symm) fun z hz => ?_
    obtain ⟨φ, h1, h2⟩ := hsep z hz
    obtain ⟨p, o, g, h3, h4, h5⟩ := ex φ h2
    refine ⟨Qb, inferInstance, φ, h1, ?_⟩
    have a1 := S.pt_bc (s.comp r) φ _ _ g (baseChange_forget ht (smul_castAdd_eq_zero_of_level h5) h4)
    have a2 := ha p _ (level_forget_of_level_ext (smul_castAdd_eq_zero_of_level h5) h5)
    rw [← a1, ← hu, ← Category.assoc, h3, a2, ← RingHom.comp_assoc, h2]
  obtain ⟨q, hq, θ, hθ⟩ := exists_torsion_points_baseChange_objAdd u' ht u ((S.pt_iff _ _ _).1 hpt)
  exact ⟨q, hq, fun φ p o g h1 h2 h3 =>
    key φ p o _ h1 h2 (hθ.comp (HeckeMaps.localBaseChange_of_baseChange h3) (RingHom.comp_id _))⟩
end ReciprocityAssembly
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
namespace ReciprocityAssembly
open IwahoriModel.IwahoriLevelModel₂
theorem torLevF : TorLevF := torLevF_of ReciprocityAssembly.chart_holds₂ ReciprocityAssembly.generic_section_holds torExt_holds (chartFr_of ReciprocityAssembly.chartObj)
theorem torSec : TorSec := torSec_of_torLevF torLevF
theorem frobAdj : FrobAdj := frobAdj_of_torLevF torLevF
theorem famMatW : FamMatW := famMatW_of torSec
end ReciprocityAssembly
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS NumberField
open scoped Classical TensorProduct
noncomputable section
namespace ReciprocityAssembly.TorsionPointsEquiv
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel TrivSqZeroExt IsLocalRing NearbyCycles.IsogenyKernelPoints

section
variable {S O : Type} [CommRing S] [Ring O] {g : ℕ} {X : AbS S g} (i : O →+* End X) {N : ℕ} [NeZero N]
  (E : Fin N → Fin N → O) {A : Type} [CommRing A] [Algebra S A] (x₀ : X.P A) (ε : A →ₐ[S] S)
  (K : ∀ (T : Type) [CommRing T] [Algebra S T], X.P T → Prop)
  (hM : ∀ (T : Type) [CommRing T] [Algebra S T] (x : X.P T), K T x →
    (∀ b, K T (orderActionOnPoints i b x)) ∧
    (∀ a a' m m', orderActionOnPoints i (E a a') (orderActionOnPoints i (E m m') x) = if m' = a then orderActionOnPoints i (E m a') x else 0) ∧
    ∑ a, orderActionOnPoints i (E a a) x = x)
  (hR : IsRepr X (fun T _ _ y => K T y ∧ orderActionOnPoints i (E 0 0) y = y) A x₀)
  {T : Type} [CommRing T] [Algebra S T]

theorem map_act (b : O) {T' : Type} [CommRing T'] [Algebra S T'] (u : T →ₐ[S] T') (x : X.P T) :
    P.map X u (orderActionOnPoints i b x) = orderActionOnPoints i b (P.map X u x) := (UnitaryShimuraModels.DrinfeldHomomorphismPoints.act_map (ι := i) b u x).symm

include hM in
theorem column_act_mem_and_idempotent_fixed {y : X.P T} (hy : K T y) (k : Fin N) :
    K T (orderActionOnPoints i (E k 0) y) ∧ orderActionOnPoints i (E 0 0) (orderActionOnPoints i (E k 0) y) = orderActionOnPoints i (E k 0) y := by
  refine ⟨(hM T y hy).1 _, ?_⟩
  rw [(hM T y hy).2.1]
  simp

def uOf {y : X.P T} (hy : K T y) (k : Fin N) : A →ₐ[S] T :=
  Classical.choose (((hR T (orderActionOnPoints i (E k 0) y)).1).1 (column_act_mem_and_idempotent_fixed i E K hM hy k))

include hM hR in
theorem uOf_spec {y : X.P T} (hy : K T y) (k : Fin N) :
    P.map X (uOf i E x₀ K hM hR hy k) x₀ = orderActionOnPoints i (E k 0) y :=
  Classical.choose_spec (((hR T (orderActionOnPoints i (E k 0) y)).1).1 (column_act_mem_and_idempotent_fixed i E K hM hy k))


variable (I : Ideal T) (hε : P.map X ε x₀ = 0)
include hM hR hε

theorem uOf_red {y : X.P T} (hy : K T y) (hy0 : P.map X (Ideal.Quotient.mkₐ S I) y = 0) (k : Fin N) :
    ∀ a, uOf i E x₀ K hM hR hy k a - algebraMap S T (ε a) ∈ I := by
  have h := (hR (T ⧸ I) (P.map X ((Ideal.Quotient.mkₐ S I).comp (uOf i E x₀ K hM hR hy k)) x₀)).2
    ((Ideal.Quotient.mkₐ S I).comp (uOf i E x₀ K hM hR hy k)) (((Ideal.Quotient.mkₐ S I).comp (Algebra.ofId S T)).comp ε)
    (by
      rw [← UnitaryShimuraModels.ReductionValuativeLifting.P_map_comp, uOf_spec, map_act, hy0, ← UnitaryShimuraModels.ReductionValuativeLifting.P_map_comp, hε, map_zero]
      exact map_zero _)
  intro a
  have ha := congrArg (fun f : A →ₐ[S] T ⧸ I => f a) h
  exact (Ideal.Quotient.eq).1 ha

theorem red_of (u : A →ₐ[S] T) (hu : ∀ a, u a - algebraMap S T (ε a) ∈ I) :
    P.map X (Ideal.Quotient.mkₐ S I) (P.map X u x₀) = 0 := by
  have h : (Ideal.Quotient.mkₐ S I).comp u = ((Ideal.Quotient.mkₐ S I).comp (Algebra.ofId S T)).comp ε :=
    AlgHom.ext fun a => (Ideal.Quotient.eq).2 (hu a)
  rw [UnitaryShimuraModels.ReductionValuativeLifting.P_map_comp, h, ← UnitaryShimuraModels.ReductionValuativeLifting.P_map_comp, hε, map_zero]

variable (C : X.P T → Prop) (hP : ∀ x, P.map X (Ideal.Quotient.mkₐ S I) x = 0 → (C x ↔ K T x))
  (hadd : ∀ x y : X.P T, K T x → K T y → K T (x + y)) (h0 : K T 0)

include hadd h0 in
theorem sum_K (u : Fin N → A →ₐ[S] T) : K T (∑ k, orderActionOnPoints i (E 0 k) (P.map X (u k) x₀)) := by
  have hk : ∀ k, K T (orderActionOnPoints i (E 0 k) (P.map X (u k) x₀)) := fun k =>
    (hM T _ ((hR T (P.map X (u k) x₀)).1.2 ⟨u k, rfl⟩).1).1 _
  have : ∀ s : Finset (Fin N), K T (∑ k ∈ s, orderActionOnPoints i (E 0 k) (P.map X (u k) x₀)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih => rw [Finset.sum_insert ha]; exact hadd _ _ (hk a) ih
  exact this _

include hP hadd h0

def ptsEquiv : {x : X.P T // P.map X (Ideal.Quotient.mkₐ S I) x = 0 ∧ C x} ≃
    (Fin N → {u : A →ₐ[S] T // ∀ a, u a - algebraMap S T (ε a) ∈ I}) where
  toFun x k := ⟨uOf i E x₀ K hM hR ((hP _ x.2.1).1 x.2.2) k,
    uOf_red i E x₀ ε K hM hR I hε ((hP _ x.2.1).1 x.2.2) x.2.1 k⟩
  invFun u := ⟨∑ k, orderActionOnPoints i (E 0 k) (P.map X (u k).1 x₀), by
    have h1 : P.map X (Ideal.Quotient.mkₐ S I) (∑ k, orderActionOnPoints i (E 0 k) (P.map X (u k).1 x₀)) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_act, red_of i E x₀ ε K hM hR I hε _ (u k).2]
      exact map_zero _
    exact ⟨h1, (hP _ h1).2 (sum_K i E x₀ ε K hM hR hε hadd h0 fun k => (u k).1)⟩⟩
  left_inv x := by
    apply Subtype.ext
    have hx := (hP _ x.2.1).1 x.2.2
    show ∑ k, orderActionOnPoints i (E 0 k) (P.map X (uOf i E x₀ K hM hR hx k) x₀) = x.1
    have hs : ∀ k, orderActionOnPoints i (E 0 k) (P.map X (uOf i E x₀ K hM hR hx k) x₀) = orderActionOnPoints i (E k k) x.1 := fun k => by
      rw [uOf_spec, (hM T x.1 hx).2.1, if_pos rfl]
    rw [Finset.sum_congr rfl fun k _ => hs k]
    exact (hM T x.1 hx).2.2
  right_inv u := by
    funext k
    apply Subtype.ext
    refine (hR T (P.map X (u k).1 x₀)).2 _ _ ?_
    rw [uOf_spec]
    show orderActionOnPoints i (E k 0) (∑ m, orderActionOnPoints i (E 0 m) (P.map X (u m).1 x₀)) = _
    refine (map_sum (Hom.app (End.h (i (E k 0))) _) _ _).trans ?_
    show ∑ m, orderActionOnPoints i (E k 0) (orderActionOnPoints i (E 0 m) (P.map X (u m).1 x₀)) = _
    have hk : ∀ m, K T (P.map X (u m).1 x₀) ∧ orderActionOnPoints i (E 0 0) (P.map X (u m).1 x₀) = P.map X (u m).1 x₀ :=
      fun m => (hR T (P.map X (u m).1 x₀)).1.2 ⟨(u m).1, rfl⟩
    rw [Finset.sum_eq_single k (fun m _ hm => by rw [(hM T _ (hk m).1).2.1, if_neg hm]) (by simp)]
    rw [(hM T _ (hk k).1).2.1, if_pos rfl, (hk k).2]

end
end ReciprocityAssembly.TorsionPointsEquiv
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS NumberField
open scoped Classical TensorProduct
noncomputable section
namespace ReciprocityAssembly.ReductionMarkingHom
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel TrivSqZeroExt IsLocalRing NearbyCycles.IsogenyKernelPoints ReciprocityAssembly.TorsionPointsEquiv
attribute [local instance] opMod opMod_central

section
variable {S R O : Type} [CommRing S] [CommRing R] [Ring O] (ι : S →+* R) {g : ℕ} {X : AbS S g} (i : O →+* End X)
  {N : ℕ} [NeZero N]
  (E : Fin N → Fin N → O) {A : Type} [CommRing A] [Algebra S A] (x₀ : X.P A) (ε : A →ₐ[S] S)
  (K : ∀ (T : Type) [CommRing T] [Algebra S T], X.P T → Prop)

theorem red_iff (Mod : Type) [AddCommGroup Mod] [Module R Mod] (z : TrivSqZeroExt R Mod) (s : S) :
    letI := sqZeroExtAlgebraAlong ι Mod; z - algebraMap S (TrivSqZeroExt R Mod) s ∈ IZ R Mod ↔ z.fst = ι s := by
  letI := sqZeroExtAlgebraAlong ι Mod
  rw [mem_sqZeroIdeal_iff, fst_sub, sub_eq_zero]
  exact Iff.rfl

def homE (Mod : Type) [AddCommGroup Mod] [Module R Mod] : letI := sqZeroExtAlgebraAlong ι Mod;
    {u : A →ₐ[S] TrivSqZeroExt R Mod // ∀ a, u a - algebraMap S (TrivSqZeroExt R Mod) (ε a) ∈ IZ R Mod} ≃ SquareZeroLiftsOfAugmentation ι ε Mod :=
  letI := sqZeroExtAlgebraAlong ι Mod
  Equiv.subtypeEquivRight fun u => forall_congr' fun a => red_iff ι Mod (u a) (ε a)

theorem gen
    (hM : ∀ (T : Type) [CommRing T] [Algebra S T] (x : X.P T), K T x →
    (∀ b, K T (orderActionOnPoints i b x)) ∧
    (∀ a a' m m', orderActionOnPoints i (E a a') (orderActionOnPoints i (E m m') x) = if m' = a then orderActionOnPoints i (E m a') x else 0) ∧
    ∑ a, orderActionOnPoints i (E a a) x = x)
    (hR : IsRepr X (fun T _ _ y => K T y ∧ orderActionOnPoints i (E 0 0) y = y) A x₀) (hε : P.map X ε x₀ = 0)
    (hadd : ∀ (T : Type) [CommRing T] [Algebra S T] (x y : X.P T), K T x → K T y → K T (x + y))
    (h0 : ∀ (T : Type) [CommRing T] [Algebra S T], K T 0) {g' : ℕ} {Y : AbS S g'} (φ : Hom X Y) (b : End X) (c0 : S)
    (hP : ∀ (Mod : Type) [AddCommGroup Mod] [Module R Mod], letI := sqZeroExtAlgebraAlong ι Mod
      ∀ x : X.P (TrivSqZeroExt R Mod), P.map X (Ideal.Quotient.mkₐ S (IZ R Mod)) x = 0 →
      ((Hom.app φ _ x = 0 ∧ Hom.app (End.h b) _ x = P.map X (σZ ι Mod (ι c0)) x) ↔ K _ x)) :
    ∃ Ψ : ∀ (Mod : Type) [AddCommGroup Mod] [Module R Mod], FirstOrderKernelPoints ι Mod φ b c0 ≃ (Fin N → SquareZeroLiftsOfAugmentation ι ε Mod),
    ∀ (Mod Mod' : Type) [AddCommGroup Mod] [Module R Mod] [AddCommGroup Mod'] [Module R Mod'] (h : Mod →ₗ[R] Mod')
      (a : FirstOrderKernelPoints ι Mod φ b c0) (a' : FirstOrderKernelPoints ι Mod' φ b c0),
      (letI := sqZeroExtAlgebraAlong ι Mod; letI := sqZeroExtAlgebraAlong ι Mod'; a'.1 = P.map X (mapZ ι Mod h) a.1) →
      ∀ k z, (Ψ Mod' a' k).1 z = TrivSqZeroExt.map h ((Ψ Mod a k).1 z) := by
  refine ⟨fun Mod _ _ => letI := sqZeroExtAlgebraAlong ι Mod
    (ptsEquiv i E x₀ ε K hM hR (IZ R Mod) hε _ (hP Mod) (hadd _) (h0 _)).trans
      (Equiv.arrowCongr (Equiv.refl _) (homE ι ε Mod)), ?_⟩
  intro Mod Mod' _ _ _ _ h a a' hab k z
  letI := sqZeroExtAlgebraAlong ι Mod; letI := sqZeroExtAlgebraAlong ι Mod'
  have ka := (hP Mod a.1 a.2.1).1 a.2.2
  have ka' := (hP Mod' a'.1 a'.2.1).1 a'.2.2
  have e : uOf i E x₀ K hM hR ka' k = (mapZ ι Mod h).comp (uOf i E x₀ K hM hR ka k) := by
    refine (hR _ 0).2 _ _ ?_
    rw [← UnitaryShimuraModels.ReductionValuativeLifting.P_map_comp, uOf_spec, uOf_spec, map_act, ← hab]
  exact congrArg (fun f : A →ₐ[S] TrivSqZeroExt R Mod' => f z) e
end

variable [Rank]
theorem natG : NatG := by
  intro ma pk c ν B p p' M M' φ j E A _ _ x₀ ε h4 hb hMU hR hε
  refine gen B.inc M.u.i E x₀ ε (KernelPrimaryTorsion c.l M.u.i φ j) (ma _ _ _ c.l j E _ _ _ _ _ φ hMU h4) hR hε ?_ ?_ φ _ _
    (pk c B p p' M M' φ j hb)
  · intro T _ _ x y hx hy
    refine ⟨by rw [map_add, hx.1, hy.1, add_zero], ?_, ?_⟩
    · exact (map_add _ x y).trans (by rw [show Hom.app _ _ x = 0 from hx.2.1, show Hom.app _ _ y = 0 from hy.2.1, add_zero])
    · rw [smul_add, hx.2.2, hy.2.2, add_zero]
  · intro T _ _
    exact ⟨map_zero _, map_zero _, smul_zero _⟩
end ReciprocityAssembly.ReductionMarkingHom
end
end
