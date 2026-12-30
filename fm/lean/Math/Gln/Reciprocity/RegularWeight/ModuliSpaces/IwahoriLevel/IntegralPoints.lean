import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyKernels.KernelSpecialisation
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.MonogenicCotangent
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.FiniteAlgebras
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.LieDeterminantKernel
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.FirstOrderPoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.IntegralEchelonForm
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriLevel.TorsionSections
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.LieFrames
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.Charts
import Gln.Reciprocity.RegularWeight.AbelianVarieties.HeckeIsogenies.IsogenyPoints
import Mathlib
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriLevel.ConnectedLines
import Gln.Reciprocity.RegularWeight.AbelianVarieties.HeckeIsogenies.UniformizerIsogeny
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.HeckeMapsAndModels
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriLevel.TwistedReductionFrobenius
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.ParabolicSubgroup
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.DoubleCosets.AbstractCosetCount
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.RealValuation
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory AlgebraicGeometry UnitaryShimuraModels UnitaryShimuraModels.AbS NumberField
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
namespace NearbyCycles.IsogenyKernelPoints
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel TrivSqZeroExt IsLocalRing
attribute [local instance] opMod opMod_central

section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w) [NeZero D.N]

def firstColumnMatrix {D : Dat k} [NeZero D.N] (y : Fin D.N → Kw w) : Matrix (Fin D.N) (Fin D.N) (Kw w) :=
  Matrix.of fun i j => if j = 0 then y i else 0

theorem col_eq (y : Fin D.N → Kw w) : l.col y = l.ι (firstColumnMatrix y) := rfl

theorem col_sub' (y y' : Fin D.N → Kw w) : l.col (y - y') = l.col y - l.col y' := by
  rw [col_eq, col_eq, col_eq, ← map_sub]; congr 1; ext i j; by_cases h : j = 0 <;> simp [firstColumnMatrix, h]

theorem col_mem' (y : Fin D.N → Kw w) : l.col y ∈ D.Λ ↔ IntV y := by
  rw [col_eq, l.ι_mem]
  refine ⟨fun h i => by simpa [firstColumnMatrix] using h i 0, fun h i j => ?_⟩
  by_cases hj : j = 0
  · simpa [firstColumnMatrix, hj] using h i
  · simp [firstColumnMatrix, hj]

theorem mul_single0 (Y : Matrix (Fin D.N) (Fin D.N) (Kw w)) : Y * Matrix.single 0 0 1 = firstColumnMatrix fun i => Y i 0 := by
  ext i j
  by_cases h : j = 0
  · subst h; simp [firstColumnMatrix, Matrix.mul_single_apply_same]
  · simp [firstColumnMatrix, h, Matrix.mul_single_apply_of_ne]

theorem sm_of_intM_smul {j : ℕ} {a : Kw w} (ha : WithZero.exp (-j : ℤ) ≤ Valued.v a) {Y : Matrix (Fin D.N) (Fin D.N) (Kw w)}
    (h : IsIntegralMatrix₅ (a • Y)) : FiniteAlgebraDimension.EntriesValuationLE (WithZero.exp (j : ℤ)) Y := fun i i' => by
  have h1 := h i i'
  rw [Matrix.smul_apply, smul_eq_mul, map_mul] at h1
  have h2 : WithZero.exp (-j : ℤ) * Valued.v (Y i i') ≤ 1 := (mul_le_mul_left ha _).trans h1
  have h3 := mul_le_mul_right h2 (WithZero.exp (j : ℤ))
  rwa [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul, mul_one] at h3

theorem int_mul {j : ℕ} {Y Z : Matrix (Fin D.N) (Fin D.N) (Kw w)} (hY : FiniteAlgebraDimension.EntriesValuationLE (WithZero.exp (j : ℤ)) Y)
    (hZ : FiniteAlgebraDimension.EntriesValuationLE (WithZero.exp (-j : ℤ)) Z) : l.ι (Y * Z) ∈ D.Λ := by
  have h := hY.mul hZ
  rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero] at h
  exact (l.ι_mem _).2 h

theorem smul_mem_lattice_of_sm_of_pj {j : ℕ} {Y : Matrix (Fin D.N) (Fin D.N) (Kw w)} (hY : FiniteAlgebraDimension.EntriesValuationLE (WithZero.exp (j : ℤ)) Y) {b : D.O}
    (hb : FiniteAlgebraDimension.MemPowerPairIdeal l j b) : b • l.ι Y ∈ D.Λ := by
  rw [← l.ι_lin]; exact int_mul l hY ((l.ρ_ker j b).2 hb)

theorem unit_col {j : ℕ} {Y : Matrix (Fin D.N) (Fin D.N) (Kw w)} (hY : FiniteAlgebraDimension.EntriesValuationLE (WithZero.exp (j : ℤ)) Y)
    {E : Fin D.N → Fin D.N → D.O} (hE : IsMatrixUnitsModPower l j E) : E 0 0 • l.ι Y - l.col (fun i => Y i 0) ∈ D.Λ := by
  rw [← l.ι_lin, col_eq, ← mul_single0, ← map_sub, ← mul_sub]
  exact int_mul l hY (hE 0 0)

theorem of_b₀ {j : ℕ} {Y : Matrix (Fin D.N) (Fin D.N) (Kw w)} (h : (l.b₀ : D.O) ^ j • l.ι Y ∈ D.Λ) :
    FiniteAlgebraDimension.EntriesValuationLE (WithZero.exp (j : ℤ)) Y := by
  rw [← l.ι_lin, l.ι_mem, ← SubmonoidClass.coe_pow, l.ρ_cen, Matrix.scalar_apply, ← Matrix.smul_eq_mul_diagonal] at h
  refine sm_of_intM_smul (le_of_eq ?_) h
  rw [map_pow, map_pow, map_pow, l.b₀_val, ← WithZero.exp_nsmul]; simp
end

section
variable (c : Ctx) {B : c.B} {p : c.P} (M : c.M B p)

theorem gen_pt : ∃ γ : M.u.X.Pt (spm B.inc) →+ p.X.P c.Ω, Function.Injective γ ∧
    (∀ y z, IsIntegralExtensionPoint c M y z ↔ γ z = p.μ.η y) ∧ ∀ b z, γ (orderActionOnPoints M.u.i b z) = orderActionOnPoints p.i b (γ z) := by
  have o := bcPt_holds B.O c.Ω B.O.subtype _ M.u.X p.X M.gA M.bc (Sp c.Ω) (spm (algebraMap c.Ω c.Ω))
  obtain ⟨e, he⟩ := o
  have hc : spm c.𝒪.subtype ≫ spm B.inc = spm (algebraMap c.Ω c.Ω) ≫ spm B.O.subtype := by
    simp only [spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x
    exact B.inc_val x
  let γ : M.u.X.Pt (spm B.inc) →+ p.X.P c.Ω := e.symm.toAddMonoidHom.comp (Pt.res M.u.X (spm c.𝒪.subtype) hc)
  have hγ : ∀ z, (γ z).1 ≫ M.gA = spm c.𝒪.subtype ≫ z.1 := fun z =>
    (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
  refine ⟨γ, fun z z' h => ?_, fun y z => ⟨fun h => UnitaryAlgebraSetting.pt_ext M.bc ((hγ z).trans h), fun h => ?_⟩, fun b z => ?_⟩
  · haveI := M.u.X.bundle.proper
    haveI : IsDominant (spm c.𝒪.subtype) := ZeroSectionValuation.dom _ Subtype.val_injective
    apply Subtype.ext
    exact ext_of_isDominant_of_isSeparated M.u.X.f (by rw [z.2, z'.2]) (spm c.𝒪.subtype)
      ((hγ z).symm.trans ((congrArg (fun x : p.X.P c.Ω => x.1 ≫ M.gA) h).trans (hγ z')))
  · exact (hγ z).symm.trans (congrArg (fun x : p.X.P c.Ω => x.1 ≫ M.gA) h)
  · refine UnitaryAlgebraSetting.pt_ext M.bc ((hγ _).trans ?_)
    rw [Hom.app_val, Hom.app_val, Category.assoc, M.lin, ← Category.assoc, ← Category.assoc, hγ]

theorem col_pts {p' : c.P} (M' : c.M B p') (φ : Hom M.u.X M'.u.X) (j : ℕ) (E : Fin c.D.N → Fin c.D.N → c.D.O)
    (hb : Big (D := c.D) c.w φ j) (hE : IsMatrixUnitsModPower c.l j E) (F : Finset (Fin c.D.N → Kw c.w))
    (h6 : ∀ y ∈ F, ∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) (h7 : ∀ y ∈ F, ∀ y' ∈ F, IntV (y - y') → y = y')
    (h8 : ∀ y, (∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) → ∃ y' ∈ F, IntV (y - y')) :
    ∃ z : (Fin c.D.N → Kw c.w) → M.u.X.Pt (spm B.inc), (∀ y, IsIntegralExtensionPoint c M (c.l.col y) (z y)) ∧
      (∀ y, c.l.col y ∈ c.D.Λ → z y = 0) ∧
      (∀ y ∈ F, (Hom.app φ _ (z y) = 0 ∧ Loc.Tor c.l M.u.i j (z y)) ∧ orderActionOnPoints M.u.i (E 0 0) (z y) = z y) ∧
      (∀ y ∈ F, ∀ y' ∈ F, z y = z y' → y = y') ∧
      ∀ x : M.u.X.Pt (spm B.inc), (Hom.app φ _ x = 0 ∧ Loc.Tor c.l M.u.i j x) ∧ orderActionOnPoints M.u.i (E 0 0) x = x →
        ∃ y ∈ F, x = z y := by
  have o := gen_pt c M
  obtain ⟨γ, hi, hP, hl⟩ := o
  choose z hz using fun y : Fin c.D.N → Kw c.w => ZeroSectionValuation.exists_isIntegralExtensionPoint c M (c.l.col y)
  have hg : ∀ y, γ (z y) = p.μ.η (c.l.col y) := fun y => (hP _ _).1 (hz y)
  have heq : ∀ y y' : c.D.V, p.μ.η y = p.μ.η y' ↔ y - y' ∈ c.D.Λ := fun y y' => by
    rw [← p.μ.ker, map_sub, sub_eq_zero]
  obtain ⟨ψ, n, hn, hψ, hv⟩ := hb
  refine ⟨z, hz, fun y hy => hi ?_, fun y hy => ?_, fun y hy y' hy' h => ?_, fun x hx => ?_⟩
  · rw [hg, map_zero]; exact (p.μ.ker _).2 hy
  · have h0 := h6 y hy _ (hz y)
    have h1 : n • z y = 0 := by
      rw [← Hom.app_nsmul_id, ← hψ, Hom.comp_app, h0, map_zero]
    have h2 : n • c.l.col y ∈ c.D.Λ := by
      rw [← p.μ.ker, map_nsmul, ← hg, ← map_nsmul, h1, map_zero]
    have h3 : FiniteAlgebraDimension.EntriesValuationLE (WithZero.exp (j : ℤ)) (firstColumnMatrix y) := by
      rw [col_eq, ← map_nsmul, c.l.ι_mem, ← Nat.cast_smul_eq_nsmul (Kw c.w)] at h2
      exact sm_of_intM_smul hv h2
    have h4 : ∀ b, FiniteAlgebraDimension.MemPowerPairIdeal c.l j b → orderActionOnPoints M.u.i b (z y) = 0 := fun b hb => hi (by
      rw [hl, hg, ← p.μ.lin, map_zero, p.μ.ker]; exact smul_mem_lattice_of_sm_of_pj c.l h3 hb)
    refine ⟨⟨h0, h4 _ ⟨1, 0, by simp⟩, ?_⟩, hi ?_⟩
    · rw [← FiniteSubgroupOrder.orderActionOnPoints_natCast_apply M.u.i]; exact h4 _ ⟨0, 1, by simp⟩
    · rw [hl, hg, ← p.μ.lin, heq]
      have h5 := unit_col c.l h3 hE
      have e5 : (fun i => firstColumnMatrix y i 0) = y := funext fun i => by simp [firstColumnMatrix]
      rwa [e5] at h5
  · refine h7 y hy y' hy' ((col_mem' c.l _).1 ?_)
    rw [col_sub', ← heq, ← hg, ← hg, h]
  · obtain ⟨⟨h0, h1, h2⟩, h3⟩ := hx
    have o2 := p.μ.surj (γ x) (c.l.p ^ j) (pow_pos c.l.prime.pos j) (by rw [← map_nsmul, h2, map_zero])
    obtain ⟨v, hv'⟩ := o2
    have k1 : (c.l.b₀ : c.D.O) ^ j • v ∈ c.D.Λ := by
      rw [← p.μ.ker, p.μ.lin, hv', ← hl, h1, map_zero]
    have k2 : c.l.p ^ j • v ∈ c.D.Λ := by
      rw [← p.μ.ker, map_nsmul, hv', ← map_nsmul, h2, map_zero]
    have k3 : E 0 0 • v - v ∈ c.D.Λ := by rw [← heq, p.μ.lin, hv', ← hl, h3]
    have o3 := c.l.ι_range v ⟨j, k1, k2⟩
    obtain ⟨Y, hY⟩ := o3
    have k4 : (c.l.b₀ : c.D.O) ^ j • c.l.ι Y ∈ c.D.Λ := by
      have := c.D.Λ.sub_mem k1 (c.D.Λ.smul_mem ((c.l.b₀ : c.D.O) ^ j) hY)
      rwa [smul_sub, sub_sub_cancel] at this
    have k5 := unit_col c.l (of_b₀ c.l k4) hE
    have k6 : v - c.l.col (fun i => Y i 0) ∈ c.D.Λ := by
      have := c.D.Λ.add_mem (c.D.Λ.sub_mem (c.D.Λ.smul_mem (E 0 0) hY) k3) k5
      rw [smul_sub] at this
      convert this using 1
      abel
    have k7 : x = z fun i => Y i 0 := hi (by rw [hg, ← hv', heq]; exact k6)
    have o4 := h8 (fun i => Y i 0) fun z' hz' => by
      rw [ZeroSectionValuation.integral_point_unique c B p M _ z' _ hz' (hz _), ← k7]; exact h0
    obtain ⟨y', hy', hy''⟩ := o4
    refine ⟨y', hy', k7.trans (hi ?_)⟩
    rw [hg, hg, heq, ← col_sub', col_mem']
    exact hy''
end
end NearbyCycles.IsogenyKernelPoints
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory AlgebraicGeometry UnitaryShimuraModels UnitaryShimuraModels.AbS NumberField
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
namespace NearbyCycles.IsogenyKernelPoints
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel TrivSqZeroExt IsLocalRing
attribute [local instance] opMod opMod_central

section
variable {S : Type} [CommRing S] {g : ℕ} {X : AbS S g}
  {Q : ∀ (T : Type) [CommRing T] [Algebra S T], X.P T → Prop} {A : Type} [CommRing A] [Algebra S A] {x₀ : X.P A}

theorem rep_cong (hR : IsRepr X Q A x₀) (ε : A →ₐ[S] S) (hε : P.map X ε x₀ = 0) (T : Type) [CommRing T] [Algebra S T]
    (h : A →ₐ[S] T) (I : Ideal T) :
    P.map X (Ideal.Quotient.mkₐ S I) (P.map X h x₀) = 0 ↔ ∀ a, h a - algebraMap S T (ε a) ∈ I := by
  have e0 : P.map X (((Ideal.Quotient.mkₐ S I).comp (Algebra.ofId S T)).comp ε) x₀ = 0 := by
    rw [← FiniteSubgroupOrder.pmap_comp, hε, map_zero]
  rw [FiniteSubgroupOrder.pmap_comp, ← e0]
  refine ⟨fun H a => Ideal.Quotient.eq.1 (AlgHom.congr_fun ((hR _ 0).2 _ _ H) a), fun H => ?_⟩
  have : (Ideal.Quotient.mkₐ S I).comp h = ((Ideal.Quotient.mkₐ S I).comp (Algebra.ofId S T)).comp ε :=
    AlgHom.ext fun a => Ideal.Quotient.eq.2 (H a)
  rw [this]

theorem cong_iff (T : Type) [CommRing T] [Algebra S T] (I : Ideal T) (z : X.P T) :
    spm (Ideal.Quotient.mk I) ≫ z.1 = spm (Ideal.Quotient.mk I) ≫ (0 : X.P T).1 ↔
      P.map X (Ideal.Quotient.mkₐ S I) z = 0 := by
  rw [← map_zero (P.map X (Ideal.Quotient.mkₐ S I))]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
end

theorem sp_eq_zero_of_residue_eq_zero (c : Ctx) {B : c.B} {p : c.P} (M : c.M B p) (y : c.D.V) (z : M.u.X.Pt (spm B.inc)) (hz : IsIntegralExtensionPoint c M y z)
    (h : spm (residue c.𝒪) ≫ z.1 = spm (residue c.𝒪) ≫ (0 : M.u.X.Pt (spm B.inc)).1) : M.sp y = 0 := by
  have o := M.specialisation_spec y
  obtain ⟨z', h1, h2, h3⟩ := o
  have e : z = ⟨z', h1⟩ := ZeroSectionValuation.integral_point_unique c B p M y _ _ hz h2
  subst e
  have g0 : spm (residue c.𝒪) ≫ (0 : M.u.X.Pt (spm B.inc)).1 = (0 : M.v.X.P c.κ).1 ≫ M.gv := by
    rw [IwahoriModel.ZeroSectionBaseChange.zero_bc' M.bcv.1, IwahoriModel.ZeroSectionBaseChange.zero_v M.u.X (spm B.inc), IwahoriModel.ZeroSectionBaseChange.zero_v M.u.X (_ ≫ _), ← Category.assoc]
    congr 1
    simp only [spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact UnitaryAlgebraSetting.pt_ext M.bcv.1 (h3.symm.trans (h.trans g0))

theorem ptsG_holds : PtsG := by
  intro c ν B p p' M M' φ j E A _ _ x₀ ε hl hb hE hR hε F P₀ hν hP h6 h7 h8
  have o := col_pts c M M' φ j E hb hE F h6 h7 h8
  obtain ⟨z, hz, hz0, hG, hinj, hsur⟩ := o
  letI : Algebra B.O c.𝒪 := B.inc.toAlgebra
  have o2 : ∀ y, ∃ h : A →ₐ[B.O] c.𝒪, y ∈ F → P.map M.u.X h x₀ = z y := fun y => by
    by_cases hy : y ∈ F
    · obtain ⟨h, hh⟩ := (hR c.𝒪 (z y)).1.1 (hG y hy)
      exact ⟨h, fun _ => hh⟩
    · exact ⟨(Algebra.ofId B.O c.𝒪).comp ε, fun h => absurd h hy⟩
  choose u hu using o2
  have hc : ∀ y ∈ F, ∀ I : Ideal c.𝒪, (spm (Ideal.Quotient.mk I) ≫ (z y).1 =
      spm (Ideal.Quotient.mk I) ≫ (0 : M.u.X.Pt (spm B.inc)).1 ↔ ∀ a, u y a - B.inc (ε a) ∈ I) := fun y hy I => by
    refine (cong_iff (X := M.u.X) c.𝒪 I (z y)).trans ?_
    rw [← hu y hy]
    exact rep_cong hR ε hε c.𝒪 (u y) I
  have hzv : ∀ y ∈ F, zv c ν M (c.l.col y) = sSup {r : ℝ | 0 ≤ r ∧ ∀ a, u y a - B.inc (ε a) ∈ Iν c ν r} := fun y hy =>
    congrArg sSup (Set.ext fun r => and_congr_right fun _ => ⟨fun H => (hc y hy _).1 (H _ (hz y)),
      fun H z' hz' => ZeroSectionValuation.integral_point_unique c B p M _ _ _ (hz y) hz' ▸ (hc y hy _).2 H⟩)
  refine ⟨fun y => (u y).toRingHom, ⟨fun y hy => ?_, fun y hy y' hy' h => ?_, fun v hv => ?_⟩, fun y hy _ => hzv y hy⟩
  · obtain ⟨hy, hpos⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
    rw [hzv y hy] at hpos
    refine Finset.mem_coe.2 ((hP _).2 ⟨(u y).comp_algebraMap, ?_, fun h => ?_⟩)
    · by_contra hn
      refine absurd hpos (not_lt.2 (Real.sSup_nonpos fun r hr => not_lt.1 fun h0 => hn fun a => ?_))
      exact IwahoriModel.ZeroSectionBaseChange.Iν_le_max hν h0 (hr.2 a)
    · refine absurd hpos (not_lt.2 (le_of_eq (Real.sSup_of_not_bddAbove ?_)))
      rintro ⟨b, hb'⟩
      have h1 : max b 0 + 1 ≤ b := hb' ⟨by positivity, fun a => by
        rw [show u y a = B.inc (ε a) from RingHom.congr_fun h a, sub_self]; exact zero_mem _⟩
      linarith [le_max_left b 0]
  · obtain ⟨hy, -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
    obtain ⟨hy', -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy')
    have e : u y = u y' := AlgHom.ext fun a => RingHom.congr_fun h a
    exact hinj y hy y' hy' ((hu y hy).symm.trans (e ▸ hu y' hy'))
  · obtain ⟨v1, v2, v3⟩ := (hP v).1 (Finset.mem_coe.1 hv)
    let h : A →ₐ[B.O] c.𝒪 := { v with commutes' := fun s => RingHom.congr_fun v1 s }
    have o3 := hsur (P.map M.u.X h x₀) ((hR c.𝒪 _).1.2 ⟨h, rfl⟩)
    obtain ⟨y, hy, hy'⟩ := o3
    have e : u y = h := (hR c.𝒪 0).2 _ _ ((hu y hy).trans hy'.symm)
    have e' : ∀ a, u y a = v a := fun a => AlgHom.congr_fun e a
    refine ⟨y, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hy, ?_⟩), RingHom.ext e'⟩
    have hΛ : c.l.col y ∉ c.D.Λ := fun h0 => v3 (RingHom.ext fun a => by
      have h1 := (hc y hy ⊥).1 (by rw [hz0 y h0]) a
      rw [Ideal.mem_bot, sub_eq_zero, e'] at h1
      exact h1)
    refine (IwahoriModel.zeroSectionValuationPos_holds c ν B p M _ hν hΛ).2.2 (sp_eq_zero_of_residue_eq_zero c M _ _ (hz y) ((hc y hy (maximalIdeal c.𝒪)).2 fun a => ?_))
    rw [e']; exact v2 a
end NearbyCycles.IsogenyKernelPoints
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory AlgebraicGeometry UnitaryShimuraModels UnitaryShimuraModels.AbS NumberField
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
namespace NearbyCycles.IsogenyKernelPoints
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel TrivSqZeroExt IsLocalRing

theorem units_of_mu {k : Type} [Field k] [NumberField k] {D : Dat k} [NeZero D.N] {w : FinitePlace₂ k} (l : Loc D w) (n : ℕ)
    (u : Fin D.N → Fin D.N → D.O) (hu : IsMatrixUnitsModPower l n u) : FiniteAlgebraDimension.Units l n (u 0 0) (fun a => u a 0) (fun a => u 0 a) := by
  have key : ∀ a b c d, FiniteAlgebraDimension.EntriesValuationLE (WithZero.exp (-n : ℤ)) ((l.ρ (u c d * u a b)).unop -
      Matrix.single a b 1 * Matrix.single c d 1) := fun a b c d => by
    rw [map_mul, MulOpposite.unop_mul]
    exact FiniteAlgebraDimension.EntriesValuationLE.mul_sub (hu a b) (hu c d) (FiniteAlgebraDimension.smoothnessCriterion_single _ _) (l.ρ_int _)
  refine ⟨fun a b => (l.ρ_ker n _).1 ?_, (l.ρ_ker n _).1 ?_⟩
  · have := key 0 b a 0
    by_cases h : a = b
    · subst h
      rw [Matrix.single_mul_single_same, mul_one] at this
      intro i j
      have h2 := Valued.v.map_sub_le (this i j) (hu 0 0 i j)
      simpa using h2
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm h)] at this
      simpa [h, FiniteAlgebraDimension.EntriesValuationLE] using this
  · have e : (l.ρ (∑ a, u 0 a * u a 0 - 1)).unop = ∑ a, ((l.ρ (u 0 a * u a 0)).unop -
        Matrix.single a 0 1 * Matrix.single 0 a 1) := by
      simp only [Matrix.single_mul_single_same, mul_one, Finset.sum_sub_distrib, Matrix.sum_single_one, map_sub,
        map_sum, map_one, MulOpposite.unop_sub, MulOpposite.unop_one, Finset.unop_sum]
    intro i j
    rw [e, Matrix.sum_apply]
    exact Valued.v.map_sum_le fun a _ => key a 0 0 a i j

theorem line_pts {k : Type} [Field k] [NumberField k] {D : Dat k} [NeZero D.N] {w : FinitePlace₂ k} (l : Loc D w)
    {κ : Type} [Field κ] {s : 𝓞 k →+* κ} {X : AbS κ D.g} {ι : D.O →+* End X} (hs : l.LiesOverPlace₃ s) (hK : KottwitzCondition₂ D s X ι) (j : ℕ)
    (E : Fin D.N → Fin D.N → D.O) (hE : IsMatrixUnitsModPower l j E) : ∃ g : κ → X.P (DualNumber κ),
      (∀ a b, g (a * b) = P.map X (FiniteAlgebraDimension.sc a) (g b)) ∧ ∀ x : X.P (DualNumber κ), P.map X (fstHom κ κ κ) x = 0 →
        Loc.Tor l ι j x → orderActionOnPoints ι (E 0 0) x = x → ∃ a, x = g a := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨fun _ => 0, fun _ _ => (map_zero _).symm, fun x _ h _ => ⟨0, by simpa using h.2⟩⟩
  obtain ⟨d, Dv, hD, -⟩ := id hK
  obtain ⟨v₀, -, -, -, hv⟩ := FiniteAlgebraDimension.lie_line l hs hK hD hj (units_of_mu l j E hE)
  refine ⟨fun a => FiniteAlgebraDimension.tv d (a • v₀), fun a b => (congrArg _ (mul_smul a b v₀)).trans (FiniteAlgebraDimension.tangentVector_smul d a _), fun x h0 h1 h2 => ?_⟩
  obtain ⟨v, rfl⟩ := (FiniteAlgebraDimension.exists_tv_eq_iff_map_fst_eq_zero d x).2 h0
  have h3 : FiniteAlgebraDimension.ac ι _ ((l.π : D.O) ^ j) (FiniteAlgebraDimension.tv d v) = 0 := FiniteAlgebraDimension.pi_pow (a := FiniteAlgebraDimension.ac ι _) h1
  have h4 : Dv ((l.π : D.O) ^ j) v = 0 :=
    FiniteAlgebraDimension.tangentVector_injective d (((FiniteAlgebraDimension.app_tv_eq_tv_of_isD (hD _) v).symm.trans h3).trans (map_zero _).symm)
  obtain ⟨a, ha⟩ := hv v (FiniteAlgebraDimension.lie_pow l hs j v h4) (FiniteAlgebraDimension.tangentVector_injective d ((FiniteAlgebraDimension.app_tv_eq_tv_of_isD (hD _) v).symm.trans h2))
  exact ⟨a, congrArg _ ha⟩

theorem tan_core (c : Ctx) {B : c.B} {p p' : c.P} (M : c.M B p) (M' : c.M B p') (φ : Hom M.u.X M'.u.X) (j : ℕ)
    (E : Fin c.D.N → Fin c.D.N → c.D.O) (A : Type) [CommRing A] [Algebra B.O A] (x₀ : M.u.X.P A) (ε : A →ₐ[B.O] B.O)
    (hE : IsMatrixUnitsModPower c.l j E) (hR : IsRepr M.u.X (G1 c.l M.u.i φ j (E 0 0)) A x₀) (hε : P.map M.u.X ε x₀ = 0)
    (δ : Fin 2 → (A →+ c.κ))
    (h1 : ∀ i a b, δ i (a * b) = residue c.𝒪 (B.inc (ε a)) * δ i b + residue c.𝒪 (B.inc (ε b)) * δ i a)
    (h2 : ∀ i s, δ i (algebraMap B.O A s) = 0) : ∃ t : Fin 2 → c.κ, t ≠ 0 ∧ ∀ a, ∑ i, t i * δ i a = 0 := by
  let r : B.O →+* c.κ := (residue c.𝒪).comp B.inc
  have hs : c.l.LiesOverPlace₃ (r.comp B.s₀) := fun x hx => by
    have : r (B.s₀ x) = 0 := (residue_eq_zero_iff _).2 (by
      rw [← RingHom.comp_apply, B.s_eq]; exact c.ov x hx)
    rw [RingHom.comp_apply, this]; exact zero_mem _
  have hK : KottwitzCondition₂ c.D (r.comp B.s₀) M.v.X M.v.i :=
    ((moduliObjectBaseChange_of_homBaseChange bcEx_holds bcHom_holds c.k c.D B.O c.κ r).2.2 M.u.X M.v.X M.gv M.u.i M.v.i M.bcv.1 M.bcv.2.1).1 B.s₀
      (unit_of_notMem c B _ c.l.dis_notMem) M.kott
  have o := line_pts c.l hs hK j E hE
  obtain ⟨g, hg, hl⟩ := o
  let _ : Algebra B.O (DualNumber c.κ) := ((algebraMap c.κ (DualNumber c.κ)).comp r).toAlgebra
  let _ : Algebra B.O c.κ := r.toAlgebra
  let u : Fin 2 → (A →ₐ[B.O] DualNumber c.κ) := fun i =>
    { toFun := fun a => inl (r (ε a)) + inr (δ i a)
      map_one' := by
        have := h2 i 1
        rw [map_one] at this
        ext <;> simp [this]
      map_mul' := fun a b => by ext <;> simp [h1, r, mul_comm]
      map_zero' := by ext <;> simp
      map_add' := fun a b => by ext <;> simp
      commutes' := fun s => by ext <;> simp [h2, RingHom.algebraMap_toAlgebra, TrivSqZeroExt.algebraMap_eq_inl] }
  have hu : ∀ i a, (u i a).snd = δ i a := fun i a => by simp [u]
  have hu' : ∀ i a, (u i a).fst = r (ε a) := fun i a => by simp [u]
  have o2 := bcPt_holds B.O c.κ r _ M.u.X M.v.X M.gv M.bcv.1 (Sp (DualNumber c.κ)) (spm (algebraMap c.κ (DualNumber c.κ)))
  obtain ⟨e, he⟩ := o2
  have hc : 𝟙 _ ≫ spm (algebraMap B.O (DualNumber c.κ)) = spm (algebraMap c.κ (DualNumber c.κ)) ≫ spm r := by
    rw [Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let γ : M.u.X.P (DualNumber c.κ) →+ M.v.X.P (DualNumber c.κ) :=
    e.symm.toAddMonoidHom.comp (Pt.res M.u.X (𝟙 _) hc)
  have hγ : ∀ z, (γ z).1 ≫ M.gv = z.1 := fun z =>
    (he _).symm.trans ((congrArg Subtype.val (e.apply_symm_apply _)).trans (Category.id_comp _))
  have hl' : ∀ b z, γ (orderActionOnPoints M.u.i b z) = orderActionOnPoints M.v.i b (γ z) := fun b z => by
    refine UnitaryAlgebraSetting.pt_ext M.bcv.1 ((hγ _).trans ?_)
    rw [Hom.app_val, Hom.app_val, Category.assoc, M.bcv.2.1, ← Category.assoc, hγ]
  have o3 : ∀ i, ∃ a, γ (P.map M.u.X (u i) x₀) = g a := fun i => by
    obtain ⟨⟨-, k1, k2⟩, k3⟩ := (hR _ (P.map M.u.X (u i) x₀)).1.2 ⟨u i, rfl⟩
    refine hl _ (UnitaryAlgebraSetting.pt_ext M.bcv.1 ?_) ⟨by rw [← hl', k1, map_zero], by rw [← map_nsmul, k2, map_zero]⟩ (by rw [← hl', k3])
    let f : DualNumber c.κ →ₐ[B.O] c.κ := { (fstHom c.κ c.κ c.κ).toRingHom with commutes' := fun _ => rfl }
    have k4 : P.map M.u.X f (P.map M.u.X (u i) x₀) = 0 := by
      rw [FiniteSubgroupOrder.pmap_comp, show f.comp (u i) = (Algebra.ofId B.O c.κ).comp ε from AlgHom.ext (hu' i),
        ← FiniteSubgroupOrder.pmap_comp, hε, map_zero]
    have k5 : (0 : M.v.X.P c.κ).1 ≫ M.gv = (0 : M.u.X.P c.κ).1 := by
      rw [IwahoriModel.ZeroSectionBaseChange.zero_bc' M.bcv.1, IwahoriModel.ZeroSectionBaseChange.zero_v M.u.X (_ ≫ _), IwahoriModel.ZeroSectionBaseChange.zero_v M.u.X (spm _)]
      congr 1
      simp only [spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hγ _))).trans ((congrArg Subtype.val k4).trans k5.symm)
  choose a ha using o3
  have key : ∀ i i' b, a i = b * a i' → ∀ z, δ i z = b * δ i' z := fun i i' b h z => by
    let f : DualNumber c.κ →ₐ[B.O] DualNumber c.κ :=
      { (FiniteAlgebraDimension.sc b).toRingHom with commutes' := fun s => (FiniteAlgebraDimension.sc b).commutes (r s) }
    have k1 : P.map M.u.X (u i) x₀ = P.map M.u.X (f.comp (u i')) x₀ := by
      rw [← FiniteSubgroupOrder.pmap_comp]
      refine Subtype.ext ((hγ _).symm.trans ?_)
      rw [ha, h, hg, ← ha]
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hγ _))
    have k2 := congrArg snd (AlgHom.congr_fun ((hR _ 0).2 _ _ k1) z)
    rw [hu] at k2
    refine k2.trans ?_
    show (FiniteAlgebraDimension.sc b (u i' z)).snd = _
    simp [FiniteAlgebraDimension.sc, hu]
  by_cases h0 : a 0 = 0
  · refine ⟨![1, 0], fun h => one_ne_zero (congrFun h 0), fun z => ?_⟩
    simp [key 0 1 0 (by rw [h0, zero_mul]) z]
  · refine ⟨![-(a 1 / a 0), 1], fun h => one_ne_zero (congrFun h 1), fun z => ?_⟩
    simp [key 1 0 (a 1 / a 0) (div_mul_cancel₀ _ h0).symm z]

attribute [local instance] opMod opMod_central

theorem tanG_holds : TanG := by
  intro _ _ c ν B p p' M M' φ j E A _ _ x₀ ε _ _ hE hR hε u
  let _ := sqZeroExtAlgebraAlong B.inc c.κ
  refine tan_core c M M' φ j E A x₀ ε hE hR hε
    (fun i => AddMonoidHom.mk' (fun a => ((u i).1 a).snd) fun a b => by rw [map_add, snd_add]) (fun i a b => ?_)
    fun i s => congrArg snd ((u i).1.commutes s)
  show ((u i).1 (a * b)).snd = _ * ((u i).1 b).snd + _ * ((u i).1 a).snd
  rw [map_mul, snd_mul, (u i).2, (u i).2]
  rfl
end NearbyCycles.IsogenyKernelPoints
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory AlgebraicGeometry UnitaryShimuraModels UnitaryShimuraModels.AbS NumberField
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
namespace NearbyCycles.IsogenyKernelPoints
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel TrivSqZeroExt IsLocalRing
attribute [local instance] opMod opMod_central
open Polynomial

structure FactorsThroughAdjoinRoot {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (ε : A →ₐ[R] R) (e x : A) (f : R[X])
    (π : A →ₐ[R] AdjoinRoot f) : Prop where
  idem : IsIdempotentElem e
  ε_e : ε e = 1
  ε_x : ε x = 0
  π_x : π x = AdjoinRoot.root f
  π_e : π e = 1
  fac : ∀ (T : Type) [CommRing T] [Algebra R T] (h : A →ₐ[R] T), h e = 1 → ∃ g : AdjoinRoot f →ₐ[R] T, g.comp π = h

section
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ε : A →ₐ[R] R} {e x : A} {f : R[X]}
  {π : A →ₐ[R] AdjoinRoot f}

theorem FactorsThroughAdjoinRoot.ext' (H : FactorsThroughAdjoinRoot ε e x f π) {T : Type} [CommRing T] [Algebra R T] (h h' : A →ₐ[R] T) (h1 : h e = 1)
    (h2 : h' e = 1) (hx : h x = h' x) : h = h' := by
  obtain ⟨g, rfl⟩ := H.fac T h h1
  obtain ⟨g', rfl⟩ := H.fac T h' h2
  have : g = g' := AdjoinRoot.algHom_ext (by rw [← H.π_x]; exact hx)
  rw [this]

theorem FactorsThroughAdjoinRoot.root (H : FactorsThroughAdjoinRoot ε e x f π) {T : Type} [CommRing T] [Algebra R T] (h : A →ₐ[R] T) (h1 : h e = 1) :
    aeval (h x) f = 0 := by
  obtain ⟨g, rfl⟩ := H.fac T h h1
  rw [AlgHom.comp_apply, H.π_x]
  exact AdjoinRoot.aeval_algHom_eq_zero f g

theorem FactorsThroughAdjoinRoot.cong (H : FactorsThroughAdjoinRoot ε e x f π) (h : A →ₐ[R] R) (h1 : h e = 1) (I : Ideal R) :
    (∀ a, h a - ε a ∈ I) ↔ h x ∈ I := by
  refine ⟨fun H' => by simpa [H.ε_x] using H' x, fun hx a => Ideal.Quotient.eq.1 ?_⟩
  refine AlgHom.congr_fun (H.ext' ((Ideal.Quotient.mkₐ R I).comp h) ((Ideal.Quotient.mkₐ R I).comp ε) ?_ ?_ ?_) a
  · rw [AlgHom.comp_apply, h1, map_one]
  · rw [AlgHom.comp_apply, H.ε_e, map_one]
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, H.ε_x, map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.2 hx

def rootHom (π : A →ₐ[R] AdjoinRoot f) {T : Type} [CommRing T] [Algebra R T] (t : T) (ht : aeval t f = 0) :
    A →ₐ[R] T := (AdjoinRoot.liftAlgHom f (Algebra.ofId R T) t ht).comp π

theorem FactorsThroughAdjoinRoot.rootHom_x (H : FactorsThroughAdjoinRoot ε e x f π) {T : Type} [CommRing T] [Algebra R T] (t : T) (ht : aeval t f = 0) :
    rootHom π t ht x = t := by
  rw [rootHom, AlgHom.comp_apply, H.π_x]; exact AdjoinRoot.liftAlgHom_root _ _ _ _

theorem FactorsThroughAdjoinRoot.rootHom_e (H : FactorsThroughAdjoinRoot ε e x f π) {T : Type} [CommRing T] [Algebra R T] (t : T) (ht : aeval t f = 0) :
    rootHom π t ht e = 1 := by
  rw [rootHom, AlgHom.comp_apply, H.π_e, map_one]

theorem FactorsThroughAdjoinRoot.nodup (H : FactorsThroughAdjoinRoot ε e x f π) (s : Multiset R) (hs : f = (s.map fun a => X - C a).prod) (T T' : Type)
    [CommRing T] [Algebra R T] [CommRing T'] (φ : T →+* T') (η : T) (h2 : η * η = 0) (h0 : η ≠ 0) (hφ : φ η = 0)
    (hu : ∀ u u' : A →ₐ[R] T, (∀ a, φ (u a) = φ (u' a)) → u = u') : s.Nodup := by
  refine Multiset.nodup_iff_ne_cons_cons.2 fun a s' hs' => h0 ?_
  have r1 : aeval (algebraMap R T a + η) f = 0 := by
    rw [hs, aeval_prod_X_sub_C, hs', Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      add_sub_cancel_left, ← mul_assoc, h2, zero_mul]
  have r2 : aeval (algebraMap R T a) f = 0 := by
    rw [hs, aeval_prod_X_sub_C, hs', Multiset.map_cons, Multiset.prod_cons, sub_self, zero_mul]
  let _ : Algebra R T' := (φ.comp (algebraMap R T)).toAlgebra
  let φ' : T →ₐ[R] T' := { φ with commutes' := fun _ => rfl }
  have e1 := H.ext' (φ'.comp (rootHom π _ r1)) (φ'.comp (rootHom π _ r2))
    (by rw [AlgHom.comp_apply, H.rootHom_e, map_one]) (by rw [AlgHom.comp_apply, H.rootHom_e, map_one])
    (by rw [AlgHom.comp_apply, AlgHom.comp_apply, H.rootHom_x, H.rootHom_x, map_add, show φ' η = 0 from hφ, add_zero])
  have e2 := AlgHom.congr_fun (hu (rootHom π _ r1) (rootHom π _ r2) fun b => AlgHom.congr_fun e1 b) x
  rw [H.rootHom_x, H.rootHom_x] at e2
  exact add_eq_left.1 e2

variable (ε) in
def homStd {Mod : Type} [AddCommGroup Mod] [Module R Mod] (u : SquareZeroLiftsOfAugmentation (RingHom.id R) ε Mod) :
    A →ₐ[R] TrivSqZeroExt R Mod :=
  { (letI := sqZeroExtAlgebraAlong (RingHom.id R) Mod; u.1.toRingHom) with
    commutes' := fun r => (letI := sqZeroExtAlgebraAlong (RingHom.id R) Mod; u.1.commutes r) }

theorem FactorsThroughAdjoinRoot.homStd_e (H : FactorsThroughAdjoinRoot ε e x f π) {Mod : Type} [AddCommGroup Mod] [Module R Mod]
    (u : SquareZeroLiftsOfAugmentation (RingHom.id R) ε Mod) : homStd ε u e = 1 := by
  have h1 : (homStd ε u e).fst = 1 := (u.2 e).trans H.ε_e
  have h2 : IsUnit (homStd ε u e) := isUnit_iff_isUnit_fst.2 (h1 ▸ isUnit_one)
  exact h2.mul_left_cancel ((H.idem.map (homStd ε u)).eq.trans (mul_one _).symm)

theorem FactorsThroughAdjoinRoot.spec (H : FactorsThroughAdjoinRoot ε e x f π) :
    ∃ Φ : ∀ (Mod : Type) [AddCommGroup Mod] [Module R Mod], SquareZeroLiftsOfAugmentation (RingHom.id R) ε Mod ≃ SpecPts f Mod,
      ∀ (Mod Mod' : Type) [AddCommGroup Mod] [Module R Mod] [AddCommGroup Mod'] [Module R Mod'] (h : Mod →ₗ[R] Mod')
        (u : SquareZeroLiftsOfAugmentation (RingHom.id R) ε Mod) (u' : SquareZeroLiftsOfAugmentation (RingHom.id R) ε Mod'),
        (∀ a, u'.1 a = TrivSqZeroExt.map h (u.1 a)) → Φ Mod' u' = SpecPts.map _ Mod h (Φ Mod u) := by
  have key : ∀ (Mod : Type) [AddCommGroup Mod] [Module R Mod], ∃ Φ : SquareZeroLiftsOfAugmentation (RingHom.id R) ε Mod ≃ SpecPts f Mod,
      ∀ u, (Φ u).1 (AdjoinRoot.root f) = homStd ε u x := by
    intro Mod _ _
    let Ψ : SpecPts f Mod → SquareZeroLiftsOfAugmentation (RingHom.id R) ε Mod := fun v =>
      ⟨@AlgHom.mk R A (TrivSqZeroExt R Mod) _ _ _ _ (sqZeroExtAlgebraAlong (RingHom.id R) Mod) (v.1.comp π).toRingHom
          fun r => (v.1.comp π).commutes r,
        fun a => AlgHom.congr_fun (H.ext' ((fstHom R R Mod).comp (v.1.comp π)) ε
          (by rw [AlgHom.comp_apply, AlgHom.comp_apply, H.π_e, map_one, map_one]) H.ε_e
          (by rw [AlgHom.comp_apply, AlgHom.comp_apply, H.π_x, H.ε_x]; exact v.2)) a⟩
    have hΨ : ∀ v a, homStd ε (Ψ v) a = v.1 (π a) := fun _ _ => rfl
    have hb : Function.Bijective Ψ := by
      refine ⟨fun v v' h => Subtype.ext (AdjoinRoot.algHom_ext ?_), fun u => ?_⟩
      · exact (congrArg v.1 H.π_x).symm.trans (((hΨ v x).symm.trans ((congrArg (fun u => homStd ε u x) h).trans
          (hΨ v' x))).trans (congrArg v'.1 H.π_x))
      · obtain ⟨g, hg⟩ := H.fac _ (homStd ε u) (H.homStd_e u)
        refine ⟨⟨g, ?_⟩, Subtype.ext (DFunLike.ext _ _ fun a => AlgHom.congr_fun hg a)⟩
        rw [← H.π_x]
        exact (congrArg fst (AlgHom.congr_fun hg x)).trans ((u.2 x).trans H.ε_x)
    refine ⟨(Equiv.ofBijective Ψ hb).symm, fun u => ?_⟩
    obtain ⟨v, rfl⟩ := hb.2 u
    rw [show (Equiv.ofBijective Ψ hb).symm (Ψ v) = v from (Equiv.ofBijective Ψ hb).symm_apply_apply v, hΨ, H.π_x]
  choose Φ hΦ using key
  refine ⟨Φ, fun Mod Mod' _ _ _ _ h u u' hu => Subtype.ext (AdjoinRoot.algHom_ext ?_)⟩
  exact (hΦ Mod' u').trans ((hu x).trans (congrArg (TrivSqZeroExt.map h) (hΦ Mod u).symm))

theorem exists_monic_factorsThroughAdjoinRoot [IsLocalRing R] [Module.Finite R A] (he : IsIdempotentElem e) (h1 : ε e = 1) (hx : ε x = 0)
    [Module.Free R (A ⧸ Ideal.span {1 - e})] (n : ℕ)
    (hn : ((maximalIdeal R).comap ε.toRingHom) ^ n ≤ (maximalIdeal R).map (algebraMap R A) ⊔ Ideal.span {1 - e})
    (hc : (maximalIdeal R).comap ε.toRingHom ≤ Ideal.span {x} ⊔ (maximalIdeal R).map (algebraMap R A) ⊔
      ((maximalIdeal R).comap ε.toRingHom) ^ 2) :
    ∃ (f : R[X]) (π : A →ₐ[R] AdjoinRoot f), f.Monic ∧ FactorsThroughAdjoinRoot ε e x f π := by
  let J : Ideal A := Ideal.span {1 - e}
  have : Module.Finite R (A ⧸ J) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R J).toLinearMap (Ideal.Quotient.mkₐ_surjective R _)
  have hm : ((maximalIdeal R).map (algebraMap R A)).map (Ideal.Quotient.mk J) =
      (maximalIdeal R).map (algebraMap R (A ⧸ J)) := by rw [Ideal.map_map]; rfl
  have q1 : Ideal.Quotient.mk J x ∈ ((maximalIdeal R).comap ε.toRingHom).map (Ideal.Quotient.mk J) :=
    Ideal.mem_map_of_mem _ (show ε x ∈ maximalIdeal R from hx ▸ zero_mem _)
  have q2 : ∀ a : A ⧸ J, ∃ r : R, a - algebraMap R _ r ∈
      ((maximalIdeal R).comap ε.toRingHom).map (Ideal.Quotient.mk J) := fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨ε a, Ideal.mem_map_of_mem (Ideal.Quotient.mk J) (x := a - algebraMap R A (ε a)) ?_⟩
    show ε (a - algebraMap R A (ε a)) ∈ maximalIdeal R
    simp
  have q3 := Ideal.map_mono (f := Ideal.Quotient.mk J) hc
  rw [Ideal.map_sup, Ideal.map_sup, Ideal.map_pow, hm, Ideal.map_span, Set.image_singleton] at q3
  have q4 := Ideal.map_mono (f := Ideal.Quotient.mk J) hn
  rw [Ideal.map_sup, Ideal.map_pow, hm, Ideal.map_quotient_self, sup_bot_eq] at q4
  let E := connEquiv _ _ q1 n q2 q3 q4
  have hE : E (AdjoinRoot.root _) = Ideal.Quotient.mk J x := connEquiv_root _ _ q1 n q2 q3 q4
  have hJ : Ideal.Quotient.mk J e = 1 :=
    (Ideal.Quotient.eq.2 (Ideal.subset_span rfl) : Ideal.Quotient.mk J 1 = Ideal.Quotient.mk J e).symm
  refine ⟨_, E.symm.toAlgHom.comp (Ideal.Quotient.mkₐ R J), LinearMap.charpoly_monic _, he, h1, hx, ?_, ?_,
    fun T _ _ h hh => ?_⟩
  · show E.symm (Ideal.Quotient.mk J x) = _
    exact E.symm_apply_eq.2 hE.symm
  · show E.symm (Ideal.Quotient.mk J e) = _
    rw [hJ, map_one]
  · have hI : ∀ a ∈ J, h a = 0 := fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, map_sub, map_one, hh, sub_self, mul_zero]
    exact ⟨(Ideal.Quotient.liftₐ J h hI).comp E.toAlgHom, AlgHom.ext fun a =>
      congrArg (Ideal.Quotient.liftₐ J h hI) (E.apply_symm_apply (Ideal.Quotient.mk J a))⟩
end

theorem algO_of_locP_of_cotP (lp : LocalFactorAtAugmentation) (cp : CotangentSpaceGenerator) : AlgO := by
  intro Ω _ _ 𝒪 A _ _ _ _ ε hU hT
  obtain ⟨e, he, h1, hfr, n, hn⟩ := lp Ω 𝒪 A ε
  obtain ⟨x, hx, hc⟩ := cp Ω 𝒪 A ε hT
  obtain ⟨f, π, hf, H⟩ := exists_monic_factorsThroughAdjoinRoot he h1 hx n hn hc
  obtain ⟨s, hs⟩ := monic_splits 𝒪 f hf
  have hnd : s.Nodup :=
    @FactorsThroughAdjoinRoot.nodup _ _ _ _ _ _ _ _ _ _ _ H s hs (TrivSqZeroExt Ω Ω) Ω _ (sqZeroExtAlgebraAlong (𝒪.subtype.comp (RingHom.id 𝒪)) Ω) _
      (fstHom Ω Ω Ω).toRingHom (inr 1) (inr_mul_inr _ _ _) (fun h => one_ne_zero (congrArg snd h)) rfl hU
  have hr : ∀ a : 𝒪, aeval a f = 0 ↔ a ∈ s := fun a => by
    rw [hs, aeval_prod_X_sub_C, Multiset.prod_eq_zero_iff, Multiset.mem_map]
    exact ⟨fun ⟨b, hb, h⟩ => (sub_eq_zero.1 h : a = b) ▸ hb, fun h => ⟨a, h, sub_self _⟩⟩
  have h0 : (0 : 𝒪) ∈ s := (hr 0).1 (hx ▸ H.root ε h1)
  let U : 𝒪 → (A →+* 𝒪) := fun a => if h : a ∈ s then (rootHom π a ((hr a).2 h)).toRingHom else ε.toRingHom
  have hU : ∀ a (h : a ∈ s), U a = (rootHom π a ((hr a).2 h)).toRingHom := fun a h => dif_pos h
  have hUx : ∀ a ∈ s, U a x = a := fun a h => by rw [hU a h]; exact H.rootHom_x a _
  have hsm : ∀ h : A →ₐ[𝒪] 𝒪, h e = 1 → h x ∈ maximalIdeal 𝒪 := fun h hh => by
    have k0 : x ∈ (maximalIdeal 𝒪).comap ε.toRingHom := show ε x ∈ maximalIdeal 𝒪 from hx ▸ zero_mem _
    have k1 := hn (Ideal.pow_mem_pow k0 n)
    have k2 : (maximalIdeal 𝒪).map (algebraMap 𝒪 A) ⊔ Ideal.span {1 - e} ≤ (maximalIdeal 𝒪).comap h.toRingHom := by
      refine sup_le (Ideal.map_le_iff_le_comap.2 fun r hr => ?_) ((Ideal.span_singleton_le_iff_mem _).2 ?_)
      · show h (algebraMap 𝒪 A r) ∈ maximalIdeal 𝒪
        rw [h.commutes]; exact hr
      · show h (1 - e) ∈ maximalIdeal 𝒪
        rw [map_sub, map_one, hh, sub_self]; exact zero_mem _
    have k3 : h (x ^ n) ∈ maximalIdeal 𝒪 := k2 k1
    rw [map_pow] at k3
    exact Ideal.IsPrime.mem_of_pow_mem inferInstance n k3
  let S₀ : Finset 𝒪 := s.toFinset.erase 0
  have hS : ∀ a, a ∈ S₀ ↔ a ≠ 0 ∧ a ∈ s := fun a => by rw [Finset.mem_erase, Multiset.mem_toFinset]
  have polarization_condition : f = polyWithZeroRoot ((S₀.image U).val.map fun u => u x) := by
    rw [Finset.image_val_of_injOn fun a ha b hb h => by
      rw [← hUx a ((hS a).1 ha).2, ← hUx b ((hS b).1 hb).2, h], Multiset.map_map,
      Multiset.map_congr rfl (f := (fun u : A →+* 𝒪 => u x) ∘ U) (g := id) fun a ha => hUx a ((hS a).1 ha).2, Multiset.map_id,
      Finset.erase_val,
      Multiset.toFinset_val, hnd.dedup, polyWithZeroRoot, Multiset.cons_erase h0, hs]
  refine ⟨S₀.image U, fun u => u x, fun u => ⟨fun hu => ?_, fun ⟨v1, v2, v3⟩ => ?_⟩, fun u hu => ?_, polarization_condition ▸ H.spec⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨a0, ha⟩ := (hS a).1 ha
    refine ⟨?_, ?_, fun h => a0 ((hUx a ha).symm.trans ((RingHom.congr_fun h x).trans hx))⟩
    · rw [hU a ha]; exact (rootHom π a ((hr a).2 ha)).comp_algebraMap
    · rw [hU a ha]; exact (H.cong _ (H.rootHom_e a _) _).2 (hsm _ (H.rootHom_e a _))
  · let h : A →ₐ[𝒪] 𝒪 := { u with commutes' := fun s => RingHom.congr_fun v1 s }
    have hh : h e = 1 := by
      rcases IsIdempotentElem.iff_eq_zero_or_one.1 (H.idem.map h) with k | k
      · have k2 : h e - ε e ∈ maximalIdeal 𝒪 := v2 e
        rw [k, h1, zero_sub, neg_mem_iff] at k2
        exact absurd ((Ideal.eq_top_iff_one _).2 k2) (maximalIdeal.isMaximal 𝒪).ne_top
      · exact k
    have ha : h x ∈ s := (hr _).1 (H.root h hh)
    refine Finset.mem_image.2 ⟨h x, (hS _).2 ⟨fun k => v3 ?_, ha⟩, ?_⟩
    · exact RingHom.ext fun a => AlgHom.congr_fun (H.ext' h ε hh h1 (k.trans hx.symm)) a
    · rw [hU _ ha]
      exact RingHom.ext fun a => AlgHom.congr_fun (H.ext' _ h (H.rootHom_e _ _) hh (H.rootHom_x _ _)) a
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨a0, ha⟩ := (hS a).1 ha
    refine ⟨fun k => a0 ((hUx a ha).symm.trans k), fun I => ?_⟩
    show (∀ b, U a b - ε b ∈ I) ↔ U a x ∈ I
    rw [hU a ha]
    exact H.cong _ (H.rootHom_e a _) I
end NearbyCycles.IsogenyKernelPoints
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitaryShimuraModels UnitaryShimuraModels.AbS

namespace TorsionSectionDeterminant

variable {k : Type} [Field k] [NumberField k] {D : Dat k} [NeZero D.N] {w : FinitePlace₂ k}

theorem intV_of_col_mem (l : Loc D w) (y : Fin D.N → Kw w) (h : l.col y ∈ D.Λ) : IntV y := by
  intro i
  have h2 := (l.ι_mem _).1 h i 0
  simpa using h2

theorem cls_small (n : ℕ) (hn : 0 < n) (x : D.V) (hx : n • x ∈ D.Λ) :
    ∃ r ∈ Fintype.piFinset (fun _ : Fin (2 * D.g) => Finset.Ico (0 : ℤ) n),
      x - ((n : ℚ)⁻¹ • ∑ j, r j • D.e j) ∈ D.Λ := by
  obtain ⟨c, z, hz, hc⟩ := D.e_span n (n • x) hn hx
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨fun j => c j % n, ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Ico]
    exact ⟨Int.emod_nonneg _ hn', Int.emod_lt_of_pos _ (by exact_mod_cast hn)⟩
  · set q : D.V := ∑ j, (c j / n) • D.e j
    have hq : q ∈ D.Λ := Submodule.sum_mem _ fun j _ => zsmul_mem (D.e_mem j) _
    have hsplit : ∑ j, c j • D.e j = ∑ j, (c j % n) • D.e j + n • q := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← natCast_zsmul, smul_smul, ← add_smul, Int.emod_add_mul_ediv]
    have hkey : n • (x - (q + z)) = ∑ j, (c j % n) • D.e j := by
      rw [smul_sub, hc, hsplit, smul_add]
      abel
    have hx' : x - (q + z) = (n : ℚ)⁻¹ • ∑ j, (c j % n) • D.e j := by
      rw [← hkey, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hnq]
    have : x - (n : ℚ)⁻¹ • ∑ j, (c j % n) • D.e j = q + z := by
      rw [← hx']
      abel
    rw [this]
    exact add_mem hq hz

end TorsionSectionDeterminant

open TorsionSectionDeterminant in
theorem TorsionSectionDeterminant.repsEx_holds₂ : RepsEx := by
  intro k _ _ D _ w l δ
  obtain ⟨n, hn, hcom⟩ := D.G_commensurable δ
  set A := l.cw δ⁻¹
  let P : (Fin D.N → Kw w) → Prop := fun y => IntV (A *ᵥ y)
  let t : (Fin (2 * D.g) → ℤ) → D.V := fun r => (n : ℚ)⁻¹ • ∑ j, r j • D.e j
  let T : Finset (D.V ⧸ D.Λ) :=
    (Fintype.piFinset fun _ : Fin (2 * D.g) => Finset.Ico (0 : ℤ) n).image fun r => D.Λ.mkQ (t r)
  let g : D.V ⧸ D.Λ → (Fin D.N → Kw w) := fun c =>
    if h : ∃ y, P y ∧ D.Λ.mkQ (l.col y) = c then h.choose else 0
  have hg : ∀ c, (∃ y, P y ∧ D.Λ.mkQ (l.col y) = c) → P (g c) ∧ D.Λ.mkQ (l.col (g c)) = c := by
    intro c h
    simp only [g, dif_pos h]
    exact h.choose_spec
  refine ⟨(T.filter fun c => ∃ y, P y ∧ D.Λ.mkQ (l.col y) = c).image g, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
    exact (hg c (Finset.mem_filter.1 hc).2).1
  · intro y hy y' hy' hyy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hy'
    have e1 := (hg c (Finset.mem_filter.1 hc).2).2
    have e2 := (hg c' (Finset.mem_filter.1 hc').2).2
    have hmem : l.col (g c) - l.col (g c') ∈ D.Λ := by
      rw [TorsionValuationIsogeny.col_sub']
      exact TorsionValuationIsogeny.col_mem' l _ hyy
    have : c = c' := by
      rw [← e1, ← e2]
      exact (Submodule.Quotient.eq D.Λ).2 hmem
    rw [this]
  · intro y hy
    have h1 : δ⁻¹ • l.col y ∈ D.Λ := by
      rw [TorsionValuationIsogeny.col_mul]
      exact TorsionValuationIsogeny.col_mem' l _ hy
    have h2 : n • l.col y ∈ D.Λ := by
      have := hcom _ h1
      rwa [smul_inv_smul] at this
    obtain ⟨r, hr, hrm⟩ := cls_small n hn (l.col y) h2
    have hex : ∃ y₀, P y₀ ∧ D.Λ.mkQ (l.col y₀) = D.Λ.mkQ (t r) :=
      ⟨y, hy, (Submodule.Quotient.eq D.Λ).2 hrm⟩
    have hcT : D.Λ.mkQ (t r) ∈ T.filter fun c => ∃ y, P y ∧ D.Λ.mkQ (l.col y) = c :=
      Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨r, hr, rfl⟩, hex⟩
    refine ⟨g (D.Λ.mkQ (t r)), Finset.mem_image.2 ⟨_, hcT, rfl⟩, ?_⟩
    have e1 := (hg _ hex).2
    have e2 : D.Λ.mkQ (l.col y) = D.Λ.mkQ (l.col (g (D.Λ.mkQ (t r)))) := by
      rw [e1]
      exact (Submodule.Quotient.eq D.Λ).2 hrm
    have := (Submodule.Quotient.eq D.Λ).1 e2
    rw [TorsionValuationIsogeny.col_sub'] at this
    exact intV_of_col_mem l _ this
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory AlgebraicGeometry UnitaryShimuraModels UnitaryShimuraModels.AbS NumberField
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
namespace NearbyCycles.IsogenyKernelPoints
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel TrivSqZeroExt IsLocalRing
attribute [local instance] opMod opMod_central

namespace IwahoriIntegralPoints
open SpecialisationTensorMap BaseChangeHomRestriction
section
variable {S R A : Type} [CommRing S] [CommRing R] [CommRing A] [Algebra S A] (ι : S →+* R)
  (Mod : Type) [AddCommGroup Mod] [Module R Mod]

def mkZ (g : A →+* TrivSqZeroExt R Mod) (hg : ∀ s, g (algebraMap S A s) = inlHom R Mod (ι s)) :
    @AlgHom S A (TrivSqZeroExt R Mod) _ _ _ _ (sqZeroExtAlgebraAlong ι Mod) :=
  @AlgHom.mk S A (TrivSqZeroExt R Mod) _ _ _ _ (sqZeroExtAlgebraAlong ι Mod) g hg

def rhZ (u : @AlgHom S A (TrivSqZeroExt R Mod) _ _ _ _ (sqZeroExtAlgebraAlong ι Mod)) : A →+* TrivSqZeroExt R Mod :=
  @AlgHom.toRingHom S A (TrivSqZeroExt R Mod) _ _ _ _ (sqZeroExtAlgebraAlong ι Mod) u

theorem rhZ_algebraMap (u : @AlgHom S A (TrivSqZeroExt R Mod) _ _ _ _ (sqZeroExtAlgebraAlong ι Mod)) (s : S) :
    rhZ ι Mod u (algebraMap S A s) = inlHom R Mod (ι s) :=
  @AlgHom.commutes S A (TrivSqZeroExt R Mod) _ _ _ _ (sqZeroExtAlgebraAlong ι Mod) u s

theorem algHom_ext_of_rhZ_eq (u u' : @AlgHom S A (TrivSqZeroExt R Mod) _ _ _ _ (sqZeroExtAlgebraAlong ι Mod)) (h : rhZ ι Mod u = rhZ ι Mod u') :
    u = u' := DFunLike.ext _ _ fun a => RingHom.congr_fun h a
end

section
variable {Ω : Type} [Field Ω] (𝒪 : ValuationSubring Ω) {S A : Type} [CommRing S] [CommRing A] [Algebra S A]
  [Algebra S 𝒪] (ε : A →ₐ[S] S)

def hzE (Mod : Type) [AddCommGroup Mod] [Module 𝒪 Mod] :
    SquareZeroLiftsOfAugmentation (algebraMap S 𝒪) ε Mod ≃ SquareZeroLiftsOfAugmentation (RingHom.id 𝒪) (eps 𝒪 ε) Mod where
  toFun u := ⟨mkZ _ Mod (fw (inlHom 𝒪 Mod) (rhZ _ Mod u.1) (rhZ_algebraMap _ Mod u.1))
      (tensor_lift_algebraMap (inlHom 𝒪 Mod) (rhZ _ Mod u.1) (rhZ_algebraMap _ Mod u.1)),
    fst_tensor_lift_eq_augmentation 𝒪 ε Mod (rhZ _ Mod u.1) (rhZ_algebraMap _ Mod u.1) u.2⟩
  invFun u := ⟨mkZ _ Mod (rs 𝒪 (rhZ _ Mod u.1)) (rs_algebraMap 𝒪 (inlHom 𝒪 Mod) (rhZ _ Mod u.1) (rhZ_algebraMap _ Mod u.1)),
    fst_restrict_right_eq_algebraMap 𝒪 ε Mod (rhZ _ Mod u.1) u.2⟩
  left_inv u := Subtype.ext (algHom_ext_of_rhZ_eq _ Mod _ _ (rs_fw_eq_self 𝒪 (inlHom 𝒪 Mod) (rhZ _ Mod u.1) (rhZ_algebraMap _ Mod u.1)))
  right_inv u := Subtype.ext (algHom_ext_of_rhZ_eq _ Mod _ _ (tensor_lift_restrict_right 𝒪 (inlHom 𝒪 Mod) (rhZ _ Mod u.1) (rhZ_algebraMap _ Mod u.1)))

theorem hzE_tmul (Mod : Type) [AddCommGroup Mod] [Module 𝒪 Mod] (u : SquareZeroLiftsOfAugmentation (algebraMap S 𝒪) ε Mod) (o : 𝒪) (a : A) :
    rhZ _ Mod (hzE 𝒪 ε Mod u).1 (o ⊗ₜ a) = inlHom 𝒪 Mod o * rhZ _ Mod u.1 a :=
  fw_apply_tmul (inlHom 𝒪 Mod) (rhZ _ Mod u.1) (rhZ_algebraMap _ Mod u.1) o a

theorem unr (h : Unr 𝒪 A (algebraMap S 𝒪)) : Unr 𝒪 (𝒪 ⊗[S] A) (RingHom.id 𝒪) := by
  intro u u' hu
  have c1 := rhZ_algebraMap (𝒪.subtype.comp (RingHom.id 𝒪)) Ω u
  have c2 := rhZ_algebraMap (𝒪.subtype.comp (RingHom.id 𝒪)) Ω u'
  have key := h (mkZ _ Ω (rs 𝒪 (rhZ _ Ω u)) (rs_algebraMap 𝒪 ((inlHom Ω Ω).comp 𝒪.subtype) (rhZ _ Ω u) c1))
    (mkZ _ Ω (rs 𝒪 (rhZ _ Ω u')) (rs_algebraMap 𝒪 ((inlHom Ω Ω).comp 𝒪.subtype) (rhZ _ Ω u') c2)) fun a => hu _
  exact algHom_ext_of_rhZ_eq _ Ω _ _ (tensorProduct_ringHom_ext _ _ (fun o => (c1 o).trans (c2 o).symm) fun a => DFunLike.congr_fun key a)

theorem tan (h : SpecialFibreTangentDimLeOne 𝒪 (algebraMap S 𝒪) ε) : SpecialFibreTangentDimLeOne 𝒪 (RingHom.id 𝒪) (eps 𝒪 ε) := by
  intro u
  obtain ⟨t, ht, hs⟩ := h fun i => (hzE 𝒪 ε _).symm (u i)
  refine ⟨t, ht, fun x => ?_⟩
  show ∑ i, t i * (rhZ _ _ (u i).1 x).snd = 0
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, snd_add, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  | tmul o a =>
    have e : ∀ i, (rhZ _ _ (u i).1 (o ⊗ₜ a)).snd = o • (rhZ _ _ (u i).1 (1 ⊗ₜ a)).snd := fun i => by
      have h1 : rhZ _ _ (u i).1 (o ⊗ₜ 1) = inl o := rhZ_algebraMap _ _ (u i).1 o
      have e2 : o ⊗ₜ[S] a = (o ⊗ₜ[S] (1 : A)) * ((1 : 𝒪) ⊗ₜ[S] a) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [e2, map_mul, h1, snd_mul, fst_inl, snd_inl, smul_zero, add_zero]
    have h0 : ∑ i, t i * (rhZ _ _ (u i).1 (1 ⊗ₜ a)).snd = 0 := hs a
    simp only [e, mul_smul_comm, ← Finset.smul_sum, h0, smul_zero]

theorem eps_tmul_one (o : 𝒪) : eps 𝒪 ε (o ⊗ₜ 1) = o := by rw [eps_tmul, map_one, map_one, mul_one]

theorem eps_one_tmul (a : A) : eps 𝒪 ε (1 ⊗ₜ a) = algebraMap S 𝒪 (ε a) := by rw [eps_tmul, one_mul]

theorem red (u : 𝒪 ⊗[S] A →+* 𝒪) (hu : ∀ o, u (o ⊗ₜ 1) = o) (I : Ideal 𝒪) :
    (∀ x, u x - RingHom.id 𝒪 (eps 𝒪 ε x) ∈ I) ↔ ∀ a, rs 𝒪 u a - algebraMap S 𝒪 (ε a) ∈ I := by
  constructor
  · intro h a
    have := h (1 ⊗ₜ a)
    rwa [RingHom.id_apply, eps_one_tmul] at this
  · intro h
    have H := (sub_mem_iff u (eps 𝒪 ε).toRingHom I (fun o => by
      rw [hu]; exact (eps_tmul_one 𝒪 ε o).symm)).2 (fun a => by
        have := h a
        rw [restrict_right_apply_eq_one_tmul] at this
        show _ - eps 𝒪 ε (1 ⊗ₜ a) ∈ I
        rwa [eps_one_tmul])
    exact H

theorem eqE (u : 𝒪 ⊗[S] A →+* 𝒪) (hu : ∀ o, u (o ⊗ₜ 1) = o) :
    u = (RingHom.id 𝒪).comp (eps 𝒪 ε).toRingHom ↔ rs 𝒪 u = (algebraMap S 𝒪).comp ε.toRingHom := by
  constructor
  · intro h
    subst h
    exact RingHom.ext fun a => eps_one_tmul 𝒪 ε a
  · intro h
    exact tensorProduct_ringHom_ext _ _ (fun o => by rw [hu]; exact (eps_tmul_one 𝒪 ε o).symm)
      (fun a => by rw [← restrict_right_apply_eq_one_tmul, h]; exact (eps_one_tmul 𝒪 ε a).symm)

theorem cmp_of (u : 𝒪 ⊗[S] A →+* 𝒪) (h : u.comp (algebraMap 𝒪 (𝒪 ⊗[S] A)) = RingHom.id 𝒪) (o : 𝒪) :
    u (o ⊗ₜ 1) = o := by
  have := RingHom.congr_fun h o
  rw [RingHom.comp_apply, Algebra.TensorProduct.algebraMap_apply] at this
  exact this

theorem rs_comp_algebraMap (u : 𝒪 ⊗[S] A →+* 𝒪) (hu : ∀ o, u (o ⊗ₜ 1) = o) :
    (rs 𝒪 u).comp (algebraMap S A) = algebraMap S 𝒪 :=
  RingHom.ext fun s => by rw [RingHom.comp_apply, restrict_right_apply_eq_one_tmul, one_tmul_alg, hu]

end
end IwahoriIntegralPoints

theorem algK_of_algO : AlgO → AlgK := by
  intro hO Ω _ _ 𝒪 S A _ _ _ _ _ ι ε
  letI : Algebra S 𝒪 := ι.toAlgebra
  intro hU hT
  obtain ⟨P₀', val', hP, hval, Φ', hΦ⟩ :=
    hO Ω 𝒪 (𝒪 ⊗[S] A) (BaseChangeHomRestriction.eps 𝒪 ε) (IwahoriIntegralPoints.unr 𝒪 hU) (IwahoriIntegralPoints.tan 𝒪 ε hT)
  have cmp : ∀ u ∈ P₀', ∀ o, u (o ⊗ₜ 1) = o := fun u hu => IwahoriIntegralPoints.cmp_of 𝒪 u ((hP u).1 hu).1
  have inj : ∀ u ∈ P₀', ∀ v ∈ P₀', BaseChangeHomRestriction.rs 𝒪 u = BaseChangeHomRestriction.rs 𝒪 v → u = v := fun u hu v hv h =>
    SpecialisationTensorMap.tensorProduct_ringHom_ext _ _ (fun o => by rw [cmp u hu, cmp v hv]) (fun a => RingHom.congr_fun h a)
  let val : (A →+* 𝒪) → 𝒪 := fun u => if h : ∃ u' ∈ P₀', BaseChangeHomRestriction.rs 𝒪 u' = u then val' h.choose else 0
  have hv : ∀ u ∈ P₀', val (BaseChangeHomRestriction.rs 𝒪 u) = val' u := fun u hu => by
    have h : ∃ u' ∈ P₀', BaseChangeHomRestriction.rs 𝒪 u' = BaseChangeHomRestriction.rs 𝒪 u := ⟨u, hu, rfl⟩
    simp only [val, dif_pos h]
    rw [inj _ h.choose_spec.1 _ hu h.choose_spec.2]
  have hm : (P₀'.image (BaseChangeHomRestriction.rs 𝒪)).val.map val = P₀'.val.map val' := by
    rw [Finset.image_val, Multiset.Nodup.dedup (Multiset.Nodup.map_on (fun u hu v hv h => inj u hu v hv h)
      P₀'.nodup), Multiset.map_map]
    exact Multiset.map_congr rfl fun u hu => hv u hu
  refine ⟨P₀'.image (BaseChangeHomRestriction.rs 𝒪), val, fun u => ?_, fun u hu => ?_, ?_⟩
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨u', hu', rfl⟩
      obtain ⟨h1, h2, h3⟩ := (hP u').1 hu'
      exact ⟨IwahoriIntegralPoints.rs_comp_algebraMap 𝒪 u' (cmp u' hu'), (IwahoriIntegralPoints.red 𝒪 ε u' (cmp u' hu') _).1 h2,
        fun h => h3 ((IwahoriIntegralPoints.eqE 𝒪 ε u' (cmp u' hu')).2 h)⟩
    · rintro ⟨h1, h2, h3⟩
      have hg : ∀ s, u (algebraMap S A s) = RingHom.id 𝒪 (algebraMap S 𝒪 s) := fun s => RingHom.congr_fun h1 s
      have c' : ∀ o, SpecialisationTensorMap.fw (RingHom.id 𝒪) u hg (o ⊗ₜ 1) = o := fun o => by
        rw [SpecialisationTensorMap.fw_apply_tmul, map_one, mul_one]; rfl
      have e : BaseChangeHomRestriction.rs 𝒪 (SpecialisationTensorMap.fw (RingHom.id 𝒪) u hg) = u := BaseChangeHomRestriction.rs_fw_eq_self 𝒪 _ _ hg
      refine ⟨_, (hP _).2 ⟨RingHom.ext fun o => SpecialisationTensorMap.tensor_lift_algebraMap _ _ hg o,
        (IwahoriIntegralPoints.red 𝒪 ε _ c' _).2 (by rw [e]; exact h2),
        fun h => h3 (by rw [← e]; exact (IwahoriIntegralPoints.eqE 𝒪 ε _ c').1 h)⟩, e⟩
  · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨hv0, hI⟩ := hval u' hu'
    refine ⟨by rw [hv u' hu']; exact hv0, fun I => ?_⟩
    rw [hv u' hu', ← hI I]
    exact (IwahoriIntegralPoints.red 𝒪 ε u' (cmp u' hu') I).symm
  · rw [hm]
    refine ⟨fun Mod _ _ => (IwahoriIntegralPoints.hzE 𝒪 ε Mod).trans (Φ' Mod), ?_⟩
    intro Mod Mod' _ _ _ _ h u u' huu
    have key : IwahoriIntegralPoints.rhZ _ Mod' (IwahoriIntegralPoints.hzE 𝒪 ε Mod' u').1 =
        (TrivSqZeroExt.map h).toRingHom.comp (IwahoriIntegralPoints.rhZ _ Mod (IwahoriIntegralPoints.hzE 𝒪 ε Mod u).1) :=
      SpecialisationTensorMap.tensorProduct_ringHom_ext _ _ (fun o => by
        rw [RingHom.comp_apply, IwahoriIntegralPoints.hzE_tmul, IwahoriIntegralPoints.hzE_tmul, map_one, map_one, mul_one, mul_one]
        exact ((TrivSqZeroExt.map h).commutes o).symm)
        (fun a => by
          rw [RingHom.comp_apply, IwahoriIntegralPoints.hzE_tmul, IwahoriIntegralPoints.hzE_tmul, map_one, map_one, one_mul, one_mul]; exact huu a)
    exact hΦ Mod Mod' h _ _ (fun x => RingHom.congr_fun key x)
end NearbyCycles.IsogenyKernelPoints
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory AlgebraicGeometry UnitaryShimuraModels UnitaryShimuraModels.AbS NumberField
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
namespace NearbyCycles.IsogenyKernelPoints
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel TrivSqZeroExt IsLocalRing
attribute [local instance] opMod opMod_central

theorem big_ex {k : Type} [Field k] [NumberField k] (w : FinitePlace₂ k) (n : ℕ) (hn : 0 < n) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, WithZero.exp (-(j : ℕ) : ℤ) ≤ Valued.v (n : Kw w) := by
  have h0 : (n : Kw w) ≠ 0 := by
    rw [← map_natCast (algebraMap k (Kw w)), map_ne_zero]
    exact_mod_cast hn.ne'
  have h1 : Valued.v (n : Kw w) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  refine ⟨(-WithZero.log (Valued.v (n : Kw w))).toNat, fun j hj => ?_⟩
  rw [← WithZero.exp_log h1, WithZero.exp_le_exp]
  omega

theorem asmK_holds : KernelSpecialisationAssembly := by
  intro oc ak ro ma pk ng tg ug pg vp c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨ψ, n, hn, hψ⟩ := h5
  have o1 := (oc c.k c.D c.w c.l).1 n hn
  obtain ⟨j₀, hj₀⟩ := o1
  have o2 := big_ex c.w n hn
  obtain ⟨j₁, hj₁⟩ := o2
  obtain ⟨j, ha, hb'⟩ : ∃ j, j₀ ≤ j ∧ j₁ ≤ j := ⟨max j₀ j₁, le_max_left _ _, le_max_right _ _⟩
  have o3 := hj₀ j ha B.O M.u.X M'.u.X M.u.i M'.u.i φ ψ h4 hψ
  obtain ⟨dd, ho⟩ := o3
  have hb : Big (D := c.D) c.w φ j := ⟨ψ, n, hn, hψ, hj₁ j hb'⟩
  have o4 : ∃ E, IsMatrixUnitsModPower c.l j E := by
    choose E hE using fun a b : Fin c.D.N => c.l.ρ_surj j (Matrix.single a b 1) (FiniteAlgebraDimension.smoothnessCriterion_single a b)
    exact ⟨E, fun i i' a b => hE i i' a b⟩
  obtain ⟨E, hMU⟩ := o4
  have o5 := ro B.O _ M.u.X (KernelPrimaryTorsion c.l M.u.i φ j) dd (End.h (M.u.i (E 0 0))) ho fun T _ _ x hx =>
    ⟨(ma _ _ _ c.l j E _ _ _ _ _ φ hMU h4 T x hx).1 _,
      ((ma _ _ _ c.l j E _ _ _ _ _ φ hMU h4 T x hx).2.1 0 0 0 0).trans (if_pos rfl)⟩
  obtain ⟨m, A, _, _, x₀, hf, hfr, -, hrep⟩ := o5
  have hR : IsRepr M.u.X (G1 c.l M.u.i φ j (E 0 0)) A x₀ := hrep
  have o6 := (hR B.O 0).1.1 ⟨⟨map_zero _, map_zero _, smul_zero _⟩, map_zero _⟩
  obtain ⟨ε, hε⟩ := o6
  have o7 := ak c.Ω c.𝒪 B.O A B.inc ε (ug c ν B p p' M M' φ j E A x₀ ε h4 hb hMU hR hε)
    (tg ma pk c ν B p p' M M' φ j E A x₀ ε h4 hb hMU hR hε)
  obtain ⟨P₀, val, hP, hval, Φ, hΦ⟩ := o7
  have o8 := pg c ν B p p' M M' φ j E A x₀ ε h4 hb hMU hR hε F P₀ hν hP h6 h7 h8
  obtain ⟨u, hu, hz⟩ := o8
  have o9 := ng ma pk c ν B p p' M M' φ j E A x₀ ε h4 hb hMU hR hε
  obtain ⟨Ψ, hΨ⟩ := o9
  have him : (F.filter fun y => 0 < zv c ν M (c.l.col y)).image u = P₀ :=
    Finset.coe_injective (by rw [Finset.coe_image]; exact hu.image_eq)
  have hs : (F.filter fun y => 0 < zv c ν M (c.l.col y)).val.map (fun y => val (u y)) = P₀.val.map val := by
    rw [← him, Finset.image_val_of_injOn hu.injOn, Multiset.map_map]; rfl
  refine ⟨fun y => val (u y), fun y hy hpos => ?_, ?_⟩
  · have hm : u y ∈ P₀ := hu.mapsTo (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hy, hpos⟩))
    refine ⟨(hval _ hm).1, ((vp c ν _ hν (hval _ hm).1).symm.trans ?_).trans (hz y hy hpos).symm⟩
    exact congrArg sSup (Set.ext fun r => and_congr_right fun _ => ((hval _ hm).2 _).symm)
  · have key : NatSpec B.inc φ (M.u.i c.D.a) (B.s₀ (c.D.τ c.D.a)) c.D.N (polyWithZeroRoot (P₀.val.map val)) := by
      refine ⟨fun Mod _ _ => (Ψ Mod).trans (Equiv.arrowCongr (Equiv.refl _) (Φ Mod)), ?_⟩
      intro Mod Mod' _ _ _ _ h a a' hab
      funext i
      exact hΦ Mod Mod' h _ _ (hΨ Mod Mod' h a a' hab i)
    exact hs ▸ key
end NearbyCycles.IsogenyKernelPoints
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors
open UnitarySimilitudeShimura UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Om UnitaryShimuraModels.Lvc

section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {s s' : 𝓞 k →+* Ω}
  {X Y : AbS Ω D.g} {i : D.O →+* End X} {i' : D.O →+* End Y}

theorem detF_castS (h : s = s') (F : LieFr D s X i) (G : LieFr D s Y i') (φ : Hom X Y) (hφ : IsOrderLinearHom i i' φ) :
    detF (F.castFrame h) (G.castFrame h) φ hφ = detF F G φ hφ := by
  subst h; rfl
end

section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}
  {S : Sh i s₀} {ω : Coc S.X} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

theorem detF_frLift_eq_one (ob : ModuliObjectBaseChange) (hs : IsUnit (s₀ D.dis)) (om : HodgeBundleData S ω) {a a' : ω.I} {x x' : UnitaryShimuraModels.Sp Ω ⟶ S.X}
    (ha : a = a') (hx : x = x') (h : ⊤ ≤ x ⁻¹ᵁ ω.U a) (h' : ⊤ ≤ x' ⁻¹ᵁ ω.U a') (s : R →+* Ω) (u u' : NaiveModuliObject₂ i Ω)
    (hv : x ≫ S.c = S.pt s u) (hv' : x' ≫ S.c = S.pt s u') (e : u.X.Lie) (e' : u'.X.Lie)
    {Y Y' : AbS Ω D.g} {iY : D.O →+* End Y} {iY' : D.O →+* End Y'} (θ : Hom Y u.X) [IsIso (Hom.m θ)]
    (hl : IsOrderLinearHom iY u.ι θ) (θ' : Hom Y' u'.X) [IsIso (Hom.m θ')] (hl' : IsOrderLinearHom iY' u'.ι θ') (d : Y.Lie) (d' : Y'.Lie)
    (α : Hom Y Y') (hα : IsOrderLinearHom iY iY' α) (A : Hom u.X u'.X) [IsIso (Hom.m A)]
    (hA : Md.NaiveObjectLocalBaseChange (RingHom.id Ω) u' u (Hom.m A)) (hlA : IsOrderLinearHom u.ι u'.ι A) (hc : Hom.comp A θ = Hom.comp θ' α) :
    detF (frLift ob hs om a x h s u hv e θ hl d) (frLift ob hs om a' x' h' s u' hv' e' θ' hl' d') α hα = 1 := by
  subst ha hx
  have p1 : detF (frLift ob hs om a x h s u hv e θ hl d) (frAt ob hs om a x h s u hv e) θ hl = 1 :=
    frameDet_pullbackFrame_eq_one θ hl e _ (hs.map s) _ d
  have p2 : detF (frLift ob hs om a x h' s u' hv' e' θ' hl' d') (frAt ob hs om a x h' s u' hv' e') θ' hl' = 1 :=
    frameDet_pullbackFrame_eq_one θ' hl' e' _ (hs.map s) _ d'
  have nb : detF (frAt ob hs om a x h s u hv e) (frAt ob hs om a x h' s u' hv' e') A hlA = 1 :=
    frameDet_chartFrame_eq_one ob hs om a x h s u' u hv' hv e' e A hA hlA
  have c1 := frameDet_comp (frLift ob hs om a x h s u hv e θ hl d) (frAt ob hs om a x h s u hv e)
    (frAt ob hs om a x h' s u' hv' e') hl hlA
  have c2 := frameDet_comp (frLift ob hs om a x h s u hv e θ hl d) (frLift ob hs om a x h' s u' hv' e' θ' hl' d')
    (frAt ob hs om a x h' s u' hv' e') hα hl'
  rw [nb, p1, mul_one] at c1
  rw [p2, one_mul] at c2
  rw [← c2, ← frameDet_congr _ _ hc (orderLinear_comp₂ hl hlA) (orderLinear_comp₂ hα hl')]
  exact c1
end

variable {c : UnitaryAlgebraSetting} {T : UnitarySimilitudeShimura.Tower c.C c.I} {L : ShimuraTowerIdentification₂ c T} {w : Pl c.k} {ψ : Spl c.B c.D.N w} {i : Lev c.D}
  {S : Sh i (sW w)} {M : UnitarySimilitudeShimura.Model T c.E₀ (c.b.K i) ψ} {e : M.X ≅ S.X} {ω : UnitaryShimuraModels.Coc S.X}
  {en : ∀ q : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k), ∃ u, UnitaryShimuraModels.IsImageAtLevel₂ i q u}

theorem isogFam_K (rc : RelCalc) (hLv : ∀ (p : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k)) (u : UnitaryShimuraModels.NaiveModuliObject₂ i Qb), UnitaryShimuraModels.IsImageAtLevel₂ i p u →
      (T.pt (c.b.K i) (L.cls p)).1 ≫ M.j ≫ e.hom ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) u)
    (l : Loc c.D w) (ob : UnitaryShimuraModels.ModuliObjectBaseChange) (om : UnitaryShimuraModels.HodgeBundleData S ω) (a0 : (UnitarySimilitudeShimura.Sp Qb ⟶ M.X) → ω.I)
    (ha0 : ∀ x, ⊤ ≤ x ⁻¹ᵁ trU e ω (a0 x)) (p : T.Pt) (x : UnitarySimilitudeShimura.UnitarySimilitudeGroupType c.B c.C) (hx : x ∈ c.b.K i) :
    isogFam L e ω en hLv l ob om a0 ha0 p x = 1 := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain rfl : x = c.b.eG a := hxa.symm
  have hK : T.pt (c.b.K i) p = T.pt (c.b.K i) (T.act p (c.b.eG a)) :=
    (T.pt_eq _ p _ (UnitaryShimuraModels.ModelsAtPlaces.sm_level_of_shimuraTowerIdentification c L i)).2 ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  have hrel := relBy_lift L (liftOf L) (liftOf_cls L) p (c.b.eG a)
  rw [MulEquiv.symm_apply_apply] at hrel
  obtain ⟨α, hmid, hrb⟩ := relBy_mid rc ha hrel
  show isogenyFactor _ _ (c.b.eG.symm (c.b.eG a)) = 1
  rw [MulEquiv.symm_apply_apply]
  refine isogenyFactor_eq_one _ _ hrb.2.1 (m := 1) (by rw [one_nsmul]; exact hrb) ?_
  unfold frameOf
  rw [detF_castS]
  obtain ⟨ψi, hψi⟩ := exists_inv (levelIsoOfLift L en p)
  obtain ⟨hI, hO, hNB⟩ := transported_levelIso_orderLinear (θ := levelIsoOfLift L en p) (θ' := levelIsoOfLift L en (T.act p (c.b.eG a)))
    (isLevel_liftOf_objOf L en p).choose_spec (isLevel_liftOf_objOf L en (T.act p (c.b.eG a))).choose_spec
    hψi hmid
  have hc : Hom.comp (Hom.comp (levelIsoOfLift L en (T.act p (c.b.eG a))) (Hom.comp α ψi)) (levelIsoOfLift L en p) =
      Hom.comp (levelIsoOfLift L en (T.act p (c.b.eG a))) α :=
    Hom.ext' (by rw [Hom.comp_m, Hom.comp_m, Hom.comp_m, Hom.comp_m, hψi, Category.assoc, IsIso.hom_inv_id_assoc])
  have := hI
  have ha' : a0 ((T.pt (c.b.K i) p).1 ≫ M.j) = a0 ((T.pt (c.b.K i) (T.act p (c.b.eG a))).1 ≫ M.j) := by rw [hK]
  have hx' : ptOf e p = ptOf e (T.act p (c.b.eG a)) := by unfold ptOf; rw [hK]
  have key := detF_frLift_eq_one ob (UnitaryShimuraModels.IntegralPointsContraction.isUnit_dis_of_ov l (localizationMap_liesOver l)) om ha' hx'
    (ptOf_top ω a0 ha0 p) (ptOf_top ω a0 ha0 (T.act p (c.b.eG a))) (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (objOf L en p)
    (objOf L en (T.act p (c.b.eG a))) (ptOf_pt hLv p) (ptOf_pt hLv (T.act p (c.b.eG a)))
    (lieEx_holds Qb _ (objOf L en p).X).1.some (lieEx_holds Qb _ (objOf L en (T.act p (c.b.eG a))).X).1.some
    (levelIsoOfLift L en p) (levelIsoOfLift_lin L en p) (levelIsoOfLift L en (T.act p (c.b.eG a))) (levelIsoOfLift_lin L en (T.act p (c.b.eG a)))
    (lieEx_holds Qb _ (liftOf L p).X).1.some (lieEx_holds Qb _ (liftOf L (T.act p (c.b.eG a))).X).1.some α hrb.2.1
    _ hNB hO hc
  exact key
end IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors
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
namespace IwahoriModel.IwahoriLevelModel₂.TorsionSectionDeterminant
open UnitarySimilitudeShimura UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels Crystallinity Crystallinity.ShimuraVarietyDatum FrameDeterminantsIsogenyFactors

theorem isogW_castP {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    {s s' : 𝓞 k →+* Ω} (h : s = s') (q q' : InfiniteLevelPoint₂ D s) (F : LieFr D s q.X q.i) (F' : LieFr D s q'.X q'.i) (δ : D.G) :
    isogenyFactor (p := castInfiniteLevelPoint₂ h q) (p' := castInfiniteLevelPoint₂ h q') (F.castFrame h) (F'.castFrame h) δ = isogenyFactor F F' δ := by
  subst h; rfl

theorem intFr_castS (c : Ctx) {s s' : 𝓞 c.k →+* c.Ω} (h : s = s') {X : AbS c.Ω c.D.g} {i : c.D.O →+* End X}
    {F : LieFr c.D s X i} (hF : IntFr c F) : IntFr c (F.castFrame h) := by
  subst h; exact hF

theorem kerS_eq {c : UnitaryAlgebraSetting} {w : Pl c.k} {l : Loc c.D w} {ψ : Spl c.B c.D.N w} (hl : c.b.IsLoc l ψ) (δ : c.D.G)
    {Fs : Finset (Fin c.D.N → Ew c.k w)} (hR : IsReps (l.cw δ⁻¹) Fs) :
    kerS ψ (c.b.eG δ) = ↑(Fs.image fun y : Fin c.D.N → Ew c.k w => (y : TorsionPointQuotient c.k w c.D.N)) := by
  ext x
  simp only [kerS, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, ← hl.1]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h1 := hR.2.2 (l.cw δ *ᵥ y) (by
      rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]; exact hy)
    obtain ⟨y', h2, h3⟩ := h1
    exact ⟨y', h2, (QuotientAddGroup.eq_iff_sub_mem.2 h3).symm⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨l.cw δ⁻¹ *ᵥ y, hR.1 y hy, ?_⟩
    rw [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]

theorem isogVal_of (ci : ChartInt) (rx : RepsEx) (vr : ValRel) : IsogVal := by
  intro c T L w l ψ i hi S hp X H hN M hl hs hpr hf ob en e h1 hLv h3 ω om a0 ha0 ν hν hv v p δ a a' hI ha ha'
  have g0 := c.b.eG.surjective δ
  obtain ⟨δ, rfl⟩ := g0
  have hI' : UnitaryShimuraModels.IsIntegralMatrix₅ (l.cw δ⁻¹) := by rw [hl.1, map_inv]; exact hI
  have c1 : ∀ q b, ⊤ ≤ (M.red v q).1 ⁻¹ᵁ trU e ω b → ⊤ ≤ (Cx.red (X v) hi S hp L H hN q).1 ⁻¹ᵁ ω.U b := fun q b hb => by
    rw [← h3, Scheme.Hom.comp_preimage]; exact hb
  have g1 := ci c T L w l ψ i hi S hp v (X v) H hN M ob en e hLv ω om p a (c1 _ _ ha)
  obtain ⟨h, hF⟩ := g1
  have g2 := ci c T L w l ψ i hi S hp v (X v) H hN M ob en e hLv ω om (T.act p (c.b.eG δ)) a' (c1 _ _ ha')
  obtain ⟨h', hF'⟩ := g2
  have g3 := rx c.k c.D w l δ
  obtain ⟨Fs, hR⟩ := g3
  have r1 : Rel δ (liftOf L p) (liftOf L (T.act p (c.b.eG δ))) := by
    have := relBy_lift L (liftOf L) (liftOf_cls L) p (c.b.eG δ)
    rwa [MulEquiv.symm_apply_apply] at this
  have key := vr ((X v).ctx hi) (ν v) _ _ _ _ ((Cx.fam (X v) hi S hp L H hN).M p)
    ((Cx.fam (X v) hi S hp L H hN).M (T.act p (c.b.eG δ))) δ
    ((frameAt L e ω en hLv l ob om a p h).castFrame (X v).eq.symm)
    ((frameAt L e ω en hLv l ob om a' (T.act p (c.b.eG δ)) h').castFrame (X v).eq.symm) Fs (FamilyZeroSectionValuation.nv_of (X v) hi hν)
    r1 (rel_inv L r1) hI' (intFr_castS _ _ hF) (intFr_castS _ _ hF') hR
  have e1 := isogW_castP (X v).eq.symm (liftOf L p) (liftOf L (T.act p (c.b.eG δ)))
    (frameAt L e ω en hLv l ob om a p h) (frameAt L e ω en hLv l ob om a' (T.act p (c.b.eG δ)) h') δ
  have e2 := isogenyWeight_eq_frameFactor_div L e ω en hLv l ob om a0 ha0 a a' p (c.b.eG δ) h h'
  rw [MulEquiv.symm_apply_apply] at e2
  have key2 := (congrArg (ν v) (e1.trans e2)).symm.trans key
  have hM : ∀ q b, ⊤ ≤ ptOf e q ⁻¹ᵁ ω.U b → ⊤ ≤ ((T.pt (c.b.K i) q).1 ≫ M.j) ⁻¹ᵁ trU e ω b := fun q b hb => by
    rw [ptOf_eq, Scheme.Hom.comp_preimage] at hb; exact hb
  have n1 := frFam_ne (trG e ω) a0 ha0 _ a (hM _ _ h)
  have n2 := frFam_ne (trG e ω) a0 ha0 _ a' (hM _ _ h')
  have n3 : isogFam L e ω en hLv l ob om a0 ha0 p (c.b.eG δ) ≠ 0 := isogOf_ne L _ (liftOf_cls L) _ _ _
  have e3 := (nu_div hν v (mul_ne_zero n3 n1) n2).trans (congrArg (· - _) (hν.mul v _ _ n3 n1))
  have e4 : ∑ᶠ x ∈ kerS ψ (c.b.eG δ), torsionPointValuation L hi S hp X H hN ν v p x =
      ∑ y ∈ Fs, zv ((X v).ctx hi) (ν v) ((Cx.fam (X v) hi S hp L H hN).M p) (l.col y) := by
    rw [kerS_eq hl δ hR, finsum_mem_coe_finset, Finset.sum_image fun y hy y' hy' hyy =>
      hR.2.1 y hy y' hy' (QuotientAddGroup.eq_iff_sub_mem.1 hyy)]
    exact Finset.sum_congr rfl fun y _ => FamilyZeroSectionValuation.familyValuation_mk L hi S hp X H hN ν v p y
  have e5 := e3.symm.trans (key2.trans (congrArg ((c.D.N : ℝ) * ·) e4.symm))
  beta_reduce at e5
  linarith

theorem isogK_of_relCalc (rc : RelCalc) : IsogK := by
  intro c T L w l ψ i hi S hp X H hN M hl hs hpr hf ob en e h1 hLv h3 ω om a0 ha0 ν hν hv p x hx
  exact isogFam_K rc hLv l ob om a0 ha0 p x hx

theorem isogRest_of (hK : IsogK) (hV : IsogVal) (hP : NonPolarizableAndCovers.IsogPi) (hR : NonPolarizableAndCovers.IsogReg) : IsogRest := by
  intro c T L w l ψ i hi S hp X H hN M hl hs hpr hf ob en e h1 hLv h3 ω om a0 ha0 ν hν hv
  exact ⟨hK c T L w l ψ i hi S hp X H hN M hl hs hpr hf ob en e h1 hLv h3 ω om a0 ha0 ν hν hv,
    hV c T L w l ψ i hi S hp X H hN M hl hs hpr hf ob en e h1 hLv h3 ω om a0 ha0 ν hν hv,
    hP c T L w l ψ i hi S hp X H hN M hl hs hpr hf ob en e h1 hLv h3 ω om a0 ha0 ν hν hv,
    hR c T L w l ψ i hi S hp X H hN M hl hs hpr hf ob en e h1 hLv h3 ω om a0 ha0 ν hν hv⟩

theorem familyFrameDeterminants_of_parts (om : HodgeBundleExists₂) (ob : ModuliObjectBaseChange) (en : Entry) (rc : RelCalc) (ci : ChartInt) (rx : RepsEx) (vr : ValRel)
    (hP : NonPolarizableAndCovers.IsogPi) (hR : NonPolarizableAndCovers.IsogReg) : FamilyFrameDeterminants :=
  familyFrameDeterminants_of_rest om ob en (isogRest_of (isogK_of_relCalc rc) (isogVal_of ci rx vr) hP hR)
end IwahoriModel.IwahoriLevelModel₂.TorsionSectionDeterminant
end
end
section
open scoped TensorProduct
noncomputable section
namespace ReciprocityAssembly.QuadraticEndomorphisms
variable {R V W : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

theorem quad_v (f : Module.End R V) (α α' : R)
    (hq : (f - α • (1 : Module.End R V)) * (f - α' • (1 : Module.End R V)) = 0) (v : V) :
    f (f v - α' • v) = α • (f v - α' • v) := by
  have := congrArg (fun e => e v) hq
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul,
    LinearMap.zero_apply] at this
  simp only [map_sub, map_smul]
  linear_combination (norm := module) this

theorem quad_end (f : Module.End R V) (α α' : R)
    (hq : (f - α • (1 : Module.End R V)) * (f - α' • (1 : Module.End R V)) = 0) :
    f * f = (α + α') • f - (α * α') • (1 : Module.End R V) := by
  ext v
  have := quad_v f α α' hq v
  simp only [map_sub, map_smul] at this
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, add_smul, mul_smul]
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  linear_combination (norm := module) this

theorem lTensor_eq_smul_on_eigenvectors (f g : Module.End R V) (α α' c : R) (u : Rˣ) (hu : α - α' = u)
    (hq : (f - α • (1 : Module.End R V)) * (f - α' • (1 : Module.End R V)) = 0)
    (hg : ∀ v, f v = α • v → g v = c • v) (x : W ⊗[R] V)
    (hx : (f - α • (1 : Module.End R V)).lTensor W x = 0) : g.lTensor W x = c • x := by
  set P : Module.End R V := ((u⁻¹ : Rˣ) : R) • (f - α' • (1 : Module.End R V)) with hP
  have h1 : g ∘ₗ P = c • P := by
    ext v
    apply hg
    simp only [hP, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_smul]
    have := quad_v f α α' hq v
    simp only [map_sub, map_smul] at this ⊢
    rw [this, smul_comm]
  have hx' : f.lTensor W x = α • x := by
    rw [LinearMap.lTensor_sub, LinearMap.lTensor_smul, Module.End.one_eq_id, LinearMap.lTensor_id,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hx
    exact hx
  have h2 : P.lTensor W x = x := by
    rw [hP, LinearMap.lTensor_smul, LinearMap.lTensor_sub, LinearMap.lTensor_smul, Module.End.one_eq_id,
      LinearMap.lTensor_id, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hx',
      ← sub_smul, hu, smul_smul, Units.inv_mul, one_smul]
  rw [← h2, ← LinearMap.lTensor_comp_apply, h1, LinearMap.lTensor_smul, LinearMap.smul_apply]

theorem minus (f : Module.End R V) (α α' r : R)
    (hq : (f - α • (1 : Module.End R V)) * (f - α' • (1 : Module.End R V)) = 0) (hr : IsUnit (α' - r)) (j : ℕ)
    (x : W ⊗[R] V) (hx : ((f - r • (1 : Module.End R V)) ^ j).lTensor W x = 0) :
    (f - α • (1 : Module.End R V)).lTensor W x = 0 := by
  set t := (f - α • (1 : Module.End R V)).lTensor W x with ht
  have hff := congrArg (fun e => e.lTensor W) (quad_end f α α' hq)
  simp only [LinearMap.lTensor_mul, LinearMap.lTensor_sub, LinearMap.lTensor_smul, Module.End.one_eq_id,
    LinearMap.lTensor_id] at hff
  have hFt : f.lTensor W t = α' • t := by
    have e := congrArg (fun e => e x) hff
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at e
    rw [ht, LinearMap.lTensor_sub, LinearMap.lTensor_smul, Module.End.one_eq_id, LinearMap.lTensor_id,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, e]
    module
  have hpow : ∀ n : ℕ, ((f - r • (1 : Module.End R V)) ^ n).lTensor W t = (α' - r) ^ n • t := by
    intro n
    induction n with
    | zero => simp [Module.End.one_eq_id]
    | succ n ih =>
      rw [pow_succ', LinearMap.lTensor_mul, Module.End.mul_apply, ih, map_smul, LinearMap.lTensor_sub,
        LinearMap.lTensor_smul, Module.End.one_eq_id, LinearMap.lTensor_id, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, hFt, pow_succ', ← sub_smul, smul_smul, mul_comm]
  have hc : Commute ((f - r • (1 : Module.End R V)) ^ j) (f - α • (1 : Module.End R V)) := by
    apply Commute.pow_left
    show (f - r • 1) * (f - α • 1) = (f - α • 1) * (f - r • 1)
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub, smul_smul, mul_comm α r]
    abel
  have h0 : ((f - r • (1 : Module.End R V)) ^ j).lTensor W t = 0 := by
    rw [ht, ← Module.End.mul_apply, ← LinearMap.lTensor_mul, hc.eq, LinearMap.lTensor_mul, Module.End.mul_apply, hx,
      map_zero]
  rw [hpow] at h0
  exact (hr.pow j).smul_left_cancel.1 (h0.trans (smul_zero _).symm)
end ReciprocityAssembly.QuadraticEndomorphisms
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS NumberField
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
namespace ReciprocityAssembly.PlusPartSplitting
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel TrivSqZeroExt IsLocalRing NearbyCycles.IsogenyKernelPoints

theorem kill (c : Ctx) (B : c.B) {W : Type} [AddCommGroup W] [Module B.O W] (n j : ℕ)
    (hn : WithZero.exp (-j : ℤ) ≤ Valued.v (n : Kw c.w)) (y : 𝓞 c.k) (hy : y ∈ c.w.asIdeal ^ j) (s : W)
    (hs : n • s = 0) : B.s₀ y • s = 0 := by
  obtain ⟨q, hq⟩ := UnitaryShimuraModels.IgusaReduction.val_dvd c.l (UnitaryShimuraModels.IntegralPointsContraction.ov0 B) (a := y) (b := (n : 𝓞 c.k))
    (le_trans ((UnitaryShimuraModels.IgusaReduction.val_mem y j).2 hy) (by rw [map_natCast]; exact hn))
  rw [hq, mul_comm, mul_smul, map_natCast, Nat.cast_smul_eq_nsmul, hs, smul_zero]

theorem lTensor_natCast_apply {R V W : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (n : ℕ)
    (x : W ⊗[R] V) : (n : Module.End R V).lTensor W x = n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, LinearMap.lTensor_add, LinearMap.add_apply, ih, Module.End.one_eq_id,
      LinearMap.lTensor_id, LinearMap.id_apply, succ_nsmul]

theorem split_kill {R V W : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (f g h : Module.End R V) (n : ℕ) (x : W ⊗[R] V) (hg : g.lTensor W x = 0) (hn : n • x = 0) :
    (f * g + h * (n : Module.End R V)).lTensor W x = 0 := by
  rw [LinearMap.lTensor_add, LinearMap.lTensor_mul, LinearMap.lTensor_mul, LinearMap.add_apply,
    Module.End.mul_apply, Module.End.mul_apply, hg, map_zero, zero_add, lTensor_natCast_apply, hn, map_zero]

end ReciprocityAssembly.PlusPartSplitting
namespace ReciprocityAssembly.PlusPartSplitting
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel TrivSqZeroExt IsLocalRing NearbyCycles.IsogenyKernelPoints
attribute [local instance] opMod opMod_central

set_option maxHeartbeats 800000 in
theorem plusK_holds : FirstOrderPlusKernelIff := by
  intro c B p p' M M' φ j hBig Mod _ _
  let _ := sqZeroExtAlgebraAlong B.inc Mod
  intro x hx0
  obtain ⟨ψ, n, hn0, hψφ, hnv⟩ := hBig
  obtain ⟨d, Dv, h1, h2, -⟩ := M.kott
  have hI := iz_mul_self_eq_bot (R := c.𝒪) Mod
  obtain ⟨s, rfl⟩ := AddMonoidHom.mem_range.1 ((d.range _ (IZ c.𝒪 Mod) hI x).2 hx0)
  have hact : ∀ b : c.D.O, Hom.app (End.h (M.u.i b)) _ (d.τ _ (IZ c.𝒪 Mod) hI s) =
      d.τ _ (IZ c.𝒪 Mod) hI ((Dv b).lTensor (IZ c.𝒪 Mod) s) :=
    fun b => (infKer_holds _ _ _ _ _ d d (End.h (M.u.i b)) (Dv b) (h1 b) _ (IZ c.𝒪 Mod) hI).1 s
  have hinj := d.inj _ (IZ c.𝒪 Mod) hI
  set α := B.s₀ (c.D.τ c.D.a) with hα
  set α' := B.s₀ (c.D.τ c.D.a') with hα'
  have hq : (Dv c.D.a - α • (1 : Module.End B.O d.V)) * (Dv c.D.a - α' • (1 : Module.End B.O d.V)) = 0 := by
    have := UnitaryShimuraModels.Obj.quad c.D Dv B.s₀
    simpa only [Algebra.algebraMap_eq_smul_one] using this
  obtain ⟨u, hu⟩ := UnitaryShimuraModels.GaloisDescentOfHomomorphisms.isUnit_structureMap_dis c B
  have hdu : α - α' = u := by rw [hu, Dat.dis, map_sub]
  rw [plus_iff d _ (IZ c.𝒪 Mod) hI (M.u.i c.D.a) (Dv c.D.a) (h1 c.D.a) (σZ B.inc Mod (B.inc α)) α
    (σZ_I B.inc Mod α) s]
  have htor : Loc.Tor c.l M.u.i j (d.τ _ (IZ c.𝒪 Mod) hI s) ↔
      (Dv ((c.l.b₀ : c.D.O) ^ j)).lTensor (IZ c.𝒪 Mod) s = 0 ∧ c.l.p ^ j • s = 0 := by
    unfold Loc.Tor orderActionOnPoints
    rw [hact, ← map_nsmul, ← map_zero (d.τ _ (IZ c.𝒪 Mod) hI), hinj.eq_iff, hinj.eq_iff]
  show _ ↔ _ ∧ _
  rw [htor]
  constructor
  · rintro ⟨hφ, hp⟩
    refine ⟨hφ, ?_⟩
    have hns : n • s = 0 := by
      apply hinj
      rw [map_nsmul, map_zero, ← UnitaryShimuraModels.Cl.app_nsmul_id n _ (d.τ _ (IZ c.𝒪 Mod) hI s), ← hψφ, Hom.comp_app, hφ, map_zero]
    have hc := fun z : c.D.Z => ReciprocityAssembly.QuadraticEndomorphisms.lTensor_eq_smul_on_eigenvectors (Dv c.D.a) (Dv z) α α' (B.s₀ (c.D.τ z)) u hdu hq (h2 z) s hp
    constructor
    · rw [← SubmonoidClass.coe_pow, hc, ReciprocityAssembly.PlusPartSplitting.kill c B n j hnv _ (by rw [map_pow]; exact Ideal.pow_mem_pow (UnitaryShimuraModels.IntegralPointsContraction.b0_mem c.l) j) s hns]
    · have := ReciprocityAssembly.PlusPartSplitting.kill c B n j hnv ((c.l.p : 𝓞 c.k) ^ j) (Ideal.pow_mem_pow c.l.p_mem j) s hns
      rwa [map_pow, map_natCast, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at this
  · rintro ⟨hφ, hb, hp⟩
    refine ⟨hφ, ?_⟩
    have hπ : c.D.τ c.l.π ∈ c.w.asIdeal := by rw [Loc.π, map_sub, map_intCast]; exact c.l.r_mem
    obtain ⟨z₁, z₂, hz⟩ := (c.l.τ_pow j (c.l.π ^ j)).1 (by rw [map_pow]; exact Ideal.pow_mem_pow hπ j)
    have hun : IsUnit (α' - (c.l.r : B.O)) := by
      have e : α' - (c.l.r : B.O) = B.s₀ (c.D.τ c.D.a' - c.l.r) := by rw [map_sub, map_intCast]
      rw [e]
      apply unit_of_notMem c B
      intro hm
      apply c.l.dis_notMem
      have := c.w.asIdeal.sub_mem c.l.r_mem hm
      rwa [sub_sub_sub_cancel_right] at this
    apply ReciprocityAssembly.QuadraticEndomorphisms.minus (Dv c.D.a) α α' (c.l.r : B.O) hq hun j s
    have hDπ : (Dv c.D.a - ((c.l.r : B.O)) • (1 : Module.End B.O d.V)) ^ j = Dv ((c.l.π ^ j : c.D.Z) : c.D.O) := by
      rw [SubmonoidClass.coe_pow, map_pow, Loc.π]
      congr 1
      push_cast
      rw [map_sub, map_intCast]
      ext v
      simp [Int.cast_smul_eq_zsmul]
    have e0 : ((c.l.π ^ j : c.D.Z) : c.D.O) = (z₁ : c.D.O) * (c.l.b₀ : c.D.O) ^ j +
        (z₂ : c.D.O) * ((c.l.p ^ j : ℕ) : c.D.O) := by
      rw [hz, mul_comm (c.l.b₀ ^ j) z₁, mul_comm _ z₂]
      push_cast
      rfl
    rw [hDπ, e0, map_add, map_mul, map_mul, map_natCast]
    exact ReciprocityAssembly.PlusPartSplitting.split_kill _ _ _ _ s hb hp
end ReciprocityAssembly.PlusPartSplitting
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS NumberField
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
namespace NearbyCycles.IsogenyKernelPoints
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel TrivSqZeroExt IsLocalRing
attribute [local instance] opMod opMod_central

namespace OrdinaryIdempotent

theorem appMap {R : Type} [CommRing R] {g : ℕ} {X : AbS R g} (e : Hom X X) {T T' : Type} [CommRing T] [Algebra R T]
    [CommRing T'] [Algebra R T'] (h : T →ₐ[R] T') (x : X.P T) :
    Hom.app e _ (P.map X h x) = P.map X h (Hom.app e _ x) := Hom.app_res e _ _ x

theorem ordIdem {R : Type} [CommRing R] [IsLocalRing R] {g : ℕ} (X : AbS R g)
    (S : ∀ (T : Type) [CommRing T] [Algebra R T], X.P T → Prop) (𝒦 : Type) [CommRing 𝒦] [Algebra R 𝒦]
    [Module.Finite R 𝒦] [Module.Free R 𝒦] (k₀ : X.P 𝒦) (ε : 𝒦 →ₐ[R] 𝒦) (hε : ε.comp ε = ε)
    (hS : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T),
      S T x ↔ ∃ h : 𝒦 →ₐ[R] T, h.comp ε = h ∧ P.map X h k₀ = x)
    (huniq : ∀ (T : Type) [CommRing T] [Algebra R T] (h h' : 𝒦 →ₐ[R] T), P.map X h k₀ = P.map X h' k₀ → h = h') :
    ∃ d, Ord X S d := by
  have hfix : ∀ y, ε (ε y) = ε y := fun y => AlgHom.congr_fun hε y
  have hsurj : Function.Surjective ε.rangeRestrict := ε.rangeRestrict_surjective
  have hsplit : ε.rangeRestrict.toLinearMap.comp ε.range.val.toLinearMap = LinearMap.id := by
    ext ⟨a, y, rfl⟩
    exact hfix y
  haveI : Module.Projective R ε.range :=
    Module.Projective.of_split ε.range.val.toLinearMap ε.rangeRestrict.toLinearMap hsplit
  haveI : Module.Finite R ε.range := Module.Finite.of_surjective ε.rangeRestrict.toLinearMap hsurj
  haveI : Module.FinitePresentation R ε.range := Module.finitePresentation_of_projective R _
  haveI : Module.Free R ε.range := Module.free_of_flat_of_isLocalRing
  refine ⟨Module.finrank R ε.range, ε.range, inferInstance, inferInstance, P.map X ε.rangeRestrict k₀,
    inferInstance, inferInstance, rfl, fun T _ _ x => ⟨?_, ?_⟩⟩
  · rw [hS]
    constructor
    · rintro ⟨h, hh, rfl⟩
      refine ⟨h.comp ε.range.val, ?_⟩
      have e : (h.comp ε.range.val).comp ε.rangeRestrict = h := by
        ext y; exact AlgHom.congr_fun hh y
      rw [UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp, e]
    · rintro ⟨h', rfl⟩
      refine ⟨h'.comp ε.rangeRestrict, ?_, (UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp _ _ _ _).symm⟩
      ext y
      show h' (ε.rangeRestrict (ε y)) = h' (ε.rangeRestrict y)
      congr 1
      exact Subtype.ext (hfix y)
  · intro h₁ h₂ e
    rw [UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp, UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp] at e
    have e' := huniq _ _ _ e
    ext a
    obtain ⟨y, rfl⟩ := hsurj a
    exact AlgHom.congr_fun e' y

end OrdinaryIdempotent

theorem retOrd_holds : RetOrd := by
  intro R _ _ g X Sp n e hO hE
  obtain ⟨𝒯, _, _, x₀, hfin, hfree, -, hrep⟩ := hO
  have hsp : Sp 𝒯 x₀ := ((hrep 𝒯 x₀).1).2 ⟨AlgHom.id R 𝒯, UnitaryShimuraModels.FiniteSubgroupOrder.pmap_id X x₀⟩
  obtain ⟨s, hs⟩ := ((hrep 𝒯 (Hom.app e _ x₀)).1).1 (hE 𝒯 x₀ hsp).1
  have huniq : ∀ (T : Type) [CommRing T] [Algebra R T] (h h' : 𝒯 →ₐ[R] T),
      P.map X h x₀ = P.map X h' x₀ → h = h' := fun T _ _ h h' => (hrep T (P.map X h x₀)).2 h h'
  have hact : ∀ (T : Type) [CommRing T] [Algebra R T] (h : 𝒯 →ₐ[R] T),
      Hom.app e _ (P.map X h x₀) = P.map X (h.comp s) x₀ := by
    intro T _ _ h
    rw [OrdinaryIdempotent.appMap, ← hs, UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp]
  have hss : s.comp s = s := by
    apply huniq
    rw [← hact, hs, (hE 𝒯 x₀ hsp).2, ← hs]
  refine OrdinaryIdempotent.ordIdem X _ 𝒯 x₀ s hss (fun T _ _ x => ?_) huniq
  constructor
  · rintro ⟨hx, hfx⟩
    obtain ⟨h, rfl⟩ := ((hrep T x).1).1 hx
    refine ⟨h, ?_, rfl⟩
    apply huniq
    rw [← hact, hfx]
  · rintro ⟨h, hh, rfl⟩
    refine ⟨((hrep T _).1).2 ⟨h, rfl⟩, ?_⟩
    rw [hact, hh]

end NearbyCycles.IsogenyKernelPoints
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS NumberField
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
namespace NearbyCycles.OppositeActionAnnihilation
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel TrivSqZeroExt IsLocalRing
attribute [local instance] opMod opMod_central
section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k}

theorem kill {l : Loc D w} {j : ℕ} {R : Type} [CommRing R] {X : AbS R D.g} {i : D.O →+* End X}
    {T : Type} [CommRing T] [Algebra R T] {x : X.P T} (hx : Loc.Tor l i j x) (b : D.O)
    (hb : UnitaryShimuraModels.FiniteAlgebraDimension.EntriesValuationLE (WithZero.exp (-j : ℤ)) (l.ρ b).unop) : orderActionOnPoints i b x = 0 := by
  obtain ⟨b₁, b₂, rfl⟩ := (l.ρ_ker j b).1 hb
  have c1 : Commute ((l.b₀ : D.O) ^ j) b₁ := Commute.pow_left (Subring.mem_center_iff.1 l.b₀.2 b₁).symm j
  have c2 : Commute ((l.p : D.O) ^ j) b₂ := Commute.pow_left (Nat.cast_commute l.p b₂) j
  rw [UnitaryShimuraModels.IsogenyPointLifting.orderActionOnPoints_add, c1.eq, c2.eq, UnitaryShimuraModels.IsogenyPointLifting.orderActionOnPoints_mul, UnitaryShimuraModels.IsogenyPointLifting.orderActionOnPoints_mul, hx.1, UnitaryShimuraModels.IsogenyPointLifting.orderActionOnPoints_zero_right,
    ← Nat.cast_pow, UnitaryShimuraModels.IsogenyPointLifting.orderActionOnPoints_natCast, hx.2, UnitaryShimuraModels.IsogenyPointLifting.orderActionOnPoints_zero_right, add_zero]

theorem actP_sum {R : Type} [CommRing R] {X : AbS R D.g} (i : D.O →+* End X)
    {T : Type} [CommRing T] [Algebra R T] (x : X.P T) (f : Fin D.N → D.O) :
    orderActionOnPoints i (∑ a, f a) x = ∑ a, orderActionOnPoints i (f a) x := by
  induction (Finset.univ : Finset (Fin D.N)) using Finset.induction_on with
  | empty => simpa using UnitaryShimuraModels.IsogenyPointLifting.orderActionOnPoints_natCast i 0 x
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, UnitaryShimuraModels.IsogenyPointLifting.orderActionOnPoints_add, ih]

theorem unop_sub (l : Loc D w) (b b' : D.O) : (l.ρ (b - b')).unop = (l.ρ b).unop - (l.ρ b').unop := by
  rw [map_sub, MulOpposite.unop_sub]

theorem unop_mul (l : Loc D w) (b b' : D.O) : (l.ρ (b * b')).unop = (l.ρ b').unop * (l.ρ b).unop := by
  rw [map_mul, MulOpposite.unop_mul]

end
end NearbyCycles.OppositeActionAnnihilation
namespace NearbyCycles.IsogenyKernelPoints
open NearbyCycles.OppositeActionAnnihilation
theorem morAct_holds : MorAct := by
  intro k _ _ D w l j E R _ X Y i i' φ hE hφ T _ _ x hx
  have hS : ∀ m m', UnitaryShimuraModels.FiniteAlgebraDimension.EntriesValuationLE (WithZero.exp (-j : ℤ)) ((l.ρ (E m m')).unop - Matrix.single m m' (1 : Kw w)) :=
    fun m m' a b => hE m m' a b
  refine ⟨fun b => ⟨?_, ?_, ?_⟩, fun a a' m m' => ?_, ?_⟩
  · rw [UnitaryShimuraModels.IsogenyPointLifting.isOrderLinearHom_app hφ, hx.1, UnitaryShimuraModels.IsogenyPointLifting.orderActionOnPoints_zero_right]
  · rw [← UnitaryShimuraModels.IsogenyPointLifting.orderActionOnPoints_mul, (Commute.pow_left (Subring.mem_center_iff.1 l.b₀.2 b).symm j).eq,
      UnitaryShimuraModels.IsogenyPointLifting.orderActionOnPoints_mul, hx.2.1, UnitaryShimuraModels.IsogenyPointLifting.orderActionOnPoints_zero_right]
  · rw [← map_nsmul, hx.2.2, map_zero]
  · have key := UnitaryShimuraModels.FiniteAlgebraDimension.EntriesValuationLE.mul_sub (hS m m') (hS a a') (UnitaryShimuraModels.FiniteAlgebraDimension.smoothnessCriterion_single m m') (l.ρ_int (E a a'))
    split_ifs with h
    · subst h
      rw [← UnitaryShimuraModels.IsogenyPointLifting.orderActionOnPoints_mul, ← sub_eq_zero, ← UnitaryShimuraModels.FiniteSubgroupOrder.orderActionOnPoints_sub]
      apply kill hx.2
      rw [unop_sub, unop_mul]
      rw [Matrix.single_mul_single_same, mul_one] at key
      have e : (l.ρ (E m m')).unop * (l.ρ (E m' a')).unop - (l.ρ (E m a')).unop =
          ((l.ρ (E m m')).unop * (l.ρ (E m' a')).unop - Matrix.single m a' (1 : Kw w)) -
          ((l.ρ (E m a')).unop - Matrix.single m a' (1 : Kw w)) := by abel
      rw [e]
      intro p q
      rw [Matrix.sub_apply]
      exact Valued.v.map_sub_le (key p q) (hS m a' p q)
    · rw [← UnitaryShimuraModels.IsogenyPointLifting.orderActionOnPoints_mul]
      apply kill hx.2
      rw [unop_mul]
      rw [Matrix.single_mul_single_of_ne (h := h), sub_zero] at key
      exact key
  · rw [← actP_sum]
    conv_rhs => rw [← UnitaryShimuraModels.FiniteSubgroupOrder.orderActionOnPoints_one i x]
    rw [← sub_eq_zero, ← UnitaryShimuraModels.FiniteSubgroupOrder.orderActionOnPoints_sub]
    apply kill hx.2
    rw [unop_sub, map_sum, Finset.unop_sum, map_one, MulOpposite.unop_one]
    intro p q
    have e1 : (1 : Matrix (Fin D.N) (Fin D.N) (Kw w)) p q = ∑ c, Matrix.single c c (1 : Kw w) p q := by
      rw [Finset.sum_eq_single p (fun c _ hc => by simp [hc]) (by simp), Matrix.one_apply]
      by_cases h : p = q <;> simp [h]
    rw [Matrix.sub_apply, Matrix.sum_apply, e1, ← Finset.sum_sub_distrib]
    exact Valued.v.map_sum_le fun c _ => by rw [← Matrix.sub_apply]; exact hS c c p q
end NearbyCycles.IsogenyKernelPoints
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS NumberField
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
namespace NearbyCycles.TauAnnihilation
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel TrivSqZeroExt IsLocalRing

theorem kill_tau {S T : Type} [CommRing S] [CommRing T] [Algebra S T] {g : ℕ} {X : AbS S g} (d : X.Lie)
    (I : Ideal T) (h : I * I = ⊥) (n : ℕ) (hn : IsUnit (n : T)) (y : X.P T)
    (hy : P.map X (Ideal.Quotient.mkₐ S I) y = 0) (hny : n • y = 0) : y = 0 := by
  obtain ⟨s, rfl⟩ := (d.range T I h y).2 hy
  obtain ⟨c, hc⟩ := hn.exists_right_inv
  have hs : (n : S) • s = 0 := by
    apply d.inj T I h
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, map_zero, hny]
  let f : I →ₗ[S] I := (c • LinearMap.id : I →ₗ[T] I).restrictScalars S
  have hf : (n : S) • f = LinearMap.id := by
    refine LinearMap.ext fun a => Subtype.ext ?_
    simp [f, Algebra.smul_def, ← mul_assoc, hc]
  have e : s = ((n : S) • f).rTensor d.V s := by rw [hf, LinearMap.rTensor_id_apply]
  rw [e, LinearMap.rTensor_smul, LinearMap.smul_apply, ← LinearMap.map_smul, hs, map_zero, map_zero]

end NearbyCycles.TauAnnihilation
namespace NearbyCycles.IsogenyKernelPoints
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel TrivSqZeroExt IsLocalRing
attribute [local instance] opMod opMod_central
theorem unrG_holds : UnrG := by
  intro c ν B p p' M M' φ j E A _ _ x₀ ε hφ hB hE hR h0
  let _ := sqZeroExtAlgebraAlong (c.𝒪.subtype.comp B.inc) c.Ω
  intro u u' hu
  obtain ⟨d, -⟩ := M.kott
  have ex : ∀ v : A →ₐ[B.O] TrivSqZeroExt c.Ω c.Ω, G1 c.l M.u.i φ j (E 0 0) _ (P.map M.u.X v x₀) :=
    fun v => (hR _ _).1.2 ⟨v, rfl⟩
  apply (hR _ (P.map M.u.X u x₀)).2 u u'
  rw [← sub_eq_zero]
  refine NearbyCycles.TauAnnihilation.kill_tau d (IZ c.Ω c.Ω) (iz_mul_self_eq_bot _) (c.l.p ^ j) ?_ _ ?_ ?_
  · rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_natCast, isUnit_iff_ne_zero, Nat.cast_ne_zero]
    exact pow_ne_zero _ c.l.prime.ne_zero
  · have e : (Ideal.Quotient.mkₐ B.O (IZ c.Ω c.Ω)).comp u = (Ideal.Quotient.mkₐ B.O (IZ c.Ω c.Ω)).comp u' :=
      AlgHom.ext fun a => by
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        exact Ideal.Quotient.eq.2 (by rw [mem_sqZeroIdeal_iff, TrivSqZeroExt.fst_sub, hu a, sub_self])
    rw [map_sub, UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp, UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp, e, sub_self]
  · rw [smul_sub, (ex u).1.2.2, (ex u').1.2.2, sub_self]
end NearbyCycles.IsogenyKernelPoints
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitaryShimuraModels UnitaryShimuraModels.AbS FrameDeterminantsIsogenyFactors

namespace FrameDeterminantsIsogenyFactors

section
variable {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'} {g : ℕ} {X₀ : AbS R g} {X Y : AbS R' g}

theorem isBC_iso_comp {gA : X.A ⟶ X₀.A} (hb : IsBC φ X₀ X gA) (θ : Hom Y X) [IsIso (Hom.m θ)] :
    IsBC φ X₀ Y (Hom.m θ ≫ gA) := by
  refine ⟨?_, fun t x y => ?_⟩
  · have h1 : IsPullback (Hom.m θ) Y.f X.f (𝟙 _) := IsPullback.of_horiz_isIso ⟨by rw [Hom.over θ, Category.comp_id]⟩
    simpa using h1.paste_horiz hb.pb
  · have h := hb.add t (Hom.app θ t x) (Hom.app θ t y)
    rw [← map_add] at h
    simpa only [Hom.app_val, Category.assoc] using h
end

section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω} {A : Type} [CommRing A] {Y X : AbS Ω D.g} {iY : D.O →+* End Y} {iX : D.O →+* End X}

theorem intFr_frPull {φ : A →+* Ω} (θ : Hom Y X) [IsIso (Hom.m θ)] (hl : IsOrderLinearHom iY iX θ) (e : X.Lie)
    (b : Fin D.N → e.V) (hs : IsUnit (s D.dis)) (hb : Om.Fr b ((Adm.LieDifferentialRingHom e lieD_holds).comp iX (D.a : D.O)) (s (D.τ D.a)))
    (d₁ : Y.Lie) (h : NonPolarizableAndCovers.IntegralFrameLifts.IntFr φ (frOf D s iX e b hb)) : NonPolarizableAndCovers.IntegralFrameLifts.IntFr φ (frPull D s θ hl e b hs hb d₁) := by
  obtain ⟨X₀, i₀, gA, d₀, f₀, c₀, hbc, hlin, hc, hfr, htan⟩ := h
  have hi : ∀ c, Hom.m (End.h (iY c)) ≫ Hom.m θ = Hom.m θ ≫ Hom.m (End.h (iX c)) := fun c => by
    have := congrArg Hom.m (hl c); simpa using this
  have hp := (pull_ex θ hl e b hs hb d₁).choose_spec.1
  have e1 : (fun j => ((frOf D s iX e b hb).e j).1) = b := funext fun j => frOf_e (s := s) iX e b hb j
  have e2 : (fun j => ((frPull D s θ hl e b hs hb d₁).e j).1) = (pull_ex θ hl e b hs hb d₁).choose :=
    funext fun j => frOf_e (s := s) iY d₁ _ (pull_ex θ hl e b hs hb d₁).choose_spec.2 j
  rw [e1] at htan
  have t := Om.tan_comp htan hp
  rw [RingHom.id_comp] at t
  refine ⟨X₀, i₀, Hom.m θ ≫ gA, d₀, f₀, c₀, isBC_iso_comp hbc θ, fun c => ?_, hc, hfr, ?_⟩
  · rw [← Category.assoc, hi c, Category.assoc, hlin c, Category.assoc]
  · rw [e2]; exact t
end

theorem intFr_of_re (c : Ctx) {s₁ s' : 𝓞 c.k →+* c.Ω} (hs : s₁ = s') {X : AbS c.Ω c.D.g} {i : c.D.O →+* End X}
    (F : LieFr c.D s₁ X i) (B : c.B) (h : NonPolarizableAndCovers.IntegralFrameLifts.IntFr B.O.subtype F)
    (hc : ((B.s₀ (c.D.τ c.D.a) : B.O) : c.Ω) = s₁ (c.D.τ c.D.a)) : IntFr c (F.castFrame hs) := by
  subst hs
  obtain ⟨X₀, i₀, gA, d₀, f₀, c₀, hbc, hlin, hc₀, hfr, htan⟩ := h
  obtain rfl : c₀ = B.s₀ (c.D.τ c.D.a) := Subtype.ext (hc₀.trans hc.symm)
  exact ⟨B, X₀, i₀, gA, d₀, f₀, ⟨hbc, hlin, hfr, htan⟩⟩
end FrameDeterminantsIsogenyFactors

open UnitarySimilitudeShimura UnitaryShimuraModels.PointsWithModels Crystallinity Crystallinity.ShimuraVarietyDatum

theorem chartInt_holds : ChartInt := by
  intro c T L w l ψ i hi S hp v X H hN M ob en e hLv ω om p a hred
  have h := NonPolarizableAndCovers.IntegralFrameAtPoint.pt_top L hi hp X H hN e hLv p _ hred
  refine ⟨h, ?_⟩
  have ex := NonPolarizableAndCovers.IntegralFrameAtPoint.ext_pt L hi hp X H hN e hLv p _ hred
  obtain ⟨B, y, hy, hyU⟩ := ex
  have hA := NonPolarizableAndCovers.IntegralFrameLifts.frAt_int ob (UnitaryShimuraModels.IntegralPointsContraction.isUnit_dis_of_ov l (FrameDeterminantsIsogenyFactors.localizationMap_liesOver l)) om a (ptOf e p) h (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (objOf L en p)
    (ptOf_pt hLv p) (lieEx_holds Qb _ (objOf L en p).X).1.some B.O.subtype y hyU hy
  have hP := intFr_frPull (levelIsoOfLift L en p) (levelIsoOfLift_lin L en p) _ _
    ((UnitaryShimuraModels.IntegralPointsContraction.isUnit_dis_of_ov l (FrameDeterminantsIsogenyFactors.localizationMap_liesOver l)).map (UnitarySimilitudeShimura.LocalizedIntegers.toQ w))
    (frAt_fr ob (UnitaryShimuraModels.IntegralPointsContraction.isUnit_dis_of_ov l (FrameDeterminantsIsogenyFactors.localizationMap_liesOver l)) om a (ptOf e p) h (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (objOf L en p) (ptOf_pt hLv p)
      (lieEx_holds Qb _ (objOf L en p).X).1.some) (lieEx_holds Qb _ (liftOf L p).X).1.some hA
  refine intFr_of_re (X.ctx hi) (toQbar_comp_localizationMap w) _ B hP ?_
  rw [← B.inc_val]
  exact (congrArg (fun f => ((f (c.D.τ c.D.a) : X.𝒪) : Qb)) B.s_eq).trans
    (congrArg (fun f => f (sW w (c.D.τ c.D.a))) (Cx.r_toQ X))
end IwahoriModel.IwahoriLevelModel₂
end
end
section
open IwahoriModel (Rank)
variable [Rank]
namespace ReciprocityAssembly.IsogenyFrameDeterminants
open NearbyCycles.IsogenyKernelPoints IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel IwahoriModel.IwahoriLevelModel₂.TorsionSectionDeterminant IwahoriModel.LieDeterminantCokernel

theorem kerSpecPts : KerSpecPts :=
  asmK_holds UnitaryShimuraModels.Done.ordCalc (algK_of_algO (algO_of_locP_of_cotP locP_holds₂ cotP_holds)) retOrd_holds morAct_holds ReciprocityAssembly.PlusPartSplitting.plusK_holds
    ReciprocityAssembly.ReductionMarkingHom.natG tanG_holds unrG_holds ptsG_holds valP_holds

theorem lieDetKer : LieDetKer := lieDetKer_of_spec kerSpecPts

theorem valRel : ValRel :=
  valRel_of lieDetKer UnitaryShimuraModels.modelUniquenessDescent_holds UnitaryShimuraModels.isogOf_holds UnitaryShimuraModels.factor_holds detGenericFibreEqDetDifferential_holds (intDet_of UnitaryShimuraModels.modelUniquenessDescent_holds) modelIntegralFrame_holds
    (isogCen_of cenDet_holds)

theorem isogVal : IsogVal := isogVal_of chartInt_holds repsEx_holds₂ valRel

theorem isogK_holds : IsogK := isogK_of_relCalc UnitaryShimuraModels.Done.relCalc

theorem isogRest (hP : NonPolarizableAndCovers.IsogPi) (hR : NonPolarizableAndCovers.IsogReg) : IsogRest := isogRest_of isogK_holds isogVal hP hR

open NonPolarizableAndCovers in
theorem isogRest_holds : IsogRest := isogRest isogPi_holds isogReg_holds

theorem familyFrameDeterminants_holds : FamilyFrameDeterminants := familyFrameDeterminants_of_rest UnitaryShimuraModels.Done.hodgeBundleExists_holds₂ UnitaryShimuraModels.Done.moduliObjectBaseChange_holds UnitaryShimuraModels.Done.entry isogRest_holds
end ReciprocityAssembly.IsogenyFrameDeterminants
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
variable [Rank]
namespace ReciprocityAssembly.LevelConjugation
open UnitarySimilitudeShimura IwahoriModel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriDoubleCosetMatrices
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
theorem LevelConjugationMatrices.int_inv {A A' : Matrix (Fin N) (Fin N) (Ew k w)} (h : A * A' = 1) (hA : IsIntegralLocalMatrix₂ A)
    (hd : Valued.v A.det = 1) : IsIntegralLocalMatrix₂ A' :=
  B1.inv_int (a := ⟨A, A', h, mul_eq_one_comm.1 h⟩) hA hd

theorem LevelConjugationMatrices.det_unit {A A' : Matrix (Fin N) (Fin N) (Ew k w)} (h : A * A' = 1) (hA : IsIntegralLocalMatrix₂ A) (hA' : IsIntegralLocalMatrix₂ A') :
    Valued.v A.det = 1 :=
  B1.valuation_det_eq_one_of_mem_integralGLSet (g := ⟨A, A', h, mul_eq_one_comm.1 h⟩) ⟨hA, hA'⟩

theorem LevelConjugationMatrices.det_conj {R : Type} [CommRing R] {P P' X : Matrix (Fin N) (Fin N) R} (h : P' * P = 1) :
    (P' * X * P).det = X.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, h, Matrix.det_one, one_mul]

theorem LevelConjugationMatrices.conj_inv {P P' X X' Y Y' : Matrix (Fin N) (Fin N) (Ew k w)} (hP : P' * P = 1) (hX : X * X' = 1)
    (hY : Y * Y' = 1) (e : Y = P' * X * P) (h1 : IsIntegralLocalMatrix₂ X) (h2 : IsIntegralLocalMatrix₂ X') (h3 : IsIntegralLocalMatrix₂ Y) : IsIntegralLocalMatrix₂ Y' := by
  refine LevelConjugationMatrices.int_inv hY h3 ?_
  rw [e, LevelConjugationMatrices.det_conj hP]
  exact LevelConjugationMatrices.det_unit hX h1 h2


theorem LevelConjugationMatrices.inv_abs {Γ : Type} [Group Γ] (f : Γ → Matrix (Fin N) (Fin N) (Ew k w)) (hm : ∀ a b, f (a * b) = f a * f b)
    (h0 : f 1 = 1) (t x : Γ) (h1 : IsIntegralLocalMatrix₂ (f x)) (h2 : IsIntegralLocalMatrix₂ (f x⁻¹)) (h3 : IsIntegralLocalMatrix₂ (f (t⁻¹ * x * t))) :
    IsIntegralLocalMatrix₂ (f (t⁻¹ * x * t)⁻¹) :=
  LevelConjugationMatrices.conj_inv (P := f t) (P' := f t⁻¹) (by rw [← hm, inv_mul_cancel, h0]) (by rw [← hm, mul_inv_cancel, h0])
    (by rw [← hm, mul_inv_cancel, h0]) (by rw [hm, hm]) h1 h2 h3

theorem LevelConjugationMatrices.int_mul {a b : UnitarySimilitudeGroupType B C} (h1 : IsIntegralLocalMatrix₂ (cw ψ a)) (h2 : IsIntegralLocalMatrix₂ (cw ψ b)) : IsIntegralLocalMatrix₂ (cw ψ (a * b)) := by
  rw [IntegralBaseValuation.localComponent_mul]; exact IntegralBaseValuation.intMat_mul h1 h2

theorem LevelConjugationMatrices.atPlace₃ {t : UnitarySimilitudeGroupType B C} (ht : AtW w t) (x : UnitarySimilitudeGroupType B C) : AtW w (x⁻¹ * (t⁻¹ * x * t)) := by
  have h := UnitaryShimuraModels.Tw.atPlace_conj₂ x t⁻¹ (IntegralBaseValuation.concentratedAt_inv_of_concentratedAt ht)
  rw [show x⁻¹ * (t⁻¹ * x * t) = (x⁻¹ * t⁻¹ * x) * t by group]
  exact IntegralBaseValuation.concentratedAt_mul_of_concentratedAt h ht

theorem LevelConjugationMatrices.mem (hK : GoodAt E₀ K ψ) {x y : UnitarySimilitudeGroupType B C} (hx : x ∈ K) (hw : AtW w (x⁻¹ * y)) (h1 : IsIntegralLocalMatrix₂ (cw ψ y))
    (h2 : IsIntegralLocalMatrix₂ (cw ψ y⁻¹)) : y ∈ K := by
  have h3 : IsIntegralLocalMatrix₂ (cw ψ (x⁻¹ * y)⁻¹) := by
    rw [_root_.mul_inv_rev, inv_inv]; exact LevelConjugationMatrices.int_mul h2 (hK.1 x hx)
  have h4 := K.mul_mem hx (hK.2.1 _ hw (LevelConjugationMatrices.int_mul (hK.1 _ (K.inv_mem hx)) h1) h3)
  rwa [mul_inv_cancel_left] at h4

theorem cjK_holds : CjK E₀ K ψ := fun hK t x ht hx hA =>
  LevelConjugationMatrices.mem hK hx (LevelConjugationMatrices.atPlace₃ ht x) hA (LevelConjugationMatrices.inv_abs (fun g : UnitarySimilitudeGroupType B C => cw ψ g) IntegralBaseValuation.localComponent_mul IntegralBaseValuation.localComponent_one t x
    (hK.1 x hx) (hK.1 _ (K.inv_mem hx)) hA)

end ReciprocityAssembly.LevelConjugation
end
end
section
open IwahoriModel IwahoriModel.IwahoriLevelModel₂ NonPolarizableAndCovers
namespace ReciprocityAssembly.CellFrobeniusMatching
theorem celMtAll : IwahoriModel.IwahoriLevelModel₂.Top.CellFrobeniusMatchingAll := by
  intro k E₀ _ _ B _ _ _ _ N _ C I T K w ψ M htr Z D KI v c
  letI : IwahoriModel.Rank := IwahoriModel.IwahoriLevelModel₂.Top.rankOne
  exact CellFrobeniusCount.cellFrobeniusMatching₂_of Z KI v c D (AbstractCosetCounting.frobA_of_cjK ReciprocityAssembly.LevelConjugation.cjK_holds) (AbstractCosetCounting.unitaryCosetCount_of c ReciprocityAssembly.LevelConjugation.cjK_holds)
end ReciprocityAssembly.CellFrobeniusMatching
end
section
namespace ReciprocityAssembly
theorem shVarI : EichlerShimuraIwahori.J.ShVarI :=
  letI : IwahoriModel.Rank := IwahoriModel.IwahoriLevelModel₂.Top.rankOne
  IwahoriModel.IwahoriLevelModel₂.Top.shVarI₂ ReciprocityAssembly.IsogenyFrameDeterminants.familyFrameDeterminants_holds ReciprocityAssembly.CellFrobeniusMatching.celMtAll
end ReciprocityAssembly
end
