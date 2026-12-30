import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IwahoriLevel
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InducedEmbeddings
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.GlDSt
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}

def ProP (g : GLv (Fin n) v) : Prop := g ∈ AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v (AutomorphicTensorProduct.ParahoricSubgroups.m0 n) ∧ ∀ i, ‖g.val i i - 1‖ < 1

def HasBorelFunctional (ρ : Rp (GLv (Fin n) v)) : Prop := ∃ q : ρ.Y →ₗ[ℂ] ℂ, q ≠ 0 ∧ ∃ c : GLv (Fin n) v → ℂ,
  ∀ b, AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b → ∀ y, q (ρ.π b y) = c b * q y

namespace T
def SuppOne : Prop := ∀ (x : WeilDeligneTheory.Pt) (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), ρ.Good →
  (∃ y : ρ.Y, y ≠ 0 ∧ ∀ g, ProP g → ρ.π g y = y) → ∀ a ∈ LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl ρ), LocalHarmonicAnalysis.LinkedSegments.dm a = 1
def BorelFunctionalOfCharacterSupport : Prop := ∀ (x : WeilDeligneTheory.Pt) (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), 0 < n → ρ.Good →
  (∀ a ∈ LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl ρ), LocalHarmonicAnalysis.LinkedSegments.dm a = 1) → HasBorelFunctional ρ
end T
end FramedDeformation.GlDSt
end
end
section
open NumberField Matrix Filter
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open LocalHarmonicAnalysis.Jac hiding act
open SymplecticTransfer.LB AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc PiTensorProduct
open WeilDeligneTheory (Pt GoodPsi)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm cl_eq dm_class_eq_card Dat ClassEmbedsInProduct)
open BaseChangeAndInduction (nu ch Chr)
open LocalCoefficients (chr)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy)
open AutomorphicTensorProduct.ParahoricSubgroups
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FramedDeformation.IwahoriBorelFunctional

theorem iwahori_eq_parahoric_m0 (K : Type) [Field K] [NumberField K] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    TameTaylorWilesSystems.IwahoriSubgroup₃ w m = AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ w (AutomorphicTensorProduct.ParahoricSubgroups.m0 m) := by
  ext x
  rw [(TameTaylorWilesSystems.finIdx K w m (fun i => i.val) (fun i => i.val) 1).2.1 x, AutomorphicTensorProduct.ParahoricSubgroups.mem_parahoricSubgroup₂, SymplecticTransfer.mem_integralGLSubgroup]
  simp only [SymplecticTransfer.IsIntegralMatrix₃, AutomorphicTensorProduct.ParahoricSubgroups.m0, neg_lt_neg_iff, Nat.cast_lt, Fin.val_fin_lt]
  refine ⟨fun h => ⟨⟨fun i j => (Valued.toNormedField.norm_le_one_iff).2 (h.1 i j).1,
    fun i j => (Valued.toNormedField.norm_le_one_iff).2 (h.1 i j).2⟩,
    fun a b e => (Valued.toNormedField.norm_lt_one_iff).2 (h.2 a b e)⟩, fun h =>
    ⟨fun i j => ⟨(Valued.toNormedField.norm_le_one_iff).1 (h.1.1 i j),
      (Valued.toNormedField.norm_le_one_iff).1 (h.1.2 i j)⟩,
    fun i j e => (Valued.toNormedField.norm_lt_one_iff).1 (h.2 i j e)⟩⟩

theorem exists_borel_functional_of_iwahori_fixed {x : Pt} {n : ℕ} {ρ : Rp (GLv (Fin n) x.v)} (hn : 0 < n) (g : ρ.Good)
    (f : AutomorphicRepresentationsGL.Fixes ρ (AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ x.v (AutomorphicTensorProduct.ParahoricSubgroups.m0 n))) : ∃ w, AutomorphicRepresentationsGL.Lc.HasBorelExponent ρ w := by
  have h := (AutomorphicTensorProduct.ParahoricSubgroups.iwahori_fixed_iff_unramified_support hn g).1 f
  have d : dm (cl ρ) = n := (dm_class_eq_card g).trans (Fintype.card_fin n)
  obtain ⟨M, cu, el⟩ := LocalHarmonicAnalysis.LinkedSegments.cs (φ := cl ρ) (by omega)
  rw [el.sq.supp_eq_of_subquotient_supercuspidal cu] at h
  have D := el.dim
  choose z hz using fun i : Fin M.length => h (M.get i) (Multiset.mem_coe.2 (List.get_mem _ _))
  obtain rfl : n = M.length := by
    rw [← d, D.1, List.map_congr_left (g := fun _ => 1) fun a ha => by
      obtain ⟨z, rfl⟩ := h a ha; exact BaseChangeAndInduction.dim_charClass (BaseChangeAndInduction.nu_cont z)]; simp
  have U : ∀ a, Unique ((borel M.length).B a) := fun a => ⟨⟨⟨a, rfl⟩⟩, fun b => Subtype.ext b.2⟩
  let π : ∀ i, Rp (GLv ((borel M.length).B i) x.v) := fun i => reidx (Equiv.ofUnique _ _) (chr x (nu x (z i)))
  have e : ∀ i, cl (π i) = ch (nu x (z i)) := fun i => LocalHarmonicAnalysis.ClassTwistDual.cl_rx' _ _
  obtain ⟨q, q0, hq⟩ := (emb_fr g).1 (el.any (π := π) g ⟨fun i => good_reidx _ (BaseChangeAndInduction.good_chr (BaseChangeAndInduction.nu_cont _)), by
    simp only [e, ← hz]; exact List.ofFn_get M⟩)
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 q0
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one ℂ hy
  refine ⟨fun a => z a + 0 + rhoB _ a, L ∘ₗ q, fun k => by simpa [hL] using LinearMap.congr_fun k y,
    fun b ub y => ?_⟩
  obtain ⟨l, hl⟩ := (borel _).exists_hasLeviComponent (p := b) ub
  rw [LinearMap.comp_apply, hq l b y hl, act_borel_eq_prod_norm_cpow_smul_one e hl]; simp

end FramedDeformation.IwahoriBorelFunctional
end
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.PermutationEvaluationInjective
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}

def translateKernel (ρ : Rp (GLv (Fin n) v)) (q : ρ.Y →ₗ[ℂ] ℂ) : Submodule ℂ ρ.Y :=
  ⨅ g : GLv (Fin n) v, LinearMap.ker (q ∘ₗ ρ.π g)

theorem mem_translateKernel {ρ : Rp (GLv (Fin n) v)} {q : ρ.Y →ₗ[ℂ] ℂ} {y : ρ.Y} : y ∈ translateKernel ρ q ↔ ∀ g, q (ρ.π g y) = 0 := by
  simp [translateKernel, Submodule.mem_iInf]

theorem translateKernel_eq_bot {ρ : Rp (GLv (Fin n) v)} (irr : SymplecticTransfer.Irred ρ.π) {q : ρ.Y →ₗ[ℂ] ℂ} (q0 : q ≠ 0) : translateKernel ρ q = ⊥ := by
  rcases irr.2 (translateKernel ρ q) (fun h y hy => mem_translateKernel.2 fun g => by
    rw [← Module.End.mul_apply, ← map_mul]; exact mem_translateKernel.1 hy _) with e | e
  · exact e
  · refine absurd (LinearMap.ext fun y => ?_) q0
    have := mem_translateKernel.1 (e ▸ Submodule.mem_top (x := y)) 1
    simpa using this

theorem mem_iso {ρ : Rp (GLv (Fin n) v)} {J : Subgroup (GLv (Fin n) v)} {y : ρ.Y} :
    y ∈ TameTaylorWilesSystems.Iso ρ.π J 1 ↔ ∀ j ∈ J, ρ.π j y = y := by
  simp [TameTaylorWilesSystems.Iso, Submodule.mem_iInf, sub_eq_zero]

def evPerm (ρ : Rp (GLv (Fin n) v)) (q : ρ.Y →ₗ[ℂ] ℂ) :
    TameTaylorWilesSystems.Iso ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v (AutomorphicTensorProduct.ParahoricSubgroups.m0 n)) 1 →ₗ[ℂ] (Equiv.Perm (Fin n) → ℂ) :=
  LinearMap.pi fun s => q ∘ₗ ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.pw v s) ∘ₗ Submodule.subtype _

theorem evPerm_inj {ρ : Rp (GLv (Fin n) v)} (irr : SymplecticTransfer.Irred ρ.π) {w : Fin n → ℂ} {q : ρ.Y →ₗ[ℂ] ℂ} (q0 : q ≠ 0)
    (hq : ∀ b, AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b → ∀ y, q (ρ.π b y) = (∏ a, (‖b.val a a‖ : ℂ) ^ w a) * q y) :
    Function.Injective (evPerm ρ q) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨y, hy⟩ h0
  have hs : ∀ s, q (ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.pw v s) y) = 0 := fun s => congrFun (LinearMap.mem_ker.1 h0) s
  have : y ∈ translateKernel ρ q := mem_translateKernel.2 fun g => by
    obtain ⟨p, hp, s, j, hj, rfl⟩ := AutomorphicTensorProduct.ParahoricSubgroups.borel_weyl_iwahori_decomposition g
    have ut : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ p := fun a c e => hp a c (by simpa [AutomorphicTensorProduct.ParahoricSubgroups.m0] using e)
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, mem_iso.1 hy j hj, hq p ut, hs, mul_zero]
  rw [translateKernel_eq_bot irr q0] at this
  simpa using this

theorem fin_le {ρ : Rp (GLv (Fin n) v)} (irr : SymplecticTransfer.Irred ρ.π) {w : Fin n → ℂ} (hB : AutomorphicRepresentationsGL.Lc.HasBorelExponent ρ w) :
    Module.finrank ℂ (TameTaylorWilesSystems.Iso ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v (AutomorphicTensorProduct.ParahoricSubgroups.m0 n)) 1) ≤ n.factorial := by
  obtain ⟨q, q0, hq⟩ := hB
  have := LinearMap.finrank_le_finrank_of_injective (evPerm_inj irr q0 hq)
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_perm, Fintype.card_fin] at this

end FramedDeformation.PermutationEvaluationInjective
end
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer hiding IndS dualP
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.IwahoriRankBound
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}

def dG (d : Fin n → AdelicSymplecticBasics.Fv F v) (h : ∀ a, d a ≠ 0) : GLv (Fin n) v :=
  ⟨diagonal d, diagonal fun a => (d a)⁻¹, by simp [diagonal_mul_diagonal, h], by simp [diagonal_mul_diagonal, h]⟩

def IsDiagonalElement₂ (g : GLv (Fin n) v) : Prop := ∀ a b, a ≠ b → g.val a b = 0

theorem upperTriangular_mul_diagonal {p t : GLv (Fin n) v} (hp : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ p) (ht : IsDiagonalElement₂ t) : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ (p * t) := fun a c e => by
  rw [Units.val_mul, mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h : l = c
  · subst h; rw [hp a l e, zero_mul]
  · rw [ht l c h, mul_zero]

theorem isDiagonalElement_perm_conj (s : Equiv.Perm (Fin n)) {t : GLv (Fin n) v} (ht : IsDiagonalElement₂ t) :
    IsDiagonalElement₂ (AutomorphicTensorProduct.ParahoricSubgroups.pw v s * t * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹) := fun a b e => by
  rw [AutomorphicTensorProduct.ParahoricSubgroups.mul_permMatrix_inv_apply₂, AutomorphicTensorProduct.ParahoricSubgroups.permMatrix_mul_apply₅]
  exact ht _ _ (fun h => e (s.injective h))

theorem dg_dG_of_ne_zero (d : Fin n → AdelicSymplecticBasics.Fv F v) (h : ∀ a, d a ≠ 0) : IsDiagonalElement₂ (dG d h) := fun a b e => by
  simp [dG, diagonal_apply_ne _ e]

theorem dec {j : GLv (Fin n) v} (hj : j ∈ AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v (AutomorphicTensorProduct.ParahoricSubgroups.m0 n)) :
    ∃ t nn k, j = t * nn * k ∧ IsDiagonalElement₂ t ∧ FramedDeformation.GlDSt.ProP nn ∧ FramedDeformation.GlDSt.ProP k := by
  obtain ⟨k, hk, hp⟩ := AutomorphicTensorProduct.ParahoricSubgroups.IsParahoricElement.fac (show AutomorphicTensorProduct.ParahoricSubgroups.IsParahoricElement (AutomorphicTensorProduct.ParahoricSubgroups.m0 n) j⁻¹ from inv_mem hj)
  set p := (k * j⁻¹)⁻¹ with hpdef
  have pP : p ∈ LocalHarmonicAnalysis.Jac.weightParabolicGL v (AutomorphicTensorProduct.ParahoricSubgroups.m0 n) := inv_mem hp
  have pK : p ∈ IntegralGLSubgroup v (Fin n) := inv_mem (mul_mem (principalCongruenceSubgroupGL_le₄ 1 hk) (inv_mem hj.1))
  have ut : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ p := fun a c e => pP a c (by simpa [AutomorphicTensorProduct.ParahoricSubgroups.m0] using e)
  have n1 := ut.one pK
  let t := dG (fun a => p.val a a) ut.ne
  have tK : t ∈ IntegralGLSubgroup v (Fin n) := mem_integralGL_iff_norm_det.2 ⟨fun a b => by
    by_cases e : a = b
    · subst e; simp [t, dG, n1]
    · simp [t, dG, diagonal_apply_ne _ e], by simp [t, dG, det_diagonal, n1]⟩
  have ne : ∀ a b, (t⁻¹ * p).val a b = (p.val a a)⁻¹ * p.val a b := fun a b => by
    simp [t, dG, diagonal_mul]
  refine ⟨t, t⁻¹ * p, k, by simp [hpdef], dg_dG_of_ne_zero _ _, ⟨⟨mul_mem (inv_mem tK) pK, fun a b e => ?_⟩, fun a => ?_⟩,
    ⟨AutomorphicTensorProduct.ParahoricSubgroups.c_le hk, fun a => ?_⟩⟩
  · rw [ne, ut a b (by simpa [AutomorphicTensorProduct.ParahoricSubgroups.m0] using e)]; simp
  · rw [ne, inv_mul_cancel₀ (ut.ne a)]; simp
  · have := hk.1 a a
    rw [Matrix.sub_apply, one_apply_eq, pow_one] at this
    exact (SymplecticTransfer.norm_lt_one_iff _).2 this

def ProPIwahoriInvariants (ρ : Rp (GLv (Fin n) v)) : Submodule ℂ ρ.Y :=
  ⨅ g : {g : GLv (Fin n) v // FramedDeformation.GlDSt.ProP g}, LinearMap.ker (ρ.π g.1 - 1)

theorem mem_proPIwahoriInvariants {ρ : Rp (GLv (Fin n) v)} {y : ρ.Y} : y ∈ ProPIwahoriInvariants ρ ↔ ∀ g, FramedDeformation.GlDSt.ProP g → ρ.π g y = y := by
  simp [ProPIwahoriInvariants, Submodule.mem_iInf, sub_eq_zero]

def evP (ρ : Rp (GLv (Fin n) v)) (q : ρ.Y →ₗ[ℂ] ℂ) : ProPIwahoriInvariants ρ →ₗ[ℂ] (Equiv.Perm (Fin n) → ℂ) :=
  LinearMap.pi fun s => q ∘ₗ ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.pw v s) ∘ₗ Submodule.subtype _

theorem permEval_injective {ρ : Rp (GLv (Fin n) v)} (irr : SymplecticTransfer.Irred ρ.π) {q : ρ.Y →ₗ[ℂ] ℂ} (q0 : q ≠ 0) {c : GLv (Fin n) v → ℂ}
    (hq : ∀ b, AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b → ∀ y, q (ρ.π b y) = c b * q y) : Function.Injective (evP ρ q) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨y, hy⟩ h0
  have hs : ∀ s, q (ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.pw v s) y) = 0 := fun s => congrFun (LinearMap.mem_ker.1 h0) s
  have hf := mem_proPIwahoriInvariants.1 hy
  have : y ∈ FramedDeformation.PermutationEvaluationInjective.translateKernel ρ q := FramedDeformation.PermutationEvaluationInjective.mem_translateKernel.2 fun g => by
    obtain ⟨p, hp, s, j, hj, rfl⟩ := AutomorphicTensorProduct.ParahoricSubgroups.borel_weyl_iwahori_decomposition g
    obtain ⟨t, nn, k, rfl, ht, hn, hk⟩ := dec hj
    have ut : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ p := fun a c e => hp a c (by simpa [AutomorphicTensorProduct.ParahoricSubgroups.m0] using e)
    have e : p * AutomorphicTensorProduct.ParahoricSubgroups.pw v s * (t * nn * k) =
        p * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s * t * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹) * AutomorphicTensorProduct.ParahoricSubgroups.pw v s * nn * k := by group
    rw [e, map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, hf k hk,
      hf nn hn, hq _ (upperTriangular_mul_diagonal ut (isDiagonalElement_perm_conj s ht)), hs, mul_zero]
  rw [FramedDeformation.PermutationEvaluationInjective.translateKernel_eq_bot irr q0] at this
  simpa using this

theorem rank_le {ρ : Rp (GLv (Fin n) v)} (irr : SymplecticTransfer.Irred ρ.π) (hB : FramedDeformation.GlDSt.HasBorelFunctional ρ) :
    Module.rank ℂ (ProPIwahoriInvariants ρ) ≤ n.factorial := by
  obtain ⟨q, q0, c, hq⟩ := hB
  have := LinearMap.rank_le_of_injective _ (permEval_injective irr q0 hq)
  rwa [rank_fun', Fintype.card_perm, Fintype.card_fin] at this

end FramedDeformation.IwahoriRankBound
end
end
section
open NumberField Matrix Filter
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open LocalHarmonicAnalysis.Jac hiding act
open SymplecticTransfer.LB AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc PiTensorProduct
open WeilDeligneTheory (Pt GoodPsi)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm cl_eq dm_class_eq_card Dat ClassEmbedsInProduct)
open BaseChangeAndInduction (nu ch Chr)
open LocalCoefficients (chr)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy)
open AutomorphicTensorProduct.ParahoricSubgroups
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FramedDeformation.BorelCuspidalSupport
variable {x : Pt} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem chi_pi {ρ : Rp (GLv ι x.v)} {χ : Chr x} (e : cl ρ = ch χ) (g) :
    ρ.π g = ((χ (GeneralLinearGroup.det g) : ℂˣ) : ℂ) • 1 := by
  obtain ⟨s, T, i⟩ := cl_eq.1 e.symm
  refine LinearMap.ext fun y => ?_
  obtain ⟨y, rfl⟩ := T.surjective y
  rw [← i, reidx_pi, LinearMap.smul_apply, Module.End.one_apply, ← map_smul]
  have d : GeneralLinearGroup.det g = GeneralLinearGroup.det (rx s g) :=
    Units.ext (by rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply, det_reindexGL₂])
  rw [d]; rfl

theorem act_chr {n : ℕ} {β : SymplecticTransfer.Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {χ : Fin β.r → Chr x}
    (e : ∀ i, cl (π i) = ch (χ i)) (z : Fin β.r → ℂ) (l) : ∃ c : ℂ, act β π z l = c • 1 := by
  unfold act
  simp only [chi_pi (e _)]
  rw [Lc.map_smul', smul_smul, PiTensorProduct.map_one]
  exact ⟨_, rfl⟩

theorem borelFunctionalOfCharacterSupport_holds : FramedDeformation.GlDSt.T.BorelFunctionalOfCharacterSupport := by
  intro x n ρ hn g h
  have d : dm (cl ρ) = n := (dm_class_eq_card g).trans (Fintype.card_fin n)
  obtain ⟨M, cu, el⟩ := LocalHarmonicAnalysis.LinkedSegments.cs (φ := cl ρ) (by omega)
  rw [el.sq.supp_eq_of_subquotient_supercuspidal cu] at h
  have D := el.dim
  choose χ kχ hχ using fun i : Fin M.length => BaseChangeAndInduction.exists_charClass_of_dim_eq_one (h (M.get i) (Multiset.mem_coe.2 (List.get_mem _ _)))
  obtain rfl : n = M.length := by
    rw [← d, D.1, List.map_congr_left (g := fun _ => 1) fun a ha => h a ha]; simp
  have U : ∀ a, Unique ((borel M.length).B a) := fun a => ⟨⟨⟨a, rfl⟩⟩, fun b => Subtype.ext b.2⟩
  let π : ∀ i, Rp (GLv ((borel M.length).B i) x.v) := fun i => reidx (Equiv.ofUnique _ _) (chr x (χ i))
  have e : ∀ i, cl (π i) = ch (χ i) := fun i => LocalHarmonicAnalysis.ClassTwistDual.cl_rx' _ _
  obtain ⟨q, q0, hq⟩ := (emb_fr g).1 (el.any (π := π) g ⟨fun i => good_reidx _ (BaseChangeAndInduction.good_chr (kχ i)), by
    simp only [e, hχ]; exact List.ofFn_get M⟩)
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 q0
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one ℂ hy
  have key : ∀ b, AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b → ∃ c : ℂ, ∀ y, (L ∘ₗ q) (ρ.π b y) = c * (L ∘ₗ q) y := fun b ub => by
    obtain ⟨l, hl⟩ := (borel _).exists_hasLeviComponent (p := b) ub
    obtain ⟨c, hc⟩ := act_chr e _ l
    exact ⟨c, fun y => by rw [LinearMap.comp_apply, hq l b y hl, hc]; simp⟩
  choose! c hc using key
  exact ⟨L ∘ₗ q, fun k => by simpa [hL] using LinearMap.congr_fun k y, c, hc⟩

end FramedDeformation.BorelCuspidalSupport
end
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer hiding IndS dualP
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.IwahoriLexTriangularity
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {m : ℕ}

theorem diag_one {j : GLv (Fin m) v} (hj : j ∈ AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v (AutomorphicTensorProduct.ParahoricSubgroups.m0 m)) (i : Fin m) : ‖j.val i i‖ = 1 := by
  obtain ⟨k, hk, hp⟩ := AutomorphicTensorProduct.ParahoricSubgroups.IsParahoricElement.fac hj
  have pK : k * j ∈ IntegralGLSubgroup v (Fin m) := mul_mem (principalCongruenceSubgroupGL_le₄ 1 hk) hj.1
  have ut : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ (k * j) := fun a c e => hp a c (by simpa [AutomorphicTensorProduct.ParahoricSubgroups.m0] using e)
  have n1 := ut.one pK
  have hk' : k⁻¹ ∈ PrincipalCongruenceSubgroupGL v (Fin m) 1 := inv_mem hk
  have e : j.val = (k⁻¹).val * (k * j).val := by rw [← Units.val_mul, inv_mul_cancel_left]
  have d1 : ‖(k⁻¹).val i i‖ = 1 := by
    have := hk'.1 i i
    rw [Matrix.sub_apply, one_apply_eq, pow_one] at this
    have h1 : ‖(k⁻¹).val i i - 1‖ < 1 := (SymplecticTransfer.norm_lt_one_iff _).2 this
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (k⁻¹).val i i - 1) (y := 1)
      (by rw [norm_one]; exact h1.ne)
    rw [sub_add_cancel, norm_one, max_eq_right h1.le] at this
    exact this
  rw [e, mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hs : ‖∑ l ∈ Finset.univ.erase i, (k⁻¹).val i l * (k * j).val l i‖ < 1 := by
    refine (SymplecticTransfer.norm_lt_one_iff _).2 (norm_sum_le_of_le_local _ _ (inv_residueCard_pos₂ v).le fun l hl => ?_)
    have hl := Finset.ne_of_mem_erase hl
    have := hk'.1 i l
    rw [Matrix.sub_apply, one_apply_ne (Ne.symm hl), sub_zero, pow_one] at this
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((mem_integralGLSubgroup.1 pK).1 l i)).trans this
  have h0 : ‖(k⁻¹).val i i * (k * j).val i i‖ = 1 := by rw [norm_mul, d1, n1, one_mul]
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h0]; exact hs.ne'), h0, max_eq_left hs.le]

theorem tri_core {s s' : Equiv.Perm (Fin m)} {ϖ : (AdelicSymplecticBasics.Fv F v)ˣ} {N : Matrix (Fin m) (Fin m) (AdelicSymplecticBasics.Fv F v)}
    {b j : GLv (Fin m) v} (hϖ : ‖(ϖ : AdelicSymplecticBasics.Fv F v)‖ < 1) (hN1 : ∀ a c, N a c = 0 ∨ ‖N a c‖ = 1)
    (hN2 : ∀ a c, N a c ≠ 0 → a < c ∧ s.symm c < s.symm a) (hN0 : N ≠ 0) (hb : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b)
    (hj : j ∈ AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v (AutomorphicTensorProduct.ParahoricSubgroups.m0 m))
    (hE : (AutomorphicTensorProduct.ParahoricSubgroups.pw v s).val * (1 + (ϖ⁻¹ : AdelicSymplecticBasics.Fv F v) • N) = (b * AutomorphicTensorProduct.ParahoricSubgroups.pw v s' * j).val) :
    ∃ r, (∀ r', r < r' → s' r' = s r') ∧ s r < s' r := by
  classical
  set G := (AutomorphicTensorProduct.ParahoricSubgroups.pw v s).val * (1 + (ϖ⁻¹ : AdelicSymplecticBasics.Fv F v) • N) with hG
  have gE : ∀ r c, G r c = (1 : Matrix (Fin m) (Fin m) (AdelicSymplecticBasics.Fv F v)) (s r) c + (ϖ⁻¹ : AdelicSymplecticBasics.Fv F v) * N (s r) c :=
    fun r c => by simp [G, AutomorphicTensorProduct.ParahoricSubgroups.pw, Matrix.mul_apply, Matrix.one_apply]
  have bP : b ∈ LocalHarmonicAnalysis.Jac.weightParabolicGL v (AutomorphicTensorProduct.ParahoricSubgroups.m0 m) := fun a c e => hb a c (by simpa [AutomorphicTensorProduct.ParahoricSubgroups.m0] using e)
  have bi : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b⁻¹ := fun a c e => (inv_mem bP) a c (by simpa [AutomorphicTensorProduct.ParahoricSubgroups.m0] using e)
  have row : ∀ r c, j.val (s' r) c = ∑ r'', (b⁻¹).val r r'' * G r'' c := fun r c => by
    have e : (AutomorphicTensorProduct.ParahoricSubgroups.pw v s' * j).val = (b⁻¹).val * G := by
      rw [hE, ← Units.val_mul]; congr 1; group
    rw [← AutomorphicTensorProduct.ParahoricSubgroups.permMatrix_mul_apply₅, e, Matrix.mul_apply]
  obtain ⟨a, c, hac⟩ : ∃ a c, N a c ≠ 0 := by
    by_contra h; push Not at h; exact hN0 (Matrix.ext h)
  let S := Finset.univ.filter fun r => ∃ c, N (s r) c ≠ 0
  have hS : S.Nonempty := ⟨s.symm a, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨c, by simpa⟩⟩
  set r := S.max' hS with hrdef
  have hr : ∃ c, N (s r) c ≠ 0 := by simpa [S] using S.max'_mem hS
  have hmax : ∀ r'', r < r'' → ∀ c, N (s r'') c = 0 := fun r'' l c => by
    by_contra h
    exact absurd (S.le_max' r'' (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨c, h⟩))
      (not_le.2 l)
  have L : ∀ r', r ≤ r' → ∀ c, (∀ r'', r' < r'' → s r'' ≠ c) → j.val (s' r') c = (b⁻¹).val r' r' * G r' c :=
    fun r' hr' c hc => by
      rw [row]
      refine Finset.sum_eq_single r' (fun r'' _ hne => ?_) (by simp)
      rcases lt_or_gt_of_ne hne with l | l
      · rw [bi r' r'' l, zero_mul]
      · rw [gE, hmax r'' (hr'.trans_lt l) c, one_apply_ne (hc r'' l), mul_zero, zero_add, mul_zero]
  have A : ∀ k : ℕ, ∀ r' : Fin m, r < r' → m ≤ r'.val + k → s' r' = s r' := by
    intro k
    induction k with
    | zero => intro r' _ h; exact absurd r'.2 (by omega)
    | succ k ih =>
      intro r' hr' hk
      by_contra ne
      have hc : ∀ r'', r' < r'' → s r'' ≠ s' r' := fun r'' l e => by
        have h1 := ih r'' (hr'.trans l) (by have := Fin.lt_def.1 l; omega)
        exact (ne_of_gt l) (s'.injective (h1.trans e))
      have w := L r' hr'.le (s' r') hc
      rw [gE, hmax r' hr' _, one_apply_ne (fun e => ne e.symm), mul_zero, zero_add, mul_zero] at w
      have d := diag_one hj (s' r')
      rw [w, norm_zero] at d
      exact zero_ne_one d
  have A' : ∀ r', r < r' → s' r' = s r' := fun r' l => A m r' l (by omega)
  obtain ⟨c₀, hc₀⟩ := hr
  have ϖ0 : (ϖ : AdelicSymplecticBasics.Fv F v) ≠ 0 := ϖ.ne_zero
  by_cases e : s' r = s r
  · exfalso
    have u := L r le_rfl (s r) (fun r'' l e' => (ne_of_gt l) (s.injective e'))
    have N0 : N (s r) (s r) = 0 := by by_contra h; exact lt_irrefl _ (hN2 _ _ h).1
    rw [gE, one_apply_eq, N0, mul_zero, add_zero, mul_one, e] at u
    have u1 := diag_one hj (s r)
    rw [u] at u1
    have w := L r le_rfl c₀ (fun r'' l e' => by
      have := (hN2 _ _ hc₀).2
      rw [← e', Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
      exact absurd (l.trans this) (lt_irrefl _))
    rw [gE, one_apply_ne (hN2 _ _ hc₀).1.ne, zero_add] at w
    have k1 := (mem_integralGLSubgroup.1 hj.1).1 (s' r) c₀
    rw [w, norm_mul, norm_mul, u1, one_mul, norm_inv, (hN1 _ _).resolve_left hc₀, mul_one] at k1
    exact absurd k1 (not_le.2 (one_lt_inv₀ (norm_pos_iff.2 ϖ0) |>.2 hϖ))
  · have w := L r le_rfl (s' r) (fun r'' l e' => (ne_of_gt l) (s'.injective ((A' r'' l).trans e')))
    rw [gE, one_apply_ne (fun h => e h.symm), zero_add] at w
    have d := diag_one hj (s' r)
    have hN : N (s r) (s' r) ≠ 0 := fun h => by rw [w, h, mul_zero, mul_zero, norm_zero] at d; exact zero_ne_one d
    exact ⟨r, A', (hN2 _ _ hN).1⟩

end FramedDeformation.IwahoriLexTriangularity
end
end
