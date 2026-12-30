import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.BaseSchemes
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.InfiniteLevelSubspaces
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.FrobeniusKernel
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Classical Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf IsRed IsPrimaryPointsMarking HasBoundedDenominators)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace RigidityKernelImage
variable {c : AllPlacesAboveLSetting} (R : GoodReductionInfiniteLevelPoints c)

theorem hom_ext {q : R.P} {g' : ℕ} {Y : AbS c.κ g'} (f f' : Hom (R.u q).X Y)
    (h : ∀ y, Hom.app f _ (R.sp q y) = Hom.app f' _ (R.sp q y)) : f = f' := by
  have key : ∀ (n : ℕ) (x : (R.u q).X.P c.κ), 0 < n → n • x = 0 → Hom.app (f - f') _ x = 0 := by
    intro n x hn hx
    obtain ⟨y, rfl⟩ := R.specializationSurjTorsion q n x hn hx
    rw [Hom.app_sub, h, sub_self]
  have hq : ∃ m : ℕ, m.Prime ∧ (m : c.κ) ≠ 0 := by
    by_cases h2' : (2 : c.κ) = 0
    · refine ⟨3, Nat.prime_three, ?_⟩
      have e3 : ((3 : ℕ) : c.κ) = 2 + 1 := by norm_num
      rw [e3, h2', zero_add]; exact one_ne_zero
    · exact ⟨2, Nat.prime_two, by exact_mod_cast h2'⟩
  obtain ⟨m, hmp, hm0⟩ := hq
  have := _root_.UnitaryShimuraModels.AbelianSchemeRigidity.rigid_tor c.κ _ _ _ _ (f - f') m hmp hm0 fun n x hx =>
    key (m ^ (n + 1)) x (pow_pos hmp.pos _) (by rw [pow_succ', mul_smul, hx, smul_zero])
  exact sub_eq_zero.1 this

theorem bounded_zero_of_mem_level {a : c.ι} {k : LocalGL₃ (c.v a)} (hk : k ∈ KLf (c.v a)) : HasBoundedDenominators c.L.l 0 k := by
  obtain ⟨h1, h2⟩ := UnitarySimilitudeShimura.CC.mem_integralGL_iff.1 hk
  exact ⟨fun i j => by rw [pow_zero, one_mul]; exact h1 i j, fun i j => by rw [pow_zero, one_mul]; exact h2 i j⟩

theorem mv_inv (q : R.P) (a : c.ι) (k : LocalGL₃ (c.v a)) : R.act (R.mv q a k) (Pi.mulSingle a k⁻¹) = q := by
  simp only [GoodReductionInfiniteLevelPoints.mv]; rw [← R.act_mul, ← Pi.mulSingle_mul, mul_inv_cancel, Pi.mulSingle_one, R.act_one]

theorem inc_inv (a : c.ι) (k : LocalGL₃ (c.v a)) (y : c.D.V) : (c.lw a).inc k • ((c.lw a).inc k⁻¹ • y) = y := by
  rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]

theorem inc_inv' (a : c.ι) (k : LocalGL₃ (c.v a)) (y : c.D.V) : (c.lw a).inc k⁻¹ • ((c.lw a).inc k • y) = y := by
  rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]

theorem iso_of {X Y : AbS c.κ c.D.g} {f : Hom X Y} {f' : Hom Y X} (h1 : Hom.comp f' f = Hom.id _)
    (h2 : Hom.comp f f' = Hom.id _) : IsIso (Hom.m f) :=
  ⟨⟨Hom.m f', by simpa only [Hom.comp_m, Hom.m_id] using congrArg Hom.m h1,
    by simpa only [Hom.comp_m, Hom.m_id] using congrArg Hom.m h2⟩⟩

theorem isoK (q : R.P) (a : c.ι) (k : LocalGL₃ (c.v a)) (hk : k ∈ KLf (c.v a)) :
    ∃ (ψ : Hom (R.u q).X (R.u (R.mv q a k)).X) (ψi : Hom (R.u (R.mv q a k)).X (R.u q).X),
      Hom.comp ψi ψ = Hom.id _ ∧ Hom.comp ψ ψi = Hom.id _ ∧ IsOrderLinearHom (R.u q).ι (R.u (R.mv q a k)).ι ψ ∧
      IsOrderLinearHom (R.u (R.mv q a k)).ι (R.u q).ι ψi ∧ IwahoriModel.Mult (pcl (R.u q)) (pcl (R.u (R.mv q a k))) ψ 1 ∧
      IwahoriModel.Mult (pcl (R.u (R.mv q a k))) (pcl (R.u q)) ψi 1 ∧ Lvl 1 (R.u q) (R.u (R.mv q a k)) ψ ∧
      Lvl 1 (R.u (R.mv q a k)) (R.u q) ψi ∧
      (∀ y, Hom.app ψ _ (R.sp q y) = R.sp (R.mv q a k) ((c.lw a).inc k⁻¹ • y)) ∧
      (∀ y, Hom.app ψi _ (R.sp (R.mv q a k) y) = R.sp q ((c.lw a).inc k • y)) := by
  obtain ⟨ψ, hψ⟩ := R.isog q a k 0 (bounded_zero_of_mem_level hk)
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : Hom (R.u (R.mv q a k)).X (R.u q).X,
      IsReductionAtPlace c a 0 k⁻¹ (R.u (R.mv q a k)) (R.u q) (R.sp (R.mv q a k)) (R.sp q) ψ' := by
    have := R.isog (R.mv q a k) a k⁻¹ 0 (bounded_zero_of_mem_level (inv_mem hk))
    rwa [mv_inv R q a k] at this
  have p1 : ∀ y, Hom.app ψ _ (R.sp q y) = R.sp (R.mv q a k) ((c.lw a).inc k⁻¹ • y) := fun y => by
    have := hψ.pin ((c.lw a).inc k⁻¹ • y)
    rw [inc_inv, pow_zero, one_smul] at this; exact this
  have p2 : ∀ y, Hom.app ψ' _ (R.sp (R.mv q a k) y) = R.sp q ((c.lw a).inc k • y) := fun y => by
    have := hψ'.pin ((c.lw a).inc k • y)
    rw [inc_inv', pow_zero, one_smul] at this; exact this
  refine ⟨ψ, ψ', hom_ext R _ _ fun y => ?_, hom_ext R _ _ fun y => ?_, hψ.red.atPlace₃.lin, hψ'.red.atPlace₃.lin, ?_, ?_, ?_, ?_, p1, p2⟩
  · rw [Hom.comp_app, p1, p2, inc_inv, KernelComparisonAtReduction.app_id]
  · rw [Hom.comp_app, p2, p1, inc_inv', KernelComparisonAtReduction.app_id]
  · have := hψ.red.atPlace₃.mult; simpa only [mul_zero, pow_zero] using this
  · have := hψ'.red.atPlace₃.mult; simpa only [mul_zero, pow_zero] using this
  · have := hψ.lvl; simpa only [pow_zero] using this
  · have := hψ'.lvl; simpa only [pow_zero] using this

section kers
variable {q : R.P} {a : c.ι} {V : NaiveModuliObject c.i c.κ} {θ : Hom (R.u q).X V.X} {θi : Hom V.X (R.u q).X}

theorem cast_smul {A : Type} [AddCommGroup A] (s : VLf (c.v a) →+ A) (n : ℕ) (y : VLf (c.v a)) :
    s ((n : DefiniteUnitaryGroup.Ew c.E (c.v a)) • y) = n • s y := by
  rw [Nat.cast_smul_eq_nsmul, map_nsmul]

theorem l_ne (a : c.ι) : (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) ≠ 0 := by
  have := InfiniteLevelSubspaces.l_ne (c := c) a 1; simpa using this

theorem zero_of_line {A : Type} [AddCommGroup A] (s : VLf (c.v a) →+ A) (v : VLf (c.v a))
    (hk : ∀ t : DefiniteUnitaryGroup.Ew c.E (c.v a), c.L.l ^ 2 • s (t • v) = 0) : s v = 0 := by
  have hl : ((c.L.l ^ 2 : ℕ) : DefiniteUnitaryGroup.Ew c.E (c.v a)) ≠ 0 := by
    rw [Nat.cast_pow]; exact pow_ne_zero _ (l_ne a)
  have e : v = ((c.L.l ^ 2 : ℕ) : DefiniteUnitaryGroup.Ew c.E (c.v a)) • (((c.L.l ^ 2 : ℕ) : DefiniteUnitaryGroup.Ew c.E (c.v a))⁻¹ • v) := by
    rw [smul_smul, mul_inv_cancel₀ hl, one_smul]
  rw [e, cast_smul, hk]

theorem kill {δ : LocalGL₃ (c.v a)} {φ : Hom (R.u q).X (R.u (R.mv q a δ)).X} (hφ : R.Red q a 1 δ φ)
    (z : (R.u q).X.P c.κ) (hz : Hom.app φ _ z = 0) : c.L.l ^ 2 • z = 0 := by
  obtain ⟨f', hf'⟩ := hφ.red.atPlace₃.qi
  have e : Hom.app (Hom.comp f' φ) _ z = Hom.app (c.L.mul (toAbelianSchemeWithAction (R.u q)) (2 * 1)) _ z := by rw [hf']
  rw [Hom.comp_app, hz, map_zero, Hom.app_nsmul, KernelComparisonAtReduction.app_id] at e
  exact e.symm

theorem mem_range_fst_iff_primary (h2 : Hom.comp θ θi = Hom.id _) (lθ : IsOrderLinearHom (R.u q).ι V.ι θ) (lθi : IsOrderLinearHom V.ι (R.u q).ι θi)
    (x : V.X.P c.κ) : (∃ y, Hom.app θ _ (R.sp q ((c.lw a).ι₁ y)) = x) ↔ c.L.IsPrimaryPoint (toAbelianSchemeWithAction V) (c.w a) x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact KernelComparisonAtReduction.primary_app_of_linear c.L _ (X := toAbelianSchemeWithAction (R.u q)) (Y := toAbelianSchemeWithAction V) lθ ((R.sp₁ q a).pr y)
  · intro hx
    have hx' := KernelComparisonAtReduction.primary_app_of_linear c.L _ (X := toAbelianSchemeWithAction V) (Y := toAbelianSchemeWithAction (R.u q)) lθi hx
    obtain ⟨n, hn, -⟩ := id hx'
    obtain ⟨y, -, hy⟩ := (R.sp₁ q a).surj n _ hx' hn
    refine ⟨y, ?_⟩
    have hy' : R.sp q ((c.lw a).ι₁ y) = Hom.app θi _ x := hy
    rw [hy', ← Hom.comp_app, h2, KernelComparisonAtReduction.app_id]

theorem mem_range_snd_iff_primary_conj (h2 : Hom.comp θ θi = Hom.id _) (lθ : IsOrderLinearHom (R.u q).ι V.ι θ) (lθi : IsOrderLinearHom V.ι (R.u q).ι θi)
    (x : V.X.P c.κ) : (∃ y, Hom.app θ _ (R.sp q ((c.lw a).ι₂ y)) = x) ↔ c.L.IsPrimaryPoint (toAbelianSchemeWithAction V) (c.L.c (c.w a)) x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact KernelComparisonAtReduction.primary_app_of_linear c.L _ (X := toAbelianSchemeWithAction (R.u q)) (Y := toAbelianSchemeWithAction V) lθ ((R.sp₂ q a).pr y)
  · intro hx
    have hx' := KernelComparisonAtReduction.primary_app_of_linear c.L _ (X := toAbelianSchemeWithAction V) (Y := toAbelianSchemeWithAction (R.u q)) lθi hx
    obtain ⟨n, hn, -⟩ := id hx'
    obtain ⟨y, -, hy⟩ := (R.sp₂ q a).surj n _ hx' hn
    refine ⟨y, ?_⟩
    have hy' : R.sp q ((c.lw a).ι₂ y) = Hom.app θi _ x := hy
    rw [hy', ← Hom.comp_app, h2, KernelComparisonAtReduction.app_id]
end kers

section kers2
variable {q : R.P} {a : c.ι} {V : NaiveModuliObject c.i c.κ} {θ : Hom (R.u q).X V.X} {θi : Hom V.X (R.u q).X}

theorem mul_inv_vec (δ : LocalGL₃ (c.v a)) (y : VLf (c.v a)) : δ.val *ᵥ ((δ⁻¹).val *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

theorem tr_inv_vec (δ : LocalGL₃ (c.v a)) (y : VLf (c.v a)) : ((δ⁻¹).val)ᵀ *ᵥ ((δ.val)ᵀ *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.transpose_one, Matrix.one_mulVec]

theorem kernel_reduction_at_place (h : ModuliProblemHypotheses) {b : ℕ} {Y : IwahoriModel.AbelianSchemeWithAction c.D.O c.κ c.D.g} {f : Hom V.X Y.X} (lf : IsOrderLinearHom V.ι Y.i f)
    (h2 : Hom.comp θ θi = Hom.id _) (lθ : IsOrderLinearHom (R.u q).ι V.ι θ) (lθi : IsOrderLinearHom V.ι (R.u q).ι θi)
    {φ : Hom (R.u q).X (R.u (R.mv q a (c.dl a b))).X} (hφ : R.Red q a 1 (c.dl a b) φ)
    (hE : c.L.Eqv (c.w a) (X := toAbelianSchemeWithAction (R.u q)) (Y₁ := Y) (Y₂ := toAbelianSchemeWithAction (R.u _)) (Hom.comp f θ) φ) :
    (fun y => Hom.app θ _ (R.sp q ((c.lw a).ι₁ ((c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a))⁻¹ • y)))) ''
      UnitarySimilitudeShimura.lat (c.v a) _ (c.dl a b) = {x | c.L.IsPrimaryPoint (toAbelianSchemeWithAction V) (c.w a) x ∧ Hom.app f _ x = 0} := by
  have kI : ∀ w : (R.u q).X.P c.κ, c.L.IsPrimaryPoint (toAbelianSchemeWithAction (R.u q)) (c.w a) w → (Hom.app f _ (Hom.app θ _ w) = 0 ↔
      Hom.app φ _ w = 0) := fun w hw => by
    rw [← Hom.comp_app]
    exact KernelComparisonAtReduction.ker_iff c.L _ (KernelComparisonAtReduction.lin_comp (X := toAbelianSchemeWithAction (R.u q)) (Y := toAbelianSchemeWithAction V) lf lθ) hφ.red.atPlace₃.lin hE w hw
  set l : DefiniteUnitaryGroup.Ew c.E (c.v a) := (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a))
  have hl : l ≠ 0 := l_ne a
  have H1 : ∀ y, Hom.app φ _ (R.sp q ((c.lw a).ι₁ ((c.dl a b).val *ᵥ y))) = c.L.l • R.sp (R.mv q a (c.dl a b)) ((c.lw a).ι₁ y) :=
    fun y => by have := hφ.red.h₁ y; simpa only [AddMonoidHom.comp_apply, pow_one] using this
  ext x
  constructor
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨(mem_range_fst_iff_primary R h2 lθ lθi _).1 ⟨_, rfl⟩, ?_⟩
    show Hom.app f _ (Hom.app θ _ (R.sp q ((c.lw a).ι₁ (l⁻¹ • (c.dl a b).val *ᵥ y)))) = 0
    rw [kI (R.sp q ((c.lw a).ι₁ _)) ((R.sp₁ q a).pr _)]
    have e := H1 (l⁻¹ • y)
    rw [Matrix.mulVec_smul] at e
    show Hom.app φ _ (R.sp q ((c.lw a).ι₁ (l⁻¹ • (c.dl a b).val *ᵥ y))) = 0
    rw [e]
    have := cast_smul ((R.sp (R.mv q a (c.dl a b))).comp (c.lw a).ι₁) c.L.l (l⁻¹ • y)
    simp only [AddMonoidHom.comp_apply] at this
    rw [← this, smul_smul, mul_inv_cancel₀ hl, one_smul]
    exact (R.sp₁ _ a).int y hy
  · rintro ⟨hx, hf⟩
    obtain ⟨y, rfl⟩ := (mem_range_fst_iff_primary R h2 lθ lθi x).2 hx
    rw [kI (R.sp q ((c.lw a).ι₁ y)) ((R.sp₁ q a).pr _)] at hf
    have e := H1 (((c.dl a b)⁻¹).val *ᵥ y)
    rw [mul_inv_vec] at e
    have hz : ((R.sp (R.mv q a (c.dl a b))).comp (c.lw a).ι₁) (l • (((c.dl a b)⁻¹).val *ᵥ y)) = 0 := by
      rw [cast_smul]; simp only [AddMonoidHom.comp_apply]; rw [← e]; exact hf
    obtain ⟨a0, ha0, hint⟩ := ((InfiniteLevelSubspaces.rsysWAtPoint R h a (R.mv q a (c.dl a b))).2.1 _).1 hz
    have hline : R.sp q ((c.lw a).ι₁ ((c.dl a b).val *ᵥ (l⁻¹ • a0))) = 0 := by
      have := zero_of_line (((R.sp q).comp (c.lw a).ι₁).comp (c.dl a b).val.mulVecLin.toAddMonoidHom) (l⁻¹ • a0)
        fun t => by
          apply kill R hφ
          simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply]
          rw [H1]
          have h0 : R.sp (R.mv q a (c.dl a b)) ((c.lw a).ι₁ ((t * l⁻¹) • a0)) = 0 := ha0 (t * l⁻¹)
          rw [smul_smul, h0, smul_zero]
      simpa only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply] using this
    refine ⟨(c.dl a b).val *ᵥ (l • (((c.dl a b)⁻¹).val *ᵥ y) - a0), ⟨_, hint, rfl⟩, ?_⟩
    have hv : l⁻¹ • (c.dl a b).val *ᵥ (l • (((c.dl a b)⁻¹).val *ᵥ y) - a0) = y - (c.dl a b).val *ᵥ (l⁻¹ • a0) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, mul_inv_vec, smul_sub, smul_smul, inv_mul_cancel₀ hl, one_smul,
        Matrix.mulVec_smul]
    show Hom.app θ _ (R.sp q ((c.lw a).ι₁ (l⁻¹ • (c.dl a b).val *ᵥ (l • (((c.dl a b)⁻¹).val *ᵥ y) - a0)))) = _
    rw [hv, map_sub, map_sub, hline, sub_zero]
end kers2

end RigidityKernelImage
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Classical Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf IsRed IsPrimaryPointsMarking HasBoundedDenominators)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace LevelKernelImage
open RigidityKernelImage
variable {c : AllPlacesAboveLSetting} (R : GoodReductionInfiniteLevelPoints c)
variable {q : R.P} {a : c.ι} {V : NaiveModuliObject c.i c.κ} {θ : Hom (R.u q).X V.X} {θi : Hom V.X (R.u q).X}

theorem kernel_reduction_at_conj_place (h : ModuliProblemHypotheses) {b : ℕ} {Y : IwahoriModel.AbelianSchemeWithAction c.D.O c.κ c.D.g} {f : Hom V.X Y.X} (lf : IsOrderLinearHom V.ι Y.i f)
    (h2 : Hom.comp θ θi = Hom.id _) (lθ : IsOrderLinearHom (R.u q).ι V.ι θ) (lθi : IsOrderLinearHom V.ι (R.u q).ι θi)
    {φ : Hom (R.u q).X (R.u (R.mv q a (c.dl a b))).X} (hφ : R.Red q a 1 (c.dl a b) φ)
    (hE : c.L.Eqv (c.L.c (c.w a)) (X := toAbelianSchemeWithAction (R.u q)) (Y₁ := Y) (Y₂ := toAbelianSchemeWithAction (R.u _)) (Hom.comp f θ) φ) :
    (fun y => Hom.app θ _ (R.sp q ((c.lw a).ι₂ ((((c.dl a b)⁻¹).val)ᵀ *ᵥ y)))) '' {y | IwahoriModel.IsIntegralLocalVector y} =
      (fun x => c.L.l • x) '' {x | c.L.IsPrimaryPoint (toAbelianSchemeWithAction V) (c.L.c (c.w a)) x ∧ Hom.app f _ x = 0} := by
  have kI : ∀ w : (R.u q).X.P c.κ, c.L.IsPrimaryPoint (toAbelianSchemeWithAction (R.u q)) (c.L.c (c.w a)) w → (Hom.app f _ (Hom.app θ _ w) = 0 ↔
      Hom.app φ _ w = 0) := fun w hw => by
    rw [← Hom.comp_app]
    exact KernelComparisonAtReduction.ker_iff c.L _ (KernelComparisonAtReduction.lin_comp (X := toAbelianSchemeWithAction (R.u q)) (Y := toAbelianSchemeWithAction V) lf lθ) hφ.red.atPlace₃.lin hE w hw
  set l : DefiniteUnitaryGroup.Ew c.E (c.v a) := (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a))
  have hl : l ≠ 0 := l_ne a
  have H2 : ∀ y, Hom.app φ _ (R.sp q ((c.lw a).ι₂ ((((c.dl a b)⁻¹).val)ᵀ *ᵥ y))) =
      c.L.l • R.sp (R.mv q a (c.dl a b)) ((c.lw a).ι₂ y) :=
    fun y => by have := hφ.red.h₂ y; simpa only [AddMonoidHom.comp_apply, pow_one] using this
  have cs : ∀ y, c.L.l • R.sp q ((c.lw a).ι₂ y) = R.sp q ((c.lw a).ι₂ (l • y)) := fun y => by
    have := cast_smul ((R.sp q).comp (c.lw a).ι₂) c.L.l y
    simp only [AddMonoidHom.comp_apply] at this
    exact this.symm
  have cs' : ∀ y, c.L.l • R.sp (R.mv q a (c.dl a b)) ((c.lw a).ι₂ y) =
      R.sp (R.mv q a (c.dl a b)) ((c.lw a).ι₂ (l • y)) := fun y => by
    have := cast_smul ((R.sp (R.mv q a (c.dl a b))).comp (c.lw a).ι₂) c.L.l y
    simp only [AddMonoidHom.comp_apply] at this
    exact this.symm
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Hom.app θ _ (R.sp q ((c.lw a).ι₂ ((((c.dl a b)⁻¹).val)ᵀ *ᵥ (l⁻¹ • y)))),
      ⟨(mem_range_snd_iff_primary_conj R h2 lθ lθi _).1 ⟨_, rfl⟩, ?_⟩, ?_⟩
    · show Hom.app f _ (Hom.app θ _ (R.sp q ((c.lw a).ι₂ _))) = 0
      rw [kI (R.sp q ((c.lw a).ι₂ _)) ((R.sp₂ q a).pr _), H2, cs', smul_smul, mul_inv_cancel₀ hl, one_smul]
      exact (R.sp₂ _ a).int y hy
    · show c.L.l • Hom.app θ _ _ = Hom.app θ _ _
      rw [← map_nsmul, cs, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hl, one_smul]
  · rintro ⟨x, ⟨hx, hf⟩, rfl⟩
    obtain ⟨y, rfl⟩ := (mem_range_snd_iff_primary_conj R h2 lθ lθi x).2 hx
    rw [kI (R.sp q ((c.lw a).ι₂ y)) ((R.sp₂ q a).pr _)] at hf
    have e := H2 (((c.dl a b).val)ᵀ *ᵥ y)
    rw [tr_inv_vec] at e
    have hz : ((R.sp (R.mv q a (c.dl a b))).comp (c.lw a).ι₂) (l • (((c.dl a b).val)ᵀ *ᵥ y)) = 0 := by
      simp only [AddMonoidHom.comp_apply]; rw [← cs', ← e]; exact hf
    obtain ⟨a0, ha0, hint⟩ := ((InfiniteLevelSubspaces.rsysWAtPoint R h a (R.mv q a (c.dl a b))).2.2.1 _).1 hz
    have hline : R.sp q ((c.lw a).ι₂ ((((c.dl a b)⁻¹).val)ᵀ *ᵥ a0)) = 0 := by
      have := zero_of_line (((R.sp q).comp (c.lw a).ι₂).comp
        ((((c.dl a b)⁻¹).val)ᵀ).mulVecLin.toAddMonoidHom) a0 fun t => by
          apply kill R hφ
          simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply]
          rw [H2]
          have h0 : R.sp (R.mv q a (c.dl a b)) ((c.lw a).ι₂ (t • a0)) = 0 := ha0 t
          rw [h0, smul_zero]
      simpa only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply] using this
    refine ⟨l • (((c.dl a b).val)ᵀ *ᵥ y) - a0, hint, ?_⟩
    show Hom.app θ _ (R.sp q ((c.lw a).ι₂ ((((c.dl a b)⁻¹).val)ᵀ *ᵥ (l • (((c.dl a b).val)ᵀ *ᵥ y) - a0)))) =
      c.L.l • Hom.app θ _ (R.sp q ((c.lw a).ι₂ y))
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, tr_inv_vec, map_sub, map_sub, hline, sub_zero, ← map_nsmul, cs]

end LevelKernelImage
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Classical Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf IsRed IsPrimaryPointsMarking HasBoundedDenominators)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace LinearIsogenyComposition
open RigidityKernelImage
variable {c : AllPlacesAboveLSetting}

theorem linear_hom_comp {T : Type} [CommRing T] {u u' u'' : NaiveModuliObject c.i T} {f : Hom u.X u'.X} {g : Hom u'.X u''.X}
    (hf : IsOrderLinearHom u.ι u'.ι f) (hg : IsOrderLinearHom u'.ι u''.ι g) : IsOrderLinearHom u.ι u''.ι (Hom.comp g f) := by
  intro b
  rw [Hom.comp_assoc, hf b, ← Hom.comp_assoc, hg b, Hom.comp_assoc]
theorem mult_comp {T : Type} [CommRing T] {u u' u'' : NaiveModuliObject c.i T} {f : Hom u.X u'.X} {g : Hom u'.X u''.X}
    (hf : IwahoriModel.Mult (pcl u) (pcl u') f 1) (hg : IwahoriModel.Mult (pcl u') (pcl u'') g 1) :
    IwahoriModel.Mult (pcl u) (pcl u'') (Hom.comp g f) 1 := by
  intro S s x y
  rw [Hom.comp_app, Hom.comp_app, hg, hf, one_smul]
theorem lvl_comp {T : Type} [CommRing T] {u u' u'' : NaiveModuliObject c.i T} {f : Hom u.X u'.X} {g : Hom u'.X u''.X} {m n : ℕ}
    (hf : Lvl m u u' f) (hg : Lvl n u' u'' g) : Lvl (m * n) u u'' (Hom.comp g f) := by
  refine ⟨fun j => ?_, fun s => ?_⟩
  · rw [Hom.comp_app, hf.1 j, map_nsmul, hg.1 j, mul_smul]
  · rw [Hom.comp_app, hf.2 s, map_nsmul, hg.2 s, mul_smul]

theorem comm_inc {a a' : c.ι} (hne : a' ≠ a) (k : LocalGL₃ (c.v a)) (d : LocalGL₃ (c.v a')) :
    (c.lw a).inc k * (c.lw a').inc d = (c.lw a').inc d * (c.lw a).inc k := by
  rw [← c.inc_one, ← c.inc_one, ← map_mul, ← map_mul]
  congr 1
  funext i
  simp only [Pi.mul_apply]
  by_cases h1 : i = a
  · subst h1
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (Ne.symm hne), mul_one, one_mul]
  · by_cases h2 : i = a'
    · subst h2
      rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne h1, mul_one, one_mul]
    · rw [Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_of_ne h2]

theorem mv_comm (R : GoodReductionInfiniteLevelPoints c) (p : R.P) {a a' : c.ι} (hne : a' ≠ a) (k : LocalGL₃ (c.v a)) (d : LocalGL₃ (c.v a')) :
    R.mv (R.mv p a' d) a k = R.mv (R.mv p a k) a' d := by
  simp only [GoodReductionInfiniteLevelPoints.mv]
  rw [← R.act_mul, ← R.act_mul]
  congr 1
  symm
  funext i
  simp only [Pi.mul_apply]
  by_cases h1 : i = a
  · subst h1
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (Ne.symm hne), mul_one, one_mul]
  · by_cases h2 : i = a'
    · subst h2
      rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne h1, mul_one, one_mul]
    · rw [Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_of_ne h2]

theorem eqv_iso {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O]
    {W : Type} [Fintype W] (L : IwahoriModel.SplitPlaceIdempotents O W) (w : W) {Rr : Type} [CommRing Rr] [IsNoetherianRing Rr] {g : ℕ}
    {X Y Z : IwahoriModel.AbelianSchemeWithAction O Rr g} (f : Hom X.X Y.X) (k : Hom Y.X Z.X) (ki : Hom Z.X Y.X) (e : Hom.comp ki k = Hom.id _) :
    L.Eqv w (Hom.comp k f) f := by
  refine ⟨?_, IwahoriModel.FrobeniusTypeIsogeny.dvdAt_comp_of_dvdAt k (IwahoriModel.OrderActionQuasiInverse.dividesAt_refl L w f)⟩
  have := IwahoriModel.FrobeniusTypeIsogeny.dvdAt_comp_of_dvdAt ki (IwahoriModel.OrderActionQuasiInverse.dividesAt_refl L w (Hom.comp k f))
  rwa [← Hom.comp_assoc, e, Hom.id_comp] at this

end LinearIsogenyComposition
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Classical Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf IsRed IsPrimaryPointsMarking HasBoundedDenominators)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace SimilarityConstruction
open RigidityKernelImage LinearIsogenyComposition
variable {c : AllPlacesAboveLSetting} (R : GoodReductionInfiniteLevelPoints c)

theorem simOf (p p' : R.P) (a : c.ι) (k : LocalGL₃ (c.v a)) (hk : k ∈ KLf (c.v a)) {V : NaiveModuliObject c.i c.κ}
    {θ : Hom (R.u p).X V.X} {θi : Hom V.X (R.u p).X} {θ' : Hom (R.u p').X V.X} {θi' : Hom V.X (R.u p').X}
    (h1 : Hom.comp θi θ = Hom.id _) (h2 : Hom.comp θ θi = Hom.id _)
    (h1' : Hom.comp θi' θ' = Hom.id _) (h2' : Hom.comp θ' θi' = Hom.id _)
    (lθ : IsOrderLinearHom (R.u p).ι V.ι θ) (lθi' : IsOrderLinearHom V.ι (R.u p').ι θi')
    (mθ : IwahoriModel.Mult (pcl (R.u p)) (pcl V) θ 1) (mθi' : IwahoriModel.Mult (pcl V) (pcl (R.u p')) θi' 1)
    (vθ : Lvl 1 (R.u p) V θ) (vθi' : Lvl 1 V (R.u p') θi')
    (hs1 : ∀ y, Hom.app θ _ (R.sp p ((c.lw a).ι₁ (k.val *ᵥ y))) = Hom.app θ' _ (R.sp p' ((c.lw a).ι₁ y)))
    (hs2 : ∀ y, Hom.app θ _ (R.sp p ((c.lw a).ι₂ (((k⁻¹).val)ᵀ *ᵥ y))) = Hom.app θ' _ (R.sp p' ((c.lw a).ι₂ y)))
    (hF : ∀ a', a' ≠ a → ∀ b, 1 ≤ b → b < 2 * Rank.r → ∃ (Y : IwahoriModel.AbelianSchemeWithAction c.D.O c.κ c.D.g) (f : Hom V.X Y.X)
      (φ : Hom (R.u p).X (R.u (R.mv p a' (c.dl a' b))).X) (φ' : Hom (R.u p').X (R.u (R.mv p' a' (c.dl a' b))).X),
      R.Red p a' 1 (c.dl a' b) φ ∧ R.Red p' a' 1 (c.dl a' b) φ' ∧
      c.L.Eqv (c.w a') (X := toAbelianSchemeWithAction (R.u p)) (Y₁ := Y) (Y₂ := toAbelianSchemeWithAction (R.u _)) (Hom.comp f θ) φ ∧
      c.L.Eqv (c.w a') (X := toAbelianSchemeWithAction (R.u p')) (Y₁ := Y) (Y₂ := toAbelianSchemeWithAction (R.u _)) (Hom.comp f θ') φ') :
    R.Sim a (R.mv p a k) p' := by
  obtain ⟨ψ, ψi, e1, e2, lψ, lψi, mψ, mψi, vψ, vψi, pψ, pψi⟩ := isoK R p a k hk
  refine ⟨Hom.comp θi' (Hom.comp θ ψi), ?_, linear_hom_comp (linear_hom_comp lψi lθ) lθi', mult_comp (mult_comp mψi mθ) mθi',
    ?_, ?_, ?_⟩
  · simp only [Hom.comp_m]
    have := iso_of e2 e1
    have := iso_of h1 h2
    have := iso_of h2' h1'
    infer_instance
  · have := lvl_comp (lvl_comp vψi vθ) vθi'
    rwa [mul_one, mul_one] at this
  · intro y
    simp only [Hom.comp_app]
    rw [pψi, pψi, (c.lw a).inc₁, (c.lw a).inc₂, hs1, hs2, ← Hom.comp_app, ← Hom.comp_app, h1', KernelComparisonAtReduction.app_id,
      KernelComparisonAtReduction.app_id]
    exact ⟨rfl, rfl⟩
  · intro a' hne b hb1 hb2 φ φ' hφ hφ'
    obtain ⟨Y, f, φp, φp', hp, hp', E, E'⟩ := hF a' hne b hb1 hb2
    obtain rfl := InfiniteLevelSubspaces.red_eq R hφ' hp'
    obtain ⟨ψ1, ψ1i, f1, pψ1⟩ : ∃ (ψ1 : Hom (R.u (R.mv p a' (c.dl a' b))).X (R.u (R.mv (R.mv p a k) a' (c.dl a' b))).X)
        (ψ1i : Hom (R.u (R.mv (R.mv p a k) a' (c.dl a' b))).X (R.u (R.mv p a' (c.dl a' b))).X),
        Hom.comp ψ1i ψ1 = Hom.id _ ∧ ∀ y, Hom.app ψ1 _ (R.sp (R.mv p a' (c.dl a' b)) y) =
          R.sp (R.mv (R.mv p a k) a' (c.dl a' b)) ((c.lw a).inc k⁻¹ • y) := by
      have := isoK R (R.mv p a' (c.dl a' b)) a k hk
      rw [mv_comm R p hne k (c.dl a' b)] at this
      obtain ⟨ψ1, ψ1i, f1, -, -, -, -, -, -, -, pψ1, -⟩ := this
      exact ⟨ψ1, ψ1i, f1, pψ1⟩
    have hrig : φ = Hom.comp ψ1 (Hom.comp φp ψi) := hom_ext R _ _ fun y => by
      simp only [Hom.comp_app]
      rw [pψi]
      have eL := hφ.pin ((c.lw a').inc (c.dl a' b)⁻¹ • y)
      rw [RigidityKernelImage.inc_inv] at eL
      rw [eL]
      have eR := hp.pin ((c.lw a').inc (c.dl a' b)⁻¹ • ((c.lw a).inc k • y))
      rw [RigidityKernelImage.inc_inv] at eR
      rw [eR, pψ1]
      congr 1
      rw [smul_comm ((c.lw a).inc k⁻¹) (c.L.l ^ 1)]
      congr 1
      rw [← mul_smul, ← mul_smul, comm_inc hne k⁻¹ (c.dl a' b)⁻¹, mul_assoc, ← map_mul, inv_mul_cancel, map_one,
        mul_one]
    rw [hrig]
    have E0 := eqv_iso c.L (c.w a') (X := toAbelianSchemeWithAction (R.u (R.mv p a k))) (Y := toAbelianSchemeWithAction (R.u (R.mv p a' (c.dl a' b))))
      (Z := toAbelianSchemeWithAction (R.u (R.mv (R.mv p a k) a' (c.dl a' b)))) (Hom.comp φp ψi) ψ1 ψ1i f1
    refine IwahoriModel.FrobeniusTypeIsogeny.eqv_trans E0 ?_
    have E4 := IwahoriModel.FrobeniusTypeIsogeny.eqv_pre (X := toAbelianSchemeWithAction (R.u (R.mv p a k))) lψi E
    have E2 := IwahoriModel.FrobeniusTypeIsogeny.eqv_pre (X := toAbelianSchemeWithAction V) (Y := toAbelianSchemeWithAction (R.u p')) lθi' E'
    rw [Hom.comp_assoc, h2', Hom.comp_id] at E2
    have E3 := IwahoriModel.FrobeniusTypeIsogeny.eqv_pre (X := toAbelianSchemeWithAction (R.u (R.mv p a k))) (Y := toAbelianSchemeWithAction V) (linear_hom_comp lψi lθ) E2
    rw [Hom.comp_assoc] at E4
    rw [Hom.comp_assoc] at E3
    exact IwahoriModel.FrobeniusTypeIsogeny.eqv_trans (IwahoriModel.FrobeniusTypeIsogeny.eqv_symm E4) E3

end SimilarityConstruction
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Classical Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf IsRed IsPrimaryPointsMarking HasBoundedDenominators)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace VertexIndexChoice
open RigidityKernelImage LevelKernelImage LinearIsogenyComposition SimilarityConstruction
variable {c : AllPlacesAboveLSetting} (R : GoodReductionInfiniteLevelPoints c) {Jf : c.ι → Finset ℕ} {X : FlagLevelScheme c (sJ Jf)} {M : ModelBaseChange₃ c.toCy X.toXL₀.f} {pt : R.P → M.A.Pt}

theorem uq_red_comp_f (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (y : M.A.Pt) : M.uq y.red ≫ X.toXL₀.f = spm c.sκ := by
  show ((spm (residue c.𝒪) ≫ y.1) ≫ M.b) ≫ X.toXL₀.f = _
  rw [Category.assoc, Category.assoc, M.sq.w, ← Category.assoc y.1, y.2, Category.id_comp]
  exact (specMap_comp₂₈ _ _).symm

theorem vtxAt (hv : VertexIsogeniesAreReductions) (hJ : OkJ Jf) (hP : R.IsPtM M pt) (p : R.P) {z : Sp c.κ ⟶ X.C}
    (hz : M.uq (pt p).red = z) (K : IsogenyChainsAtPoint X c.sκ z) :
    ∃ (θ : Hom (R.u p).X K.u.X) (θi : Hom K.u.X (R.u p).X), Hom.comp θi θ = Hom.id _ ∧ Hom.comp θ θi = Hom.id _ ∧
      IsIso (Hom.m θ) ∧ IsIso (Hom.m θi) ∧ IsOrderLinearHom (R.u p).ι K.u.ι θ ∧ IsOrderLinearHom K.u.ι (R.u p).ι θi ∧
      IwahoriModel.Mult (pcl (R.u p)) (pcl K.u) θ 1 ∧ IwahoriModel.Mult (pcl K.u) (pcl (R.u p)) θi 1 ∧ Lvl 1 (R.u p) K.u θ ∧
      Lvl 1 K.u (R.u p) θi ∧
      ∀ a, ∀ b ∈ Jf a, ∃ φ, R.Red p a 1 (c.dl a b) φ ∧
        c.L.Eqv (c.w a) (X := toAbelianSchemeWithAction (R.u p)) (Y₁ := ((K.C a).y b).Y) (Y₂ := toAbelianSchemeWithAction (R.u _)) (Hom.comp ((K.C a).y b).f θ) φ ∧
        c.L.Eqv (c.L.c (c.w a)) (X := toAbelianSchemeWithAction (R.u p)) (Y₁ := ((K.C a).y b).Y) (Y₂ := toAbelianSchemeWithAction (R.u _))
          (Hom.comp ((K.C a).y b).f θ) φ := by
  subst hz
  exact hv c R Jf X M pt hJ hP p K

theorem admissibleIndex_of_single {a : c.ι} (h1 : ∀ a', a' ≠ a → Jf a' = jA)
    (h2 : Jf a = jA ∨ ∃ i, 1 ≤ i ∧ i < 2 * Rank.r ∧ Jf a = jP i) : OkJ Jf := by
  intro a'
  by_cases ha : a' = a
  · subst ha
    rcases h2 with e | ⟨i, hi1, hi2, e⟩ <;> rw [e]
    · refine ⟨?_, ?_, subset_rfl⟩ <;> simp only [jA, Finset.mem_range] <;> omega
    · refine ⟨?_, ?_, Finset.erase_subset _ _⟩ <;> simp only [jP, jA, Finset.mem_erase, Finset.mem_range] <;> omega
  · rw [h1 a' ha]
    refine ⟨?_, ?_, subset_rfl⟩ <;> simp only [jA, Finset.mem_range] <;> omega

theorem setS {a : c.ι} (h2 : Jf a = jA ∨ ∃ i, 1 ≤ i ∧ i < 2 * Rank.r ∧ Jf a = jP i) :
    {b | (a, b) ∈ sJ Jf} = sAll ∨ ∃ i, 1 ≤ i ∧ i < 2 * Rank.r ∧ {b | (a, b) ∈ sJ Jf} = indicesExcept i := by
  rcases h2 with e | ⟨i, hi1, hi2, e⟩
  · left; ext b
    simp only [Set.mem_ofPred_eq, sJ, sAll, e, jA, Finset.mem_range]
    omega
  · right; refine ⟨i, hi1, hi2, ?_⟩; ext b
    simp only [Set.mem_ofPred_eq, sJ, indicesExcept, e, jP, jA, Finset.mem_erase, Finset.mem_range]
    omega

end VertexIndexChoice

open RigidityKernelImage LevelKernelImage SimilarityConstruction VertexIndexChoice in
theorem similarity_of_hypotheses (h : ModuliProblemHypotheses) (hd : DK) (hm : ModelSchemeHypotheses) (hh : LocalHeckeResults) (hw : InfiniteLevelSubspacesExist) (hv : VertexIsogeniesAreReductions) (hk : SameFlagsDifferByLevel) : SimP := by
  intro c R Jf X M pt a hJo hJa hP p p' hred
  have hJ : OkJ Jf := admissibleIndex_of_single hJo hJa
  obtain ⟨K⟩ := (hm.chainExists c Jf X c.κ c.sκ hJ).1 _ (uq_red_comp_f M (pt p))
  obtain ⟨θ, θi, h1, h2, i1, -, l1, l2, m1, -, v1, -, he⟩ := vtxAt R hv hJ hP p rfl K
  obtain ⟨θ', θi', h1', h2', i1', -, l1', l2', -, m2', -, v2', he'⟩ := vtxAt R hv hJ hP p' (by rw [hred]) K
  have := i1
  have := i1'
  let s₁ : VLf (c.v a) →+ K.u.X.P c.κ := (Hom.app θ _).comp ((R.sp p).comp (c.lw a).ι₁)
  let s₂ : VLf (c.v a) →+ K.u.X.P c.κ := (Hom.app θ _).comp ((R.sp p).comp (c.lw a).ι₂)
  let s₁' : VLf (c.v a) →+ K.u.X.P c.κ := (Hom.app θ' _).comp ((R.sp p').comp (c.lw a).ι₁)
  let s₂' : VLf (c.v a) →+ K.u.X.P c.κ := (Hom.app θ' _).comp ((R.sp p').comp (c.lw a).ι₂)
  have inj : ∀ {q : R.P} (t : Hom (R.u q).X K.u.X) [IsIso (Hom.m t)] (x : (R.u q).X.P c.κ),
      Hom.app t _ x = 0 ↔ x = 0 := fun t _ x => by
    rw [← map_zero (Hom.app t _)]; exact (InfiniteLevelSubspaces.app_inj t _).eq_iff
  have par1 : IsPar s₁ (R.W₂ p a) s₁.range := ⟨fun y => (inj θ _).trans ((InfiniteLevelSubspaces.rsysWAtPoint R h a p).2.1 y), rfl⟩
  have par2 : IsPar s₂ (IwahoriModel.conn ((R.sp p).comp (c.lw a).ι₂)) s₂.range :=
    ⟨fun y => (inj θ _).trans ((InfiniteLevelSubspaces.rsysWAtPoint R h a p).2.2.1 y), rfl⟩
  have par1' : IsPar s₁' (R.W₂ p' a) s₁.range := ⟨fun y => (inj θ' _).trans ((InfiniteLevelSubspaces.rsysWAtPoint R h a p').2.1 y), by
    ext x
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_range]
    exact (mem_range_fst_iff_primary R (a := a) h2' l1' l2' x).trans (mem_range_fst_iff_primary R (a := a) h2 l1 l2 x).symm⟩
  have par2' : IsPar s₂' (IwahoriModel.conn ((R.sp p').comp (c.lw a).ι₂)) s₂.range :=
    ⟨fun y => (inj θ' _).trans ((InfiniteLevelSubspaces.rsysWAtPoint R h a p').2.2.1 y), by
    ext x
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_range]
    exact (mem_range_snd_iff_primary_conj R (a := a) h2' l1' l2' x).trans (mem_range_snd_iff_primary_conj R (a := a) h2 l1 l2 x).symm⟩
  have perp : ∀ q : R.P, IwahoriModel.perp (IwahoriModel.conn ((R.sp q).comp (c.lw a).ι₂)) ≤ R.W₂ q a := fun q => by
    show R.W₁ q a ≤ R.W₂ q a
    by_cases ho : c.L.IsOrdinaryAtPlace₂ (c.w a) (toAbelianSchemeWithAction (R.u q))
    · exact ((hw c R).ord q a ho).1.le
    · exact ((hw c R).non q a ho).1
  have imgs : ∀ b ∈ {b | (a, b) ∈ sJ Jf},
      (fun y => s₁ ((c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a))⁻¹ • y)) '' UnitarySimilitudeShimura.lat (c.v a) _ (c.dl a b) =
        (fun y => s₁' ((c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a))⁻¹ • y)) '' UnitarySimilitudeShimura.lat (c.v a) _ (c.dl a b) ∧
      (fun y => s₂ ((((c.dl a b)⁻¹).val)ᵀ *ᵥ y)) '' {y | IwahoriModel.IsIntegralLocalVector y} =
        (fun y => s₂' ((((c.dl a b)⁻¹).val)ᵀ *ᵥ y)) '' {y | IwahoriModel.IsIntegralLocalVector y} := by
    intro b hb
    obtain ⟨φ, hφ, E1, E2⟩ := he a b hb.2.2
    obtain ⟨φ', hφ', E1', E2'⟩ := he' a b hb.2.2
    have lf := ((K.C a).typ b hb.2.2).2.lin
    exact ⟨(kernel_reduction_at_place R h lf h2 l1 l2 hφ E1).trans (kernel_reduction_at_place R h lf h2' l1' l2' hφ' E1').symm,
      (kernel_reduction_at_conj_place R h lf h2 l1 l2 hφ E2).trans (kernel_reduction_at_conj_place R h lf h2' l1' l2' hφ' E2').symm⟩
  obtain ⟨k, hkS, hk1, hk2⟩ := hk c.E (c.v a) c.L.l c.lne (c.lw a).deg _ (setS hJa) _ s₁ s₂ s₁' s₂' _ _ _ _ _ _
    par1 par1' par2 par2' (perp p) (perp p') imgs
  refine ⟨k, hkS, simOf R p p' a k (Subgroup.mem_inf.1 hkS).1 h1 h2 h1' h2' l1 l2' m1 m2' v1 v2'
    (fun y => hk1 y) (fun y => hk2 y) ?_⟩
  intro a' hne b hb1 hb2
  have hbJ : b ∈ Jf a' := by rw [hJo a' hne]; simp only [jA, Finset.mem_range]; omega
  obtain ⟨φ, hφ, E, -⟩ := he a' b hbJ
  obtain ⟨φ', hφ', E', -⟩ := he' a' b hbJ
  exact ⟨_, _, φ, φ', hφ, hφ', E, E'⟩

end UnitaryVanishing
end
end
