import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.CoverContext
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.AnalyticData
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.RiemannForms
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.ComplexTorusLattice
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.MajorantPositivity
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace IwahoriModel.CMPointFrame
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def frm (t : ℂ) : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (Fin Rank.r) ℂ := fromRows 1 (t • 1)
theorem explicitFrame_conjTranspose (t : ℝ) : (frm t)ᴴ = fromCols 1 ((t : ℂ) • 1) := by
  ext i (j | j) <;> by_cases h : i = j <;> simp [frm, h, eq_comm]
theorem frm_S (t : ℝ) : (frm t)ᴴ * UnitaryCusps.Sfm ℂ = fromCols ((t : ℂ) • 1) 1 := by
  rw [explicitFrame_conjTranspose, UnitaryCusps.Sfm, fromCols_mul_fromBlocks]; simp
theorem frm_gram (t : ℝ) : (frm t)ᴴ * UnitaryCusps.Sfm ℂ * frm t = ((2 * t : ℝ) : ℂ) • 1 := by
  rw [frm_S, frm, fromCols_mul_fromRows]; simp [two_mul, add_smul]
theorem frm_J (Z : UnitaryCusps.InfiniteFrame F) (w : InfinitePlace F) (t : ℝ) (ht : t ≠ 0) (hZ : Z w = frm t) :
    FrameComplexStructure₂ Z w = I • fromBlocks 0 (((t : ℂ)⁻¹) • 1) ((t : ℂ) • 1) 0 := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hi : (((2 * t : ℝ) : ℂ) • (1 : Matrix (Fin Rank.r) (Fin Rank.r) ℂ))⁻¹ = (((2 * t : ℝ) : ℂ))⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (by push_cast; simp [ht']), Matrix.one_mul, one_smul])
  have e : frm t * (((2 * t : ℝ) : ℂ))⁻¹ • (1 : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) * (frm t)ᴴ * UnitaryCusps.Sfm ℂ =
      (((2 * t : ℝ) : ℂ))⁻¹ • (frm t * ((frm t)ᴴ * UnitaryCusps.Sfm ℂ)) := by
    simp [Matrix.mul_assoc]
  unfold FrameComplexStructure₂
  rw [hZ, frm_gram, hi, e, frm_S, frm, fromRows_mul_fromCols]
  congr 1
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [h] <;> field_simp <;> ring
theorem blk_map (φ : F →+* ℂ) (x p q : F) : (fromBlocks (x • 1) (p • 1) (q • 1) (x • 1) :
    Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F).map φ = fromBlocks (φ x • 1) (φ p • 1) (φ q • 1) (φ x • 1) := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [h]
theorem key (c : UnitaryPELSetting F) (t₀ m₀ : ℤ) (α : ℂ) (h1 : α + conj α = t₀) (h2 : α * conj α = m₀) (hy : 0 < α.im) :
    ∃ (Z : UnitaryCusps.InfiniteFrame F) (B : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F), UnitaryCusps.IsNeg Z ∧
      ∀ w : InfinitePlace F, B.map w.embedding = (α.re : ℂ) • 1 - (α.im : ℂ) • FrameComplexStructure₂ Z w := by
  have hre : (t₀ : ℂ) = 2 * α.re := by rw [← h1, Complex.add_conj]; push_cast; ring
  have hm : (m₀ : ℂ) = α.re ^ 2 + α.im ^ 2 := by
    rw [← h2, Complex.mul_conj, Complex.normSq_apply]; push_cast; ring
  have hb : ∀ w : InfinitePlace F, w.embedding c.ξ = I * ((w.embedding c.ξ).im : ℂ) := fun w => by
    have h := congrArg Complex.re (ComplexPointsUniformised.emb_star w.embedding c.ξ)
    rw [c.ξ_star, map_neg, Complex.neg_re, Complex.conj_re] at h
    apply Complex.ext <;> simp <;> linarith
  let t : InfinitePlace F → ℝ := fun w => -(2 * α.im * (w.embedding c.ξ).im)
  have ht : ∀ w, t w < 0 := fun w => neg_neg_of_pos (mul_pos (mul_pos two_pos hy) (c.ξ_im w))
  refine ⟨fun w => frm (t w), fromBlocks (((t₀ : F) / 2) • 1) ((-(2 * c.ξ)⁻¹) • 1)
    ((((4 * m₀ - t₀ ^ 2 : ℤ) : F) / 2 * c.ξ) • 1) (((t₀ : F) / 2) • 1), fun w => ?_, fun w => ?_⟩
  · have e : (-((frm (t w))ᴴ * UnitaryCusps.Sfm ℂ * frm (t w))) = ((-(2 * t w) : ℝ) : ℂ) • (1 : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) := by
      rw [frm_gram]; push_cast; simp
    change (-((frm (t w))ᴴ * UnitaryCusps.Sfm ℂ * frm (t w))).PosDef
    rw [e]
    exact Matrix.PosDef.one.smul (by exact_mod_cast (by linarith [ht w] : 0 < -(2 * t w)))
  · rw [frm_J _ w (t w) (ht w).ne rfl]
    have hbw := c.ξ_im w
    set b := (w.embedding c.ξ).im with hbd
    have hb' : w.embedding c.ξ = I * (b : ℂ) := hb w
    have b0 : (b : ℂ) ≠ 0 := by exact_mod_cast hbw.ne'
    have y0 : (α.im : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have e0 : w.embedding ((t₀ : F) / 2) = α.re := by
      rw [map_div₀, map_intCast, hre, map_ofNat]; field_simp
    have e1 : w.embedding (-(2 * c.ξ)⁻¹) = I / (2 * b) := by
      rw [map_neg, map_inv₀, map_mul, hb', map_ofNat]
      field_simp
      simp
    have e2 : w.embedding (((4 * m₀ - t₀ ^ 2 : ℤ) : F) / 2 * c.ξ) = 2 * α.im ^ 2 * b * I := by
      rw [map_mul, map_div₀, map_intCast, hb', map_ofNat]
      push_cast
      rw [hm, hre]; ring
    have et : ((t w : ℝ) : ℂ) = -(2 * α.im * b) := by simp [t, hbd]
    rw [et, blk_map, e0, e1, e2]
    ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [h] <;> field_simp
end IwahoriModel.CMPointFrame
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open scoped ComplexConjugate
noncomputable section
namespace IwahoriModel.CMPointFrame
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem scal {g : ℕ} {Z : UnitaryCusps.InfiniteFrame F} {B : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F} {α : ℂ}
    (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) ≃ₗ[ℝ] (Fin g → ℂ))
    (hJ : ∀ v, jR (fun w => FrameComplexStructure₂ Z w *ᵥ v w) = -(I • jR v))
    (hB : ∀ w : InfinitePlace F, B.map w.embedding = (α.re : ℂ) • 1 - (α.im : ℂ) • FrameComplexStructure₂ Z w) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) :
    jR (archimedeanEmbeddingVector (B *ᵥ y)) = α • jR (archimedeanEmbeddingVector y) := by
  have e : archimedeanEmbeddingVector (B *ᵥ y) = α.re • archimedeanEmbeddingVector y - α.im • (fun w => FrameComplexStructure₂ Z w *ᵥ archimedeanEmbeddingVector y w) := by
    funext w
    have h : archimedeanEmbeddingVector (B *ᵥ y) w = (B.map w.embedding) *ᵥ archimedeanEmbeddingVector y w := by
      ext i; simp [archimedeanEmbeddingVector, mulVec, dotProduct]
    rw [h, hB, sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec]
    ext i; simp
  rw [e, map_sub, map_smul, map_smul, hJ]
  ext i
  have hα := (Complex.re_add_im α).symm
  simp
  linear_combination (-jR (archimedeanEmbeddingVector y) i) * hα
theorem lat_mul {g : ℕ} {Γ : Submodule ℤ (Fin g → ℂ)} (hΓ : UnitarySimilitudeShimura.IsLat Γ) {α : ℂ}
    (h : ∀ z ∈ Γ, ∃ n : ℕ, 0 < n ∧ n • (α • z) ∈ Γ) : ∃ m : ℕ, 0 < m ∧ ∀ z ∈ Γ, ((m : ℂ) * α) • z ∈ Γ := by
  obtain ⟨b, rfl⟩ := hΓ
  choose n n0 hn using fun i => h (b i) (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨∏ i, n i, Finset.prod_pos fun i _ => n0 i, fun z hz => ?_⟩
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have e : (((∏ j, n j : ℕ) : ℂ) * α) • b i = (∏ j ∈ Finset.univ.erase i, n j) • n i • α • b i := by
      rw [← Finset.mul_prod_erase Finset.univ n (Finset.mem_univ i)]
      simp only [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      push_cast; ring_nf
    rw [e]
    exact Submodule.smul_of_tower_mem _ _ (hn i)
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [smul_comm]; exact Submodule.smul_mem _ a hx
theorem ind_rel {g : ℕ} {X : AbS ℂ g} {Γ : Submodule ℤ (Fin g → ℂ)} {e} (h : UnitarySimilitudeShimura.Unif X.f X.L g Γ e) {φ : End X} {μ : ℂ}
    (hφ : Un.Ind h h (μ • LinearMap.id) (End.h φ)) (A B : ℤ) (hq : μ * μ - A * μ + B = 0) :
    φ * φ - (A : End X) * φ + (B : End X) = 0 := by
  refine HeckeRelationCalculus.ptDet rigid_holds₂ (X := X) (Y := X) _ 0 fun x _ _ _ => ?_
  obtain ⟨z, rfl⟩ := Un.pt_surj h x
  let ev : End X →+ X.P ℂ := AddMonoidHom.mk' (fun u => Hom.app (End.h u) _ (Un.pt h z)) fun a b => Hom.add_app a b _ _
  have e1 : ev φ = Un.pt h (μ • z) := hφ z
  have e2 : ev (φ * φ) = Un.pt h (μ • μ • z) := (Hom.comp_app φ φ _ _).trans (by
    rw [show Hom.app (End.h φ) _ (Un.pt h z) = _ from hφ z]; exact hφ _)
  have e3 : ev 1 = Un.pt h z := Subtype.ext (Category.comp_id _)
  change ev _ = ev 0
  have e4 : μ • μ • z - A • μ • z + B • z = 0 := by
    ext i
    simp
    linear_combination z i * hq
  rw [← zsmul_eq_mul, ← zsmul_one B, map_add, map_sub, map_zsmul, map_zsmul, e1, e2, e3, ← map_zsmul, ← map_zsmul,
    ← map_sub, ← map_add, e4, map_zero, map_zero]
theorem conj_tau (c : UnitaryPELSetting F) (j : c.D.I) (b : c.D.O) :
    conj (c.sC (c.D.τ j b)) = c.sC (c.D.τ j (star b)) := by
  rw [c.emb_eq, c.emb_eq, c.orderEquiv_star, ComplexPointsUniformised.emb_star]
theorem tau_tr (c : UnitaryPELSetting F) (j : c.D.I) : c.sC (c.D.τ j (c.D.a : c.D.O)) + conj (c.sC (c.D.τ j (c.D.a : c.D.O))) = c.D.t₀ := by
  rw [conj_tau, ← map_add, ← map_add, c.D.a_tr]; simp
theorem embedding_mul_conj_eq_norm (c : UnitaryPELSetting F) (j : c.D.I) : c.sC (c.D.τ j (c.D.a : c.D.O)) * conj (c.sC (c.D.τ j (c.D.a : c.D.O))) = c.D.m₀ := by
  rw [conj_tau, ← map_mul, ← map_mul, c.D.a_mul_star]; simp
theorem tau_im (c : UnitaryPELSetting F) (j : c.D.I) : (c.sC (c.D.τ j (c.D.a : c.D.O))).im ≠ 0 := by
  intro h
  have hc : conj (c.sC (c.D.τ j (c.D.a : c.D.O))) = c.sC (c.D.τ j (c.D.a : c.D.O)) := Complex.conj_eq_iff_im.2 h
  have h1 := tau_tr c j
  have h2 := embedding_mul_conj_eq_norm c j
  rw [hc] at h1 h2
  have h3 : ((c.D.t₀ ^ 2 : ℤ) : ℂ) = ((4 * c.D.m₀ : ℤ) : ℂ) := by
    push_cast; rw [← h1, ← h2]; ring
  have h4 : c.D.t₀ ^ 2 = 4 * c.D.m₀ := by exact_mod_cast h3
  have h5 : Even (c.D.t₀ ^ 2) := ⟨2 * c.D.m₀, by rw [h4]; ring⟩
  exact (Int.not_even_iff_odd.2 c.D.odd) (Int.even_pow'  two_ne_zero |>.1 h5)
theorem ex_j (c : UnitaryPELSetting F) : ∃ j, 0 < (c.sC (c.D.τ j (c.D.a : c.D.O))).im := by
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
  obtain ⟨j, -⟩ : ∃ j, c.emb j = φ := c.emb.surjective φ
  rcases lt_or_gt_of_ne (tau_im c j) with h | h
  · refine ⟨c.D.cI j, ?_⟩
    rw [c.D.τ_c, ← conj_tau, Complex.conj_im]; linarith
  · exact ⟨j, h⟩
end IwahoriModel.CMPointFrame
open NumberField Matrix in
theorem IwahoriModel.cmPt (hs : IwahoriModel.UniformisationSurjective) (un0 : _root_.UnitaryShimuraModels.DifferentialInducesHom) : IwahoriModel.CMPointExistence := by
  intro F _ _ _ c _ _
  obtain ⟨j, hj⟩ := IwahoriModel.CMPointFrame.ex_j c
  have h1 := IwahoriModel.CMPointFrame.tau_tr c j
  have h2 := IwahoriModel.CMPointFrame.embedding_mul_conj_eq_norm c j
  set α := c.sC (c.D.τ j (c.D.a : c.D.O)) with hα
  obtain ⟨Z, B, hZ, hB⟩ := IwahoriModel.CMPointFrame.key c c.D.t₀ c.D.m₀ α h1 h2 hj
  obtain ⟨p, Γ, e, jR, hU, hJ, hmem, hsur, -⟩ := hs F c Z 1 hZ
  have hn : ∀ z ∈ Γ, ∃ n : ℕ, 0 < n ∧ n • (α • z) ∈ Γ := fun z hz => by
    obtain ⟨y, rfl⟩ := hsur z hz
    rw [← IwahoriModel.CMPointFrame.scal jR hJ hB y]
    obtain ⟨n, hn, h⟩ := c.D.tors (c.eV.symm (((1 : IwahoriModel.GUa F)⁻¹ : IwahoriModel.GUa F).1.val *ᵥ IwahoriModel.rationalToAdelicVector (B *ᵥ y)))
    refine ⟨n, hn, ?_⟩
    have e1 : IwahoriModel.archimedeanEmbeddingVector (n • (B *ᵥ y)) = n • IwahoriModel.archimedeanEmbeddingVector (B *ᵥ y) := by
      ext w i; simp [IwahoriModel.archimedeanEmbeddingVector]
    have e2 : IwahoriModel.rationalToAdelicVector (n • (B *ᵥ y)) = n • IwahoriModel.rationalToAdelicVector (B *ᵥ y) := by
      ext i : 1; simp [IwahoriModel.rationalToAdelicVector]
    rw [← map_nsmul, ← e1, hmem, e2, mulVec_smul, map_nsmul]
    exact h
  obtain ⟨m, hm, hT⟩ := IwahoriModel.CMPointFrame.lat_mul hU.lat hn
  obtain ⟨φ, hφ⟩ := _root_.UnitaryShimuraModels.Un.ex_hom hU hU (((m : ℂ) * α) • LinearMap.id) hT
  refine ⟨p, φ, j, m, hm, ?_, ?_⟩
  · refine IwahoriModel.CMPointFrame.ind_rel hU hφ _ _ ?_
    have : α * α - c.D.t₀ * α + c.D.m₀ = 0 := by rw [← h1, ← h2]; ring
    push_cast
    linear_combination (m : ℂ) ^ 2 * this
  · obtain ⟨⟨d⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds ℂ _ p.X
    obtain ⟨ℓ, l⟩ := un0.1 _ p.X d Γ e hU
    obtain ⟨D, hD, -⟩ := _root_.UnitaryShimuraModels.lieD_holds ℂ _ _ p.X p.X d d φ
    have e1 := _root_.UnitaryShimuraModels.Un.Ind.uniq (_root_.UnitaryShimuraModels.Un.ind_of hU hU un0 l l hD) hφ
    refine ⟨d, D, hD, LinearMap.ext fun v => ℓ.injective ?_⟩
    simpa using LinearMap.congr_fun e1 (ℓ v)
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel
namespace UniformizationFromData
open UnIff (thetaX exists_rational_sub_mem_lattice)
theorem fg_fill {M : Type} [AddCommGroup M] (Γ L : AddSubgroup M) (hf : Γ.toIntSubmodule.FG)
    (h : ∀ n : ℕ, 0 < n → ∀ z ∈ Γ, ∃ l ∈ L, ∃ γ ∈ Γ, z = l + n • γ) : Γ ≤ L := by
  let B : Submodule ℤ Γ.toIntSubmodule := (L.toIntSubmodule).comap Γ.toIntSubmodule.subtype
  have : Module.Finite ℤ Γ.toIntSubmodule := Module.Finite.iff_fg.2 hf
  have div : ∀ n : ℕ, 0 < n → ∀ q : Γ.toIntSubmodule ⧸ B, ∃ q', q = n • q' := fun n hn q => by
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨l, hl, γ, hγ, e⟩ := h n hn z hz
    refine ⟨Submodule.Quotient.mk ⟨γ, hγ⟩, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    show z - n • γ ∈ L
    rw [e, add_sub_cancel_right]; exact hl
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (Ideal.span {(2 : ℤ)})
    (⊤ : Submodule ℤ (Γ.toIntSubmodule ⧸ B)) Module.Finite.fg_top (fun q _ => by
      obtain ⟨q', e⟩ := div 2 two_pos q
      rw [e, show (2 : ℕ) • q' = (2 : ℤ) • q' from (two_nsmul _).trans (two_zsmul _).symm]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial)
  have hne : r ≠ 0 := fun e => by
    rw [e, zero_sub, neg_mem_iff, Ideal.mem_span_singleton] at hr
    omega
  have hq : ∀ q : Γ.toIntSubmodule ⧸ B, q = 0 := fun q => by
    obtain ⟨q', e⟩ := div r.natAbs (Int.natAbs_pos.2 hne) q
    have h1 : r • q' = 0 := hr0 q' trivial
    rw [e]
    rcases Int.natAbs_eq r with h2 | h2
    · rw [h2] at h1; simpa using h1
    · rw [h2, neg_smul, neg_eq_zero] at h1; simpa using h1
  intro z hz
  have := hq (Submodule.Quotient.mk ⟨z, hz⟩)
  rw [Submodule.Quotient.mk_eq_zero] at this
  exact this
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {c : UnitaryPELSetting F} {ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r} {i : IwahoriModel.SG.Lev c.D} {R : Type} [CommRing R]
  {s₀ : 𝓞 c.k →+* R} {S : IwahoriModel.SG.Sh i s₀} {ω : _root_.UnitaryShimuraModels.Coc S.X} {o : IwahoriModel.SG.HodgeBundleLieFrames S ω} {a : ω.I} {y : Sp ℂ ⟶ S.X}
  {Z : UnitaryCusps.InfiniteFrame F} {x : GUa F}
def jH (D : PhiDat c ε o a y Z x) : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (Fin c.D.g → ℂ) :=
  AddMonoidHom.mk' (fun z => D.jR (archimedeanEmbeddingVector z)) fun u v => by
    rw [← map_add]; congr 1; funext w j; simp [archimedeanEmbeddingVector]
theorem eta_pt (D : PhiDat c ε o a y Z x) (z : UnitaryLift.EvenUnitaryIndex Rank.r → F) :
    D.p.μ.η (thetaX c x z) = _root_.UnitaryShimuraModels.Un.pt D.hun (jH D z) :=
  Subtype.ext (by rw [_root_.UnitaryShimuraModels.Un.pt_val]; exact D.hη z)
theorem periodMap_mem_lattice_iff (D : PhiDat c ε o a y Z x) (z : UnitaryLift.EvenUnitaryIndex Rank.r → F) : jH D z ∈ D.Γ ↔ thetaX c x z ∈ c.D.Λ := by
  rw [← _root_.UnitaryShimuraModels.Un.pt_zero D.hun, ← eta_pt, D.p.μ.ker]
theorem exists_periodMap_eq_of_mem_lattice (D : PhiDat c ε o a y Z x) {z : Fin c.D.g → ℂ} (hz : z ∈ D.Γ) : ∃ u, jH D u = z := by
  obtain ⟨b₀, hb⟩ := D.hun.lat
  have hfg : D.Γ.toAddSubgroup.toIntSubmodule.FG := by
    show D.Γ.FG
    rw [hb]; exact Submodule.fg_span (Set.finite_range _)
  have key := fg_fill D.Γ.toAddSubgroup ((jH D).range ⊓ D.Γ.toAddSubgroup) hfg fun n hn z hz => by
    have hp := _root_.UnitaryShimuraModels.Un.pt_tors D.hun hn hz
    obtain ⟨u, hu⟩ := D.p.μ.surj _ n hn hp
    obtain ⟨v, hv⟩ := exists_rational_sub_mem_lattice c x c.Λ_open u
    have e1 : D.p.μ.η u = D.p.μ.η (thetaX c x v) := by
      rw [← sub_eq_zero, ← map_sub]; exact (D.p.μ.ker _).2 hv
    rw [hu, eta_pt, _root_.UnitaryShimuraModels.Un.pt_eq_iff] at e1
    have hnz : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have e2 : z = jH D (n • v) + n • ((n : ℂ)⁻¹ • z - jH D v) := by
      rw [map_nsmul, smul_sub, add_sub_cancel, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hnz, one_smul]
    refine ⟨jH D (n • v), ⟨⟨_, rfl⟩, ?_⟩, _, e1, e2⟩
    have : jH D (n • v) = z - n • ((n : ℂ)⁻¹ • z - jH D v) := eq_sub_of_add_eq e2.symm
    rw [this]
    exact D.Γ.sub_mem hz (D.Γ.toAddSubgroup.nsmul_mem e1 n)
  obtain ⟨⟨u, hu⟩, -⟩ := key hz
  exact ⟨u, hu⟩
theorem uniformisationRelation_of_datum (D : PhiDat c ε o a y Z x) : IsUniformisedBy c D.p Z x :=
  ⟨D.Γ, D.e, D.jR, D.hun, D.hJ, fun z => periodMap_mem_lattice_iff D z, fun z hz => exists_periodMap_eq_of_mem_lattice D hz, D.hη⟩
end UniformizationFromData
end IwahoriModel
end
end
