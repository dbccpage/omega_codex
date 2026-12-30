import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.ExtendingHomomorphisms
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.Recognition
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.CrystallineLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.LiftingStatements
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
set_option linter.unusedVariables false

noncomputable section
namespace FramedDeformation.IntegralMatrixEntryNorm
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem mem_integers_iff_norm_le_one₁₄ (x : Ql l) : x ∈ Ol l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
  simp

theorem norm_le (x : Ol l) : ‖(x : Ql l)‖ ≤ 1 := (mem_integers_iff_norm_le_one₁₄ _).1 x.2

theorem lift_gl (X Y : Matrix (Fin m) (Fin m) (Ql l)) (hX : ∀ i j, ‖X i j‖ ≤ 1)
    (hY : ∀ i j, ‖Y i j‖ ≤ 1) (h : X * Y = 1) :
    ∃ U : GL (Fin m) (Ol l), (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) U).val = X := by
  let X' : Matrix (Fin m) (Fin m) (Ol l) := fun i j => ⟨X i j, (mem_integers_iff_norm_le_one₁₄ _).2 (hX i j)⟩
  let Y' : Matrix (Fin m) (Fin m) (Ol l) := fun i j => ⟨Y i j, (mem_integers_iff_norm_le_one₁₄ _).2 (hY i j)⟩
  have hX' : X'.map (algebraMap (Ol l) (Ql l)) = X := by ext i j; rfl
  have hY' : Y'.map (algebraMap (Ol l) (Ql l)) = Y := by ext i j; rfl
  have inj : Function.Injective (Matrix.map · (algebraMap (Ol l) (Ql l)) :
      Matrix (Fin m) (Fin m) (Ol l) → Matrix (Fin m) (Fin m) (Ql l)) :=
    fun A B e => by ext i j; exact congrFun (congrFun e i) j
  have h1 : X' * Y' = 1 := inj (by
    simp only [Matrix.map_mul, hX', hY', h, Matrix.map_one _ (map_zero _) (map_one _)])
  have h2 : Y' * X' = 1 := mul_eq_one_comm.1 h1
  exact ⟨⟨X', Y', h1, h2⟩, hX'⟩

theorem det_norm (U : GL (Fin m) (Ol l)) :
    ‖(Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) U).val.det‖ = 1 := by
  have : (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) U).val.det =
      (((Matrix.GeneralLinearGroup.det U : (Ol l)ˣ) : Ol l) : Ql l) := by
    simp only [Matrix.GeneralLinearGroup.map]
    exact (RingHom.map_det (algebraMap (Ol l) (Ql l)) _).symm
  rw [this]
  exact (LocalLiftingRing.B.unit_norm _).1

theorem inv_norm (U : GL (Fin m) (Ol l)) (i j : Fin m) :
    ‖(Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) U)⁻¹.val i j‖ ≤ 1 := by
  rw [← map_inv]
  exact norm_le _

theorem ent_norm (U : GL (Fin m) (Ol l)) (i j : Fin m) :
    ‖(Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) U).val i j‖ ≤ 1 := norm_le _

end FramedDeformation.IntegralMatrixEntryNorm
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
set_option linter.unusedVariables false

noncomputable section
namespace FramedDeformation.PolarisedBlockShape
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem diag_eq {r : BlockMatrix₃ m (Ql l)} (h1 : r.toBlocks₁₂ = 0) (h2 : r.toBlocks₂₁ = 0) :
    r = Matrix.fromBlocks r.toBlocks₁₁ 0 0 r.toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks r]
  rw [h1, h2]

theorem anti_eq {r : BlockMatrix₃ m (Ql l)} (h1 : r.toBlocks₁₁ = 0) (h2 : r.toBlocks₂₂ = 0) :
    r = Matrix.fromBlocks 0 r.toBlocks₁₂ r.toBlocks₂₁ 0 := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks r]
  rw [h1, h2]

theorem orth_blk {A D : Matrix (Fin m) (Fin m) (Ql l)} {x : Ql l}
    (h : Matrix.fromBlocks A 0 0 D * SplitSymmetricForm m (Ql l) * (Matrix.fromBlocks A 0 0 D)ᵀ = x • SplitSymmetricForm m (Ql l)) :
    D * Aᵀ = x • 1 := by
  have := congrArg Matrix.toBlocks₂₁ h
  simpa [SplitSymmetricForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul] using this

theorem conj_blk {A' B C D : Matrix (Fin m) (Fin m) (Ql l)} :
    (Matrix.fromBlocks 0 B C 0 * Matrix.fromBlocks A' 0 0 D * Matrix.fromBlocks 0 B C 0).toBlocks₂₂ =
      C * A' * B := by
  simp [Matrix.fromBlocks_multiply, Matrix.mul_assoc]

theorem sq_blk {B C : Matrix (Fin m) (Fin m) (Ql l)} :
    (Matrix.fromBlocks 0 B C 0 * Matrix.fromBlocks 0 B C 0).toBlocks₂₂ = C * B := by
  simp [Matrix.fromBlocks_multiply]

theorem mul_blk {A D A' D' : Matrix (Fin m) (Fin m) (Ql l)} :
    (Matrix.fromBlocks A 0 0 D * Matrix.fromBlocks A' 0 0 D').toBlocks₂₂ = D * D' := by
  simp [Matrix.fromBlocks_multiply]

theorem one_blk : (1 : BlockMatrix₃ m (Ql l)).toBlocks₂₂ = 1 := by
  rw [← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₂₂]

theorem gl_inj {U V : GL (Fin m) (Ol l)}
    (h : (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) U).val =
      (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) V).val) : U = V := by
  ext i j
  exact congrFun (congrFun h i) j

end FramedDeformation.PolarisedBlockShape
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
set_option linter.unusedVariables false

noncomputable section
namespace FramedDeformation.PolarisedBlockData
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

open FramedDeformation.PolarisedBlockShape in
theorem blk_data {L : Fld} (fd : Fd L) (hm : 0 < m) {a : G → Ql l} {r : G → BlockMatrix₃ m (Ql l)}
    {R : Rep m (Ol l)} (hr : IsBlockInducedHom True L (Gal (kp L)) a r) (he : Ext L r R) :
    ∃ (c : G) (B C : Matrix (Fin m) (Fin m) (Ql l)), (∀ g ∈ Gal L, c * g * c ∈ Gal L) ∧
      ∀ g ∈ Gal L, r g = Matrix.fromBlocks (gen R g).val 0 0 (r g).toBlocks₂₂ ∧
        (r g).toBlocks₂₂ = C * (gen R (c * g * c)).val * B ∧
        (r g).toBlocks₂₂ * (gen R g).valᵀ = a g • 1 ∧ C * B = 1 := by
  have hLk : Gal L ≤ Gal (kp L) := AutomorphicRepresentationsGL.gal_anti fd.1.le
  obtain ⟨c, hc, hcL, hcc⟩ := PolarisedDeformation.df4.conj_ex fd.1
  obtain ⟨B, C, rc⟩ : ∃ B C, r c = Matrix.fromBlocks 0 B C 0 :=
    ⟨_, _, anti_eq (hr.od c hc hcL).1 (hr.od c hc hcL).2⟩
  have h1 : r c * r c = 1 := by rw [← hr.hom c hc c hc, hcc, hr.one]
  have CB : C * B = 1 := by
    have := congrArg Matrix.toBlocks₂₂ h1
    rwa [rc, sq_blk, one_blk] at this
  have hdg : ∀ g ∈ Gal L, r g = Matrix.fromBlocks (gen R g).val 0 0 (r g).toBlocks₂₂ := by
    intro g hg
    rw [← he g hg]
    exact diag_eq (hr.ev g (hLk hg) hg).1 (hr.ev g (hLk hg) hg).2
  have hin : ∀ g ∈ Gal L, c * g * c ∈ Gal L := by
    intro g hg
    have hcg : c * g ∈ Gal (kp L) := (Gal (kp L)).mul_mem hc (hLk hg)
    have hcgL : c * g ∉ Gal L := fun h => hcL (by simpa using (Gal L).mul_mem h ((Gal L).inv_mem hg))
    exact fd.1.two _ hcg c hc hcgL hcL
  refine ⟨c, B, C, hin, fun g hg => ⟨hdg g hg, ?_, ?_, CB⟩⟩
  · have hcg : c * g ∈ Gal (kp L) := (Gal (kp L)).mul_mem hc (hLk hg)
    have e : r (c * g * c) = r c * r g * r c := by
      rw [hr.hom (c * g) hcg c hc, hr.hom c hc g (hLk hg)]
    have e2 : r c * r (c * g * c) * r c = r g := by
      rw [e]
      calc r c * (r c * r g * r c) * r c = (r c * r c) * r g * (r c * r c) := by
            simp only [mul_assoc]
        _ = r g := by rw [h1, one_mul, mul_one]
    have := congrArg Matrix.toBlocks₂₂ e2
    rw [hdg _ (hin g hg), rc, conj_blk] at this
    exact this.symm
  · have h := hr.orth trivial g (hLk hg)
    rw [hdg g hg] at h
    exact orth_blk h

end FramedDeformation.PolarisedBlockData
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
set_option linter.unusedVariables false

noncomputable section
namespace FramedDeformation.PolarisedBlockIntegralLift
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem norm_one_of {hm : 0 < m} {x : Ql l} {A A' D B C : Matrix (Fin m) (Fin m) (Ql l)}
    (h1 : D = C * A' * B) (h2 : D * Aᵀ = x • 1) (h3 : C * B = 1) (hA : ‖A.det‖ = 1) (hA' : ‖A'.det‖ = 1) :
    ‖x‖ = 1 := by
  have e : x ^ m = A'.det * A.det := by
    have := congrArg Matrix.det h2
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose,
      h1, Matrix.det_mul, Matrix.det_mul] at this
    have hCB := congrArg Matrix.det h3
    rw [Matrix.det_mul, Matrix.det_one] at hCB
    rw [← this]
    linear_combination (A'.det * A.det) * hCB
  have : ‖x‖ ^ m = 1 := by rw [← norm_pow, e, norm_mul, hA, hA', one_mul]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 this

theorem lift_blk (hm : 0 < m) {x : Ql l} {D : Matrix (Fin m) (Fin m) (Ql l)} (U : GL (Fin m) (Ol l))
    (hx : ‖x‖ = 1)
    (h2 : D * (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) U).valᵀ = x • 1) :
    ∃ V : GL (Fin m) (Ol l), (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) V).val = D := by
  set A := Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) U
  have x0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; exact zero_ne_one hx
  have hAi : A.valᵀ * (A⁻¹).valᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_one]
  have hD : D = x • (A⁻¹).valᵀ := by
    calc D = D * (A.valᵀ * (A⁻¹).valᵀ) := by rw [hAi, Matrix.mul_one]
      _ = x • (A⁻¹).valᵀ := by rw [← Matrix.mul_assoc, h2, Matrix.smul_mul, Matrix.one_mul]
  refine FramedDeformation.IntegralMatrixEntryNorm.lift_gl D (x⁻¹ • A.valᵀ) (fun i j => ?_) (fun i j => ?_) ?_
  · rw [hD, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, norm_mul, hx, one_mul]
    exact FramedDeformation.IntegralMatrixEntryNorm.inv_norm U j i
  · rw [Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, norm_mul, norm_inv, hx, inv_one, one_mul]
    exact FramedDeformation.IntegralMatrixEntryNorm.ent_norm U j i
  · rw [hD, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ x0, one_smul,
      ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one]

end FramedDeformation.PolarisedBlockIntegralLift
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
set_option linter.unusedVariables false

noncomputable section
namespace FramedDeformation.SecondBlockReduction₂
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem exists_isRep_toBlocks22 {L : Fld} (fd : Fd L) (hm : 0 < m) {a : G → Ql l} {r : G → BlockMatrix₃ m (Ql l)}
    {R : Rep m (Ol l)} (hr : IsBlockInducedHom True L (Gal (kp L)) a r) (he : Ext L r R) (hR : IsRep (Gal L) R) :
    ∃ S : Rep m (Ol l), IsRep (Gal L) S ∧ ∀ g ∈ Gal L, (r g).toBlocks₂₂ = (gen S g).val := by
  have hLk : Gal L ≤ Gal (kp L) := AutomorphicRepresentationsGL.gal_anti fd.1.le
  obtain ⟨c, B, C, hin, H⟩ := FramedDeformation.PolarisedBlockData.blk_data fd hm hr he
  have ex : ∀ g ∈ Gal L, ∃ V : GL (Fin m) (Ol l),
      (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) V).val = (r g).toBlocks₂₂ := by
    intro g hg
    obtain ⟨e1, e2, e3, e4⟩ := H g hg
    exact FramedDeformation.PolarisedBlockIntegralLift.lift_blk hm (R g) (FramedDeformation.PolarisedBlockIntegralLift.norm_one_of (hm := hm) e2 e3 e4
      (FramedDeformation.IntegralMatrixEntryNorm.det_norm (R g)) (FramedDeformation.IntegralMatrixEntryNorm.det_norm (R (c * g * c)))) e3
  let S : Rep m (Ol l) := fun g => if h : g ∈ Gal L then (ex g h).choose else 1
  have hS : ∀ g ∈ Gal L, (gen S g).val = (r g).toBlocks₂₂ := by
    intro g hg
    simp only [gen, S, dif_pos hg]
    exact (ex g hg).choose_spec
  refine ⟨S, ⟨fun x hx y hy => ?_, ?_⟩, fun g hg => (hS g hg).symm⟩
  · have e : (gen S (x * y)).val = (gen S x).val * (gen S y).val := by
      rw [hS _ ((Gal L).mul_mem hx hy), hS x hx, hS y hy, hr.hom x (hLk hx) y (hLk hy)]
      nth_rewrite 1 [(H x hx).1]
      nth_rewrite 1 [(H y hy).1]
      rw [FramedDeformation.PolarisedBlockShape.mul_blk]
    apply FramedDeformation.PolarisedBlockShape.gl_inj
    rw [map_mul, Units.val_mul]
    exact e
  · have hc : ContinuousOn (fun g => C * (gen R (c * g * c)).val * B) (Gal L) :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const :
        Continuous fun X : Matrix (Fin m) (Fin m) (Ql l) => C * X * B).comp_continuousOn (hR.2.comp
        ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
        (fun g hg => hin g hg))
    exact hc.congr fun g hg => by rw [hS g hg]; exact (H g hg).2.1

theorem red_eq {U V : Rep m (Ol l)} {g : G}
    (h : ∀ i j, ‖(gen U g).val i j - (gen V g).val i j‖ < 1) : red U g = red V g := by
  ext i j
  have h0 : IsLocalRing.residue (Ol l) ((U g).val i j - (V g).val i j) = 0 :=
    AutomorphyLiftingStatement.res_zero (by simpa [gen] using h i j)
  rw [map_sub, sub_eq_zero] at h0
  simpa [red] using h0

end FramedDeformation.SecondBlockReduction₂
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
set_option linter.unusedVariables false

noncomputable section
namespace FramedDeformation

theorem pZero_of (h1 : T.PZeroC) (h2 : T.CrystallineLinks) (h3 : T.BoxLaw) (h4 : CrystallineBox.CrystallineAnyWeight) : T.PolarisedLiftingPotCrystalline := by
  intro l _ m L _ ι wt π' R R' sd pl rel
  have m1 := sd.one
  obtain ⟨lo, hlo⟩ := (Set.finite_range fun p : (L →+* ℂ) × Fin m => wt p.1 p.2).bddBelow
  obtain ⟨hi, hhi⟩ := (Set.finite_range fun p : (L →+* ℂ) × Fin m => wt p.1 p.2).bddAbove
  have hb : ∀ τ i, lo ≤ wt τ i ∧ wt τ i + m ≤ hi + m := fun τ i =>
    ⟨hlo ⟨(τ, i), rfl⟩, by have := hhi ⟨(τ, i), rfl⟩; simp only at this; omega⟩
  have hle : lo ≤ hi + m := by
    obtain ⟨τ⟩ : Nonempty (L →+* ℂ) := inferInstance
    have := hb τ ⟨0, by omega⟩
    omega
  obtain ⟨inv, -, -, lim, -⟩ := h3 l m lo (hi + m) hle
  have sph : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PolarisedDeformation.Sph π' P := fun P hP hl => by
    simpa [Lvl] using sd.lvl P hP hl
  have aut : (crystallineBoxCondition l m lo (hi + m)).Aut False L ι wt := by
    intro L' _ h π r tw cs w att irr lv P hP hl
    exact IrreducibleOfSpan.box h4 ι (wt := fun φ => wt (φ.comp (IntermediateField.inclusion h).toRingHom))
      (fun τ i => hb _ i) m1 cs w att (Crystallinity.ResidualFieldFrobenius.semis irr) hP hl (by simpa [Lvl] using lv P hP hl)
  have boxCrystallineQuotientExists_holds : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → AutomorphyLifting.X.IsCrystallineWeightsIn m lo (hi + m) L P R' :=
    fun P hP hl => IrreducibleOfSpan.box h4 ι hb m1 sd.conjSelfDual₂ sd.wt sd.attachedInitial
      (IrreducibleOfSpan.semis_of_span (S := RegularSemisimpleElements L R') (fun h hh => (Subgroup.mem_inf.1 hh.1).1) pl.big') hP hl
      (sph P hP hl)
  let bd : Fld → ℕ := fun L' => Module.finrank ℚ (kp L') * (m * (m - 1) / 2)
  let tp : Fld → ℕ := fun L' => if RegAt L' R' then bd L' else bd L' - 1
  have main := h1 l m False L ι wt π' R R' (crystallineBoxCondition l m lo (hi + m)) tp sd pl inv lim aut (by
    intro B a r r' pr hε er er'
    have hLk : Gal L ≤ Gal (kp L) := AutomorphicRepresentationsGL.gal_anti pr.fd.1.le
    obtain ⟨S, hS, eS⟩ := SecondBlockReduction₂.exists_isRep_toBlocks22 pr.fd pr.pos pr.gh er pl.rep
    obtain ⟨S', hS', eS'⟩ := SecondBlockReduction₂.exists_isRep_toBlocks22 pr.fd pr.pos pr.gh' er' pl.rep'
    obtain ⟨tq, atq, bq⟩ := h2 l m True L a r r' R R' S S' lo (hi + m) pr.fd pr.pos
      (fun P hP hl => (sd.bf.ell P hP hl).1) pr.gh pr.gh' er er' (fun g hg => ⟨eS g hg, eS' g hg⟩)
      pl.rep pl.rep' hS hS'
      (fun g hg => ⟨pl.red g hg, SecondBlockReduction₂.red_eq fun i j => by
        rw [← eS g hg, ← eS' g hg]
        exact pr.cong g (hLk hg) (Sum.inr i) (Sum.inr j)⟩)
      hle (fun _ => ⟨m - 1, hε⟩) (fun P hP hl => ⟨rel P hP hl, boxCrystallineQuotientExists_holds P hP hl, fun h => absurd trivial h⟩)
    rw [if_pos trivial] at atq
    refine TowerRegularityDescent.localConditionAtPrime_mono atq fun L' tw fd => ?_
    obtain ⟨b1, b2⟩ := bq L' tw fd
    simp only [if_pos trivial] at b1 b2
    show tq L' ≤ if RegAt L' R' then bd L' else bd L' - 1
    split_ifs with hr
    · exact b1
    · have : tq L' < bd L' := lt_of_le_of_ne b1 fun e => hr (b2 e.ge)
      omega)
  refine ⟨main.2 fun L' _ _ => ?_, ?_⟩
  · show (if RegAt L' R' then bd L' else bd L' - 1) ≤ bd L'
    split_ifs <;> omega
  · obtain ⟨L', tw, fd', hle'⟩ := main.1
    have := fd'.1.tr.1
    have pos : 0 < bd L' := Nat.mul_pos Module.finrank_pos (Nat.div_pos (by
      have : 2 ≤ m - 1 + 1 := by omega
      nlinarith [Nat.sub_add_cancel (show 1 ≤ m by omega)]) (by norm_num))
    have hreg : RegAt L' R' := by
      by_contra hn
      have e : tp L' = bd L' - 1 := if_neg hn
      change bd L' ≤ tp L' at hle'
      omega
    exact TowerRegularityDescent.regAt_desc (sd.bf.fd.1.fd) tw pl.rep' hreg

end FramedDeformation

end
end
