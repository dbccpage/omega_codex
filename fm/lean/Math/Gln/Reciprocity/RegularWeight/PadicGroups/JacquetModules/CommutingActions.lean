import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.ProPIwahori
import Gln.Reciprocity.RegularWeight.PadicGroups.JacquetModules.UnlinkedSegments
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SegmentTwistSupports
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.CuspidalSupport
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.IwahoriRestriction
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.CommonEigenfunctional
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.NormValuationInequality
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.DeepLevelOperators
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.SiegelCosetCounts
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Reciprocity.RegularWeight.PadicGroups.JacquetModules.JacquetLemma
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.IwasawaCosets
import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.TaylorWilesParahoric
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.CosetRepresentatives
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open SymplecticTransfer.LB (cv)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
def TwoAb : Prop := ∀ (x : Pt) (m : ℕ) (R : Type) [AddCommGroup R] [Module ℂ R] (σ₁ σ₂ : Representation ℂ (TameTaylorWilesSystems.Gv x.v m) R) (v : R)
  (χ : Fin m → TameTaylorWilesSystems.Fv x.v → ℂ) (ϖ : (TameTaylorWilesSystems.Fv x.v)ˣ) (e : ℕ → ℂ) (b : Fin (m + 1) → ℂ) (ξ : Fin m → BaseChangeAndInduction.Chr x), 0 < m →
  SymplecticTransfer.Smooth σ₁ → SymplecticTransfer.Smooth σ₂ → (∀ g h, σ₁ g * σ₂ h = σ₂ h * σ₁ g) → v ≠ 0 →
  v ∈ TameTaylorWilesSystems.Iso σ₁ (TameTaylorWilesSystems.IwahoriSubgroup₃ x.v m) (TameTaylorWilesSystems.chB x.v (fun i => i.val) χ) →
  (∀ j ≤ m, TameTaylorWilesSystems.hkR σ₁ (TameTaylorWilesSystems.IwahoriSubgroup₃ x.v m) (TameTaylorWilesSystems.IwahoriSubgroup₃ x.v m) (TameTaylorWilesSystems.chB x.v (fun i => i.val) χ) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j)) v = e j • v) →
  (∀ y : R, y ∈ TameTaylorWilesSystems.Iso σ₁ (TameTaylorWilesSystems.IwahoriSubgroup₃ x.v m) (TameTaylorWilesSystems.chB x.v (fun i => i.val) χ) →
    (∀ j ≤ m, TameTaylorWilesSystems.hkR σ₁ (TameTaylorWilesSystems.IwahoriSubgroup₃ x.v m) (TameTaylorWilesSystems.IwahoriSubgroup₃ x.v m) (TameTaylorWilesSystems.chB x.v (fun i => i.val) χ) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j)) y = e j • y) →
    (y ∈ cv σ₁ (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v m) → y = 0) ∧ ∀ d, σ₁ (TameTaylorWilesSystems.ParahoricBlocks.dgU d) y - torC ξ d • y ∈ cv σ₁ (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v m)) →
  (∀ g ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin m), σ₂ g v = v) →
  (∀ k : Fin (m + 1), σ₂.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x.v (Fin m)) (UnitaryTraceFormula.tk x.v m k)⁻¹) v = b k • v) →
  ∃ (z : Fin m → ℂ) (W : Submodule ℂ R) (l₀ : R →ₗ[ℂ] ℂ), (Monotone fun i => (z i).re) ∧
    (∀ k : Fin (m + 1), b k = (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((((k : ℕ) : ℂ) * ((m : ℂ) - (k : ℕ))) / 2) *
      (Finset.univ.val.map fun i => (Ideal.absNorm x.v.asIdeal : ℂ) ^ z i).esymm k) ∧
    (∃ w ∈ W, l₀ w ≠ 0) ∧ (∀ y ∈ cv σ₁ (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v m) ⊔ cv σ₂ (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v m), l₀ y = 0) ∧
    ∀ d₁ d₂, ∀ w ∈ W, σ₁ (TameTaylorWilesSystems.ParahoricBlocks.dgU d₁) (σ₂ (TameTaylorWilesSystems.ParahoricBlocks.dgU d₂) w) ∈ W ⊔ cv σ₁ (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v m) ∧
      l₀ (σ₁ (TameTaylorWilesSystems.ParahoricBlocks.dgU d₁) (σ₂ (TameTaylorWilesSystems.ParahoricBlocks.dgU d₂) w)) = torC ξ d₁ * torC (fun i => BaseChangeAndInduction.nu x (z i)) d₂ * l₀ w
def TwoAbOf : Prop := BlkTwo → TwoAb
end WeightedShifting
end
end
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open SymplecticTransfer.LB (cv action_sub_mem_coinvariantsKer coinvariantsKer_le₂)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace CommutingHeckeActions
open SmoothSubrepExtension
theorem heckeOperator_comm_of_commuting_action {x : Pt} {m : ℕ} {R : Type} [AddCommGroup R] [Module ℂ R] {σ₁ σ₂ : Representation ℂ (TameTaylorWilesSystems.Gv x.v m) R}
    (hc : ∀ g h, σ₁ g * σ₂ h = σ₂ h * σ₁ g) (U V : Subgroup (TameTaylorWilesSystems.Gv x.v m)) (ψ : TameTaylorWilesSystems.Gv x.v m → ℂ) (g h : TameTaylorWilesSystems.Gv x.v m) :
    TameTaylorWilesSystems.hkR σ₁ U V ψ g * σ₂ h = σ₂ h * TameTaylorWilesSystems.hkR σ₁ U V ψ g := by
  unfold TameTaylorWilesSystems.hkR
  refine finsum_induction (fun T : Module.End ℂ R => T * σ₂ h = σ₂ h * T) (by simp) (fun a b ha hb => ?_) fun i => ?_
  · simp only [add_mul, mul_add] at *
    rw [ha, hb]
  · simp only [smul_mul_assoc, mul_smul_comm, hc]
theorem mem_iso {x : Pt} {m : ℕ} {R : Type} [AddCommGroup R] [Module ℂ R] {σ : Representation ℂ (TameTaylorWilesSystems.Gv x.v m) R}
    {U : Subgroup (TameTaylorWilesSystems.Gv x.v m)} {ψ : TameTaylorWilesSystems.Gv x.v m → ℂ} {y : R} : y ∈ TameTaylorWilesSystems.Iso σ U ψ ↔ ∀ u ∈ U, σ u y = ψ u • y := by
  simp [TameTaylorWilesSystems.Iso, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]
end CommutingHeckeActions
open SmoothSubrepExtension CommutingHeckeActions in
theorem twoAbOf_holds : TwoAbOf := by
  intro hB x m R _ _ σ₁ σ₂ v χ ϖ e b ξ hm hs₁ hs₂ hc hv hI hH hJ hK hb
  have := (LocalHarmonicAnalysis.Jac.glD x.v (Fin m)).tg
  have hW := orb_stab σ₂ v
  have hJ' := fun w (hw : w ∈ orbitSpan₂ σ₂ v) => hJ w
    (mem_iso.2 fun u hu => orb_eig (hc u) (mem_iso.1 hI u hu) hw)
    (fun j hj => orb_eig (heckeOperator_comm_of_commuting_action hc _ _ _ _) (hH j hj) hw)
  obtain ⟨z, l, hl, hmo, hU, hT, hz⟩ := hB x m (orbitSpan₂ σ₂ v) (σ₂.subrepresentation _ hW) ⟨v, self_mem σ₂ v⟩ b hm
    (smooth_sub hs₂ _ hW) (fun h => hv (congrArg Subtype.val h)) (orb_gen σ₂ v)
    (fun g hg => Subtype.ext (hK g hg))
    (fun k => Subtype.ext ((alg_map (σ₂.subrepresentation _ hW) σ₂ (orbitSpan₂ σ₂ v).subtype (fun _ _ => rfl) _ _).trans (hb k)))
  obtain ⟨l₀, h0, h1⟩ := exists_extension_vanishing_on (orbitSpan₂ σ₂ v) _ l
    (key hc hs₂ (UnipotentExhaustion.unipotent_exhausted x m) _ hW (fun w hw => (hJ' w hw).1) l hU)
  refine ⟨z, orbitSpan₂ σ₂ v, l₀, hmo, hz, ?_, h1, fun d₁ d₂ w hw => ?_⟩
  · by_contra hn
    refine hl (LinearMap.ext fun w => ?_)
    by_contra hw
    exact hn ⟨w.1, w.2, by rw [h0]; exact hw⟩
  · have hw' : σ₂ (TameTaylorWilesSystems.ParahoricBlocks.dgU d₂) w ∈ orbitSpan₂ σ₂ v := hW _ hw
    have h2 := (hJ' _ hw').2 d₁
    constructor
    · have := add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ (torC ξ d₁) hw')) (Submodule.mem_sup_right h2)
      rwa [add_sub_cancel] at this
    · have h3 := h1 _ (Submodule.mem_sup_left h2)
      rw [map_sub, sub_eq_zero, map_smul] at h3
      have h4 : l₀ (σ₂ (TameTaylorWilesSystems.ParahoricBlocks.dgU d₂) w) = _ := (h0 (σ₂.subrepresentation _ hW (TameTaylorWilesSystems.ParahoricBlocks.dgU d₂) ⟨w, hw⟩)).trans (hT d₂ ⟨w, hw⟩)
      rw [h3, h4, ← h0, smul_eq_mul, mul_assoc]
end WeightedShifting
end
end
section
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Pt GoodPsi)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl ClassEmbedsInProduct Cu IsGenericClass Dat IsQuotientOfProduct₂)
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeightedShifting.UnlinkedInductionEmbedding

theorem character_mul_norm_eq_twist {x : Pt} (ξ : BaseChangeAndInduction.Chr x) : BaseChangeAndInduction.ch (ξ * BaseChangeAndInduction.nu x 1) = LocalHarmonicAnalysis.ClassTwistDual.twistClass (BaseChangeAndInduction.ch ξ) 1 := by
  have e : ξ * BaseChangeAndInduction.nu x 1 = BaseChangeAndInduction.nu x ((1 : ℝ) : ℂ) * ξ := by
    ext t; simp only [MonoidHom.mul_apply, Units.val_mul]; push_cast; ring
  rw [e, ← BaseChangeAndInduction.twist_charClass, AutomorphicTensorProduct.tw_re]; rfl

theorem character_condition_of_continuous {x : Pt} {ξ : BaseChangeAndInduction.Chr x} (c : Continuous ξ) : LocalHarmonicAnalysis.GeometricLemma.IsSegmentClass (BaseChangeAndInduction.ch ξ) :=
  ⟨_, _, _, _, _, _, AutomorphicRepresentationsGL.ZelevinskyClassification.seg_self (LocalCoefficients.Loc.sc_chr c), rfl, rfl⟩

theorem embedding_inducedRep {x : Pt} {n : ℕ} (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) :
    AutomorphicRepresentationsGL.Lc.Emb (AutomorphicComparison.ParabolicInducedSpace β π 0) (AutomorphicRepresentationsGL.parabolicProduct β π) :=
  ⟨(AutomorphicComparison.ParabolicInducedSpace β π 0).subtype, Subtype.val_injective, fun y => y.2, fun _ _ => rfl⟩

theorem class_condition_of_generic {x : Pt} {n : ℕ} {ρ : Rp (GLv (Fin n) x.v)} {ψ : AddChar x.K Circle} (g : ρ.Good)
    (h : AutomorphicRepresentationsGL.Generic ρ ψ) : IsGenericClass ψ (cl ρ) := by
  obtain ⟨_, ⟨Λ, hΛ, y, rfl⟩, w0⟩ := h
  exact ⟨n, ρ, g, rfl, Λ, fun z => w0 (by simp [z]; rfl), hΛ⟩

end WeightedShifting.UnlinkedInductionEmbedding

theorem WeightedShifting.genericUnlinkedSupport_holds : WeightedShifting.GenericUnlinkedSupport := by
  intro x a ρ ψ ξ G g gen cont emb hyp
  rcases Nat.eq_zero_or_pos a with rfl | a0
  · intro i; exact i.elim0
  have gn := WeightedShifting.UnlinkedInductionEmbedding.class_condition_of_generic g gen
  have Z : AutomorphicRepresentationsGL.UnlinkedSegmentsIrreducible := LocalHarmonicAnalysis.ClassTwistDual.unlinkedSegmentsIrreducible_of_cuspIrr LocalHarmonicAnalysis.DescendingProductExponents.cuspIrr fun _ _ _ _ _ => LocalHarmonicAnalysis.DescendingProductExponents.gelfand_kazhdan_generic_dual
  have eL : ClassEmbedsInProduct (cl ρ) (List.ofFn fun i : Fin a => BaseChangeAndInduction.ch (ξ i)) :=
    ⟨a, ρ, AutomorphicRepresentationsGL.borel a, _, g, rfl, ⟨fun i => LocalHarmonicAnalysis.LinkedSegments.good_cl (TameTaylorWilesSystems.ParahoricBlocks.class_character_of_card_eq_one (BaseChangeAndInduction.CuspFormLocalComponents₂.card_borel i) (ξ i)).symm
      (BaseChangeAndInduction.good_chr (cont i)), congrArg List.ofFn (funext fun i => TameTaylorWilesSystems.ParahoricBlocks.class_character_of_card_eq_one (BaseChangeAndInduction.CuspFormLocalComponents₂.card_borel i) (ξ i))⟩, emb⟩
  have cu : ∀ c ∈ List.ofFn (fun i : Fin a => BaseChangeAndInduction.ch (ξ i)), Cu c := fun c hc => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc; exact BaseChangeAndInduction.cuspidal_charClass (cont i)
  have pw : (List.ofFn fun i : Fin a => BaseChangeAndInduction.ch (ξ i)).Pairwise fun d c => LocalHarmonicAnalysis.ClassTwistDual.twistClass c 1 ≠ d :=
    List.pairwise_ofFn.2 fun i j hij e => hyp i j hij (BaseChangeAndInduction.charClass_injective ((WeightedShifting.UnlinkedInductionEmbedding.character_mul_norm_eq_twist (ξ j)).trans e).symm)
  obtain ⟨L', p, s⟩ := WeightedShifting.GenericEmbeddingReordering.exists_sorted LocalHarmonicAnalysis.GeometricLemma.nx (List.ofFn fun i : Fin a => BaseChangeAndInduction.ch (ξ i))
  have eL' : ClassEmbedsInProduct (cl ρ) L' := by
    simpa using WeightedShifting.GenericEmbeddingReordering.reord G gn L' [] _ cu pw p.symm (by simpa using eL)
  have sL' : LocalHarmonicAnalysis.GeometricLemma.IsStandardList L' := ⟨fun c hc => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (p.subset hc); exact WeightedShifting.UnlinkedInductionEmbedding.character_condition_of_continuous (cont i), s⟩
  obtain ⟨β, π, Δ, q, u, iso, sM⟩ := WeightedShifting.GenericUnlinkedSegments.generic_iso_ind_unlinked_segments a0 g G gn
  have gπ : ∀ i, (π i).Good := fun i => AutomorphicRepresentationsGL.Lt.good_fin (q i).2.1
  have eM : ClassEmbedsInProduct (cl ρ) (List.ofFn fun i => cl (π i)) :=
    ⟨a, ρ, β, π, g, rfl, ⟨gπ, rfl⟩, AutomorphicRepresentationsGL.Lc.emb_iso (WeightedShifting.UnlinkedInductionEmbedding.embedding_inducedRep β π) iso⟩
  have P := LocalHarmonicAnalysis.GeometricLemma.sd_uniq Z sM sL' eM eL'
  have k0 : ∀ i, (Δ i).k = 0 := fun i => by
    obtain ⟨j, hj⟩ := List.mem_ofFn.1 (p.subset (P.subset (List.mem_ofFn.2 ⟨i, rfl⟩)))
    have d1 : Fintype.card (β.B i) = 1 := by
      rw [← LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (gπ i), ← hj, BaseChangeAndInduction.dim_charClass (cont j)]
    have h2 := (LocalHarmonicAnalysis.DescendingProductExponents.seg_dual (q i)).1
    have m0 : 0 < (Δ i).m := (q i).1.1
    rw [d1] at h2
    rcases Nat.eq_zero_or_pos (Δ i).k with h | h
    · exact h
    · nlinarith
  exact (TameTaylorWilesSystems.PrincipalSeriesSupport.supp x a β π Δ ρ ξ q u iso g cont (TameTaylorWilesSystems.ParahoricBlocks.supp_of_subquotient_principalSeries g ξ cont emb.subquotient_of_embedding)).2 k0

end
end
section
open scoped Matrix NumberField
open IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer.LB (cv)
noncomputable section
namespace WeightedShifting
namespace DiamondBlockOne
open TameTaylorWilesSystems TameTaylorWilesSystems.ParahoricBlocks

theorem blk_one : BlkOne := by
  intro x a χ ϖ e hχ hϖ he
  have hF := TameTaylorWilesSystems.finIdx
  have hq0 : (Ideal.absNorm x.v.asIdeal : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 fun h => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  set q : ℂ := (Ideal.absNorm x.v.asIdeal : ℂ) with hq
  let τ : ℕ → ℂ := fun j => e j / q ^ (j * (a - j))
  have h0 : ∀ j ≤ a, τ j ≠ 0 := fun j hj => div_ne_zero (he j hj) (pow_ne_zero _ hq0)
  let c : Fin a → ℂ := fun i => τ (i.val + 1) / τ i.val
  have c0 : ∀ i, c i ≠ 0 := fun i => div_ne_zero (h0 _ i.2) (h0 _ i.2.le)
  let rr : Fin a → ℂ := fun i => SymplecticTransfer.Blocks.rho (borel a) i
  have hrr : ∀ i, q ^ rr i ≠ 0 := fun i => by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hq0 h.1
  let b : Fin a → ℂ := fun i => c i * q ^ rr i
  have b0 : ∀ i, b i ≠ 0 := fun i => mul_ne_zero (c0 i) (hrr i)
  choose ξ ξc ξ1 ξ2 using fun i => mkChr (hχ i) hϖ (b0 i)
  let Ξ : Fin a → (Fv x.v)ˣ →* ℂˣ := fun i => ξ i * nh x.v (rr i)
  have nm1 : ∀ t : (Fv x.v)ˣ, Valued.v (t : Fv x.v) = 1 → ‖(t : Fv x.v)‖ = 1 := fun t h => by
    have := SymplecticTransfer.norm_of_val x.v (x := (t : Fv x.v)) (k := 0) (by rw [h]; rfl)
    simpa using this
  have nmϖ : ‖(ϖ : Fv x.v)‖ = SymplecticTransfer.qv x.v ^ (-1 : ℤ) := SymplecticTransfer.norm_of_val x.v hϖ
  have h1 : ∀ i (t : (Fv x.v)ˣ), Valued.v (t : Fv x.v) = 1 → (Ξ i t : ℂ) = χ i t := fun i t ht => by
    show ((ξ i t : ℂˣ) : ℂ) * (nh x.v (rr i) t : ℂ) = _
    rw [ξ1 i t ht, normCharacter_val, nm1 t ht]; simp
  have h2 : ∀ i, (Ξ i ϖ : ℂ) = c i := fun i => by
    show ((ξ i ϖ : ℂˣ) : ℂ) * (nh x.v (rr i) ϖ : ℂ) = _
    rw [ξ2 i, normCharacter_val, nmϖ, AutomorphicRepresentationsGL.Lc.zpow_cpow (SymplecticTransfer.residueCard_pos₃ x.v)]
    have e : ((SymplecticTransfer.qv x.v : ℝ) : ℂ) = q := by simp [SymplecticTransfer.qv, hq]
    rw [e]
    show c i * q ^ rr i * q ^ (((-1 : ℤ) : ℂ) * rr i) = _
    rw [mul_assoc, ← Complex.cpow_add _ _ hq0]; simp
  refine ⟨ξ, ξc, fun i t ht => ξ1 i _ ht, fun i => ?_, fun V _ _ σ y hs hy hu => ?_⟩
  · rw [ξ2 i]
    have hi := i.2
    have e1 : rr i = ((a : ℂ) - 1) / 2 - (i.val : ℂ) := AutomorphicRepresentationsGL.Lc.rho_borel i
    have e2 : q ^ rr i * q ^ (((a : ℂ) - 1) / 2) = q ^ (a - 1 - i.val) := by
      rw [← Complex.cpow_add _ _ hq0, ← Complex.cpow_natCast]
      congr 1
      rw [e1, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    show τ (i.val + 1) / τ i.val * q ^ rr i * q ^ (((a : ℂ) - 1) / 2) = _
    rw [mul_assoc, e2]
    have e3 := congrArg (fun n : ℕ => q ^ n) (ParahoricBlocks.exponent hi)
    simp only [pow_add] at e3
    have u0 := he i.val hi.le
    have q1 : q ^ ((i.val + 1) * (a - (i.val + 1))) ≠ 0 := pow_ne_zero _ hq0
    have q2 : q ^ (i.val * (a - i.val)) ≠ 0 := pow_ne_zero _ hq0
    simp only [τ]
    field_simp
    linear_combination (e (i.val + 1)) * e3
  · have hu' : ∀ j ≤ a, e j ≠ 0 ∧ TameTaylorWilesSystems.hkR σ (TameTaylorWilesSystems.IwahoriSubgroup₃ x.v a) (TameTaylorWilesSystems.IwahoriSubgroup₃ x.v a) (TameTaylorWilesSystems.chB x.v (fun i => i.val) χ)
        (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS a j)) y = e j • y := fun j hj => ⟨he j hj, hu j hj⟩
    have hτ : ∀ j ≤ a, σ (uniformiserDiagonal₂ ϖ (nj a j)) y - τ j • y ∈ cv σ (UpperUnipotentGroup₃ x.v a) := fun j hj =>
      sub_scale (pow_ne_zero _ hq0) (eigen_sub_mem_coinvariantKernel (ρ := σ) hF hχ hϖ hj hy (hu j hj))
    refine ⟨fun hc => by_contra fun y0 => not_mem_coinvariantKernel_of_eigen (ρ := σ) hF hs hχ hϖ hy y0 (exists_ne_zero_hecke_eigenvalue_nsmul hF hχ hϖ hy hu') hc,
      fun d => ?_⟩
    exact diag_all (ρ := σ) hF hχ hϖ hy c0 (Q_single (ρ := σ) h0 hτ) Ξ h1 h2 d
end DiamondBlockOne
end WeightedShifting
end
end
section
open scoped Matrix NumberField
open IsDedekindDomain
noncomputable section
namespace WeightedShifting
namespace DiamondAction
open TameTaylorWilesSystems.IwahoriCharacters TameTaylorWilesSystems.IntegralUnitriangular₂ TameTaylorWilesSystems.DoubleCosetRepresentatives₅
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {m : ℕ}

theorem valuation_unit_zpow_eq_one {u : (TameTaylorWilesSystems.Fv v)ˣ} (hu : Valued.v (u : TameTaylorWilesSystems.Fv v) = 1) (k : ℤ) :
    Valued.v ((u ^ k : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.Fv v) = 1 := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hu, one_zpow]

theorem dia_mem_iwahori {u : (TameTaylorWilesSystems.Fv v)ˣ} (hu : Valued.v (u : TameTaylorWilesSystems.Fv v) = 1) (n : Fin m → ℤ) : TameTaylorWilesSystems.uniformiserDiagonal₂ u n ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v m := by
  rw [memIw TameTaylorWilesSystems.finIdx]
  have hd : ∀ (f : Fin m → ℤ) (i j : Fin m),
      Valued.v (Matrix.diagonal (fun i => ((u ^ f i : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.Fv v)) i j) ≤ 1 := fun f i j => by
    by_cases h : i = j
    · subst h; rw [Matrix.diagonal_apply_eq, valuation_unit_zpow_eq_one hu]
    · rw [Matrix.diagonal_apply_ne _ h, map_zero]; exact zero_le
  refine ⟨fun i j => ⟨hd n i j, hd (fun i => -n i) i j⟩, fun i j h => ?_⟩
  show Valued.v (Matrix.diagonal (fun i => ((u ^ n i : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.Fv v)) i j) < 1
  rw [Matrix.diagonal_apply_ne _ h.ne', map_zero]; exact zero_lt_one

theorem dia_zero_eq_one₂ (u : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.uniformiserDiagonal₂ u (0 : Fin m → ℤ) = 1 :=
  Units.ext (by show Matrix.diagonal _ = (1 : Matrix (Fin m) (Fin m) (TameTaylorWilesSystems.Fv v)); simp)

theorem dia_nsmul_eq_pow (u : (TameTaylorWilesSystems.Fv v)ˣ) (f : Fin m → ℤ) (k : ℕ) : TameTaylorWilesSystems.uniformiserDiagonal₂ u ((k : ℤ) • f) = TameTaylorWilesSystems.uniformiserDiagonal₂ u f ^ k := by
  induction k with
  | zero => simp [dia_zero_eq_one₂]
  | succ k ih => rw [pow_succ, ← ih, ← dia_add_eq_mul]; congr 1; push_cast; rw [add_smul, one_smul]

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem diagonal_apply_eigenvector (σ : Representation ℂ (TameTaylorWilesSystems.Gv v m) V) (y : V) (u : (TameTaylorWilesSystems.Fv v)ˣ) (c : Fin m → ℂ)
    (hd : ∀ s, σ (TameTaylorWilesSystems.diagonalPowerOnSet u {s}) y = c s • y) (n : Fin m → ℕ) :
    σ (TameTaylorWilesSystems.uniformiserDiagonal₂ u (fun i => (n i : ℤ))) y = (∏ s, c s ^ n s) • y := by
  classical
  have hp : ∀ s (k : ℕ), σ (TameTaylorWilesSystems.diagonalPowerOnSet u {s} ^ k) y = c s ^ k • y := fun s k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, map_mul, Module.End.mul_apply, hd, map_smul, ih, smul_smul, pow_succ, mul_comm]
  have key : ∀ S : Finset (Fin m), σ (TameTaylorWilesSystems.uniformiserDiagonal₂ u (fun i => if i ∈ S then (n i : ℤ) else 0)) y =
      (∏ s ∈ S, c s ^ n s) • y := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      have e : (fun i : Fin m => if i ∈ (∅ : Finset (Fin m)) then (n i : ℤ) else 0) = 0 := by funext i; simp
      rw [e, dia_zero_eq_one₂]; simp
    | insert s S hs ih =>
      have e : (fun i => if i ∈ insert s S then (n i : ℤ) else 0) = (fun i => if i ∈ S then (n i : ℤ) else 0) +
          ((n s : ℕ) : ℤ) • (fun i => if i ∈ ({s} : Finset (Fin m)) then (1 : ℤ) else 0) := by
        funext i
        by_cases h1 : i = s
        · subst h1; simp [hs]
        · simp [h1]
      rw [e, dia_add_eq_mul, dia_nsmul_eq_pow, map_mul, Module.End.mul_apply]
      change σ (TameTaylorWilesSystems.uniformiserDiagonal₂ u _) (σ (TameTaylorWilesSystems.diagonalPowerOnSet u {s} ^ n s) y) = _
      rw [hp, map_smul, ih, smul_smul, Finset.prod_insert hs, mul_comm]
  have := key Finset.univ
  simpa using this
end DiamondAction
end WeightedShifting
end
end
section
open scoped Matrix NumberField
open IsDedekindDomain
noncomputable section
namespace WeightedShifting
namespace DiamondIsotypicPart
open TameTaylorWilesSystems.IwahoriCharacters TameTaylorWilesSystems.IntegralUnitriangular₂ TameTaylorWilesSystems.DoubleCosetRepresentatives₅ DiamondAction
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {m : ℕ}

theorem mem_iwahoriPowerSubgroup_of_diag_pow {M : ℕ} {g : TameTaylorWilesSystems.Gv v m} (hg : g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v m)
    (h : ∀ i, ∃ y : TameTaylorWilesSystems.Fv v, Valued.v y = 1 ∧ Valued.v (g.val i i - y ^ M) < 1) : g ∈ NormFunctor.IwahoriPowerSubgroup (v := v) m M :=
  Subgroup.mem_inf.2 ⟨hg, Subgroup.subset_closure ⟨hg, h⟩⟩

theorem unit_shift {u : (TameTaylorWilesSystems.Fv v)ˣ} (hu : Valued.v (u : TameTaylorWilesSystems.Fv v) = 1) {M a : ℕ} {t y : TameTaylorWilesSystems.Fv v}
    (h : Valued.v (t - (u : TameTaylorWilesSystems.Fv v) ^ a * y ^ M) < 1) :
    Valued.v (((u ^ (-(a : ℤ)) : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.Fv v) * t - y ^ M) < 1 := by
  set w : TameTaylorWilesSystems.Fv v := ((u ^ (-(a : ℤ)) : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.Fv v)
  have hw : w * (u : TameTaylorWilesSystems.Fv v) ^ a = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one]
  have e : w * t - y ^ M = w * (t - (u : TameTaylorWilesSystems.Fv v) ^ a * y ^ M) := by linear_combination (y ^ M) * hw
  rw [e, map_mul, valuation_unit_zpow_eq_one hu, one_mul]; exact h

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem iso_part {M : ℕ} {u : (TameTaylorWilesSystems.Fv v)ˣ} (hu : Valued.v (u : TameTaylorWilesSystems.Fv v) = 1)
    (hgen : ∀ t : TameTaylorWilesSystems.Fv v, Valued.v t = 1 → ∃ (a : ℕ) (y' : TameTaylorWilesSystems.Fv v), Valued.v y' = 1 ∧
      Valued.v (t - (u : TameTaylorWilesSystems.Fv v) ^ a * y' ^ M) < 1)
    {c : Fin m → ℂ} {χ : Fin m → TameTaylorWilesSystems.Fv v → ℂ}
    (hχ : ∀ s (t y : TameTaylorWilesSystems.Fv v) (a : ℕ), Valued.v t = 1 → Valued.v y = 1 →
      Valued.v (t - (u : TameTaylorWilesSystems.Fv v) ^ a * y ^ M) < 1 → χ s t = c s ^ a)
    (σ : Representation ℂ (TameTaylorWilesSystems.Gv v m) V) (y : V) (hK : ∀ g ∈ NormFunctor.IwahoriPowerSubgroup (v := v) m M, σ g y = y)
    (hd : ∀ s, σ (TameTaylorWilesSystems.diagonalPowerOnSet u {s}) y = c s • y) : y ∈ TameTaylorWilesSystems.Iso σ (TameTaylorWilesSystems.IwahoriSubgroup₃ v m) (TameTaylorWilesSystems.chB v (fun i => i.val) χ) := by
  rw [mem_Iso]
  intro g hg
  have hdu := diag_unit TameTaylorWilesSystems.finIdx hg
  choose a y' hy' ha using fun j => hgen _ (hdu j)
  set d := TameTaylorWilesSystems.uniformiserDiagonal₂ u (fun i => (a i : ℤ))
  have hdg : d⁻¹ * g ∈ NormFunctor.IwahoriPowerSubgroup (v := v) m M := by
    refine mem_iwahoriPowerSubgroup_of_diag_pow (mul_mem (inv_mem (dia_mem_iwahori hu _)) hg) fun i => ⟨y' i, hy' i, ?_⟩
    have e : (d⁻¹ * g).val i i = ((u ^ (-(a i : ℤ)) : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.Fv v) * g.val i i := by
      show (Matrix.diagonal (fun i => ((u ^ (-(a i : ℤ)) : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.Fv v)) * g.val) i i = _
      rw [Matrix.diagonal_mul]
    rw [e]; exact unit_shift hu (ha i)
  have e1 : σ g y = (∏ s, c s ^ a s) • y := by
    have : g = d * (d⁻¹ * g) := by group
    rw [this, map_mul, Module.End.mul_apply, hK _ hdg]
    exact diagonal_apply_eigenvector σ y u c hd a
  rw [e1]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [TameTaylorWilesSystems.ParahoricCharacters.blockDet_eq_diag_entry]
  exact (hχ j _ _ _ (hdu j) (hy' j) (ha j)).symm
end DiamondIsotypicPart
end WeightedShifting
end
end
section
open scoped Matrix NumberField
open IsDedekindDomain
noncomputable section
namespace WeightedShifting
namespace KOneConjugation
open TameTaylorWilesSystems.IwahoriCharacters TameTaylorWilesSystems.IntegralUnitriangular₂ TameTaylorWilesSystems.DoubleCosetRepresentatives₅
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {m : ℕ}

theorem valuation_diag_mul_sub_lt_one_of_iwahori {x' k : TameTaylorWilesSystems.Gv v m} (hx : IsIntegralUnitriangular x'.val) (hk : k ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v m) (l : Fin m) :
    Valued.v ((x' * k).val l l - k.val l l) < 1 := by
  rw [Units.val_mul, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ l), hx.2.1 l, one_mul,
    add_sub_cancel_left]
  refine Valuation.map_sum_lt _ one_ne_zero fun t ht => ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase ht) with h | h
  · rw [hx.1 l t h, zero_mul, map_zero]; exact zero_lt_one
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (hx.2.2 l t)).trans_lt (((memIw TameTaylorWilesSystems.finIdx).1 hk).2 t l h)

theorem conj_level_aux {M : ℕ}
    (hKd : ∀ g ∈ NormFunctor.IwahoriPowerSubgroup (v := v) m M, ∀ i, ∃ y : TameTaylorWilesSystems.Fv v, Valued.v y = 1 ∧ Valued.v (g.val i i - y ^ M) < 1)
    {ϖ : (TameTaylorWilesSystems.Fv v)ˣ} {n : Fin m → ℤ} {x k : TameTaylorWilesSystems.Gv v m} (hx : x ∈ (IntegralUnitriangularGroup : Subgroup (TameTaylorWilesSystems.Gv v m)))
    (hk : k ∈ NormFunctor.IwahoriPowerSubgroup (v := v) m M) (hI : (TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n)⁻¹ * (x⁻¹ * k) * TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v m) :
    (TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n)⁻¹ * (x⁻¹ * k) * TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n ∈ NormFunctor.IwahoriPowerSubgroup (v := v) m M := by
  refine DiamondIsotypicPart.mem_iwahoriPowerSubgroup_of_diag_pow hI fun l => ?_
  obtain ⟨y, hy, hl⟩ := hKd k hk l
  refine ⟨y, hy, ?_⟩
  rw [conj_val, sub_self, zpow_zero, Units.val_one, one_mul]
  have h1 := valuation_diag_mul_sub_lt_one_of_iwahori (inv_mem hx).1 (Subgroup.mem_inf.1 hk).1 l
  have e : (x⁻¹ * k).val l l - y ^ M = ((x⁻¹ * k).val l l - k.val l l) + (k.val l l - y ^ M) := by ring
  rw [e]; exact Valuation.map_add_lt _ h1 hl
end KOneConjugation
end WeightedShifting
end
end
section
open scoped Matrix NumberField
open IsDedekindDomain
noncomputable section
namespace WeightedShifting
namespace DiamondHeckePart
open TameTaylorWilesSystems.IwahoriCharacters TameTaylorWilesSystems.IntegralUnitriangular₂ TameTaylorWilesSystems.DoubleCosetRepresentatives₅
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {m : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem level_part_aux {M : ℕ}
    (hKd : ∀ g ∈ NormFunctor.IwahoriPowerSubgroup (v := v) m M, ∀ i, ∃ y : TameTaylorWilesSystems.Fv v, Valued.v y = 1 ∧ Valued.v (g.val i i - y ^ M) < 1)
    {ϖ : (TameTaylorWilesSystems.Fv v)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) {j : ℕ} (hj : j ≤ m) {χ : Fin m → TameTaylorWilesSystems.Fv v → ℂ} (hχ : ∀ s, TameTaylorWilesSystems.IsTameChar v (χ s))
    (σ : Representation ℂ (TameTaylorWilesSystems.Gv v m) V) (y : V) (hy : y ∈ TameTaylorWilesSystems.Iso σ (TameTaylorWilesSystems.IwahoriSubgroup₃ v m) (TameTaylorWilesSystems.chB v (fun i => i.val) χ))
    (hK : ∀ g ∈ NormFunctor.IwahoriPowerSubgroup (v := v) m M, σ g y = y) :
    σ.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (NormFunctor.IwahoriPowerSubgroup (v := v) m M) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j))) y =
      TameTaylorWilesSystems.hkR σ (TameTaylorWilesSystems.IwahoriSubgroup₃ v m) (TameTaylorWilesSystems.IwahoriSubgroup₃ v m) (TameTaylorWilesSystems.chB v (fun i => i.val) χ) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j)) y := by
  classical
  have hF := TameTaylorWilesSystems.finIdx
  obtain ⟨X, hX, hN, -⟩ := TameTaylorWilesSystems.ParahoricBlocks.reps_first hF hϖ hj
  have hX' : Reps (TameTaylorWilesSystems.IwahoriSubgroup₃ v m) (TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ (TameTaylorWilesSystems.ParahoricBlocks.nj m j)) X := hX
  have hR : TameTaylorWilesSystems.hkR σ (TameTaylorWilesSystems.IwahoriSubgroup₃ v m) (TameTaylorWilesSystems.IwahoriSubgroup₃ v m) (TameTaylorWilesSystems.chB v (fun i => i.val) χ) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j)) y =
      ∑ x ∈ X, σ (x * TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ (TameTaylorWilesSystems.ParahoricBlocks.nj m j)) y := by
    rw [show TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j) = TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ (TameTaylorWilesSystems.ParahoricBlocks.nj m j) from rfl,
      heckeOp_eq_sum_reps σ (TameTaylorWilesSystems.ParahoricBlocks.chI hF hχ) (TameTaylorWilesSystems.ParahoricBlocks.chT hF hχ ϖ _) hX' hy]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [show TameTaylorWilesSystems.ParahoricBlocks.ps v χ x⁻¹ = 1 from blockChar_eq_one_of_unitriangular hχ (inv_mem (hN x hx)).1, one_smul]
  rw [hR, show TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j) = TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ (TameTaylorWilesSystems.ParahoricBlocks.nj m j) from rfl]
  set δ := TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ (TameTaylorWilesSystems.ParahoricBlocks.nj m j) with hδ
  set H := NormFunctor.IwahoriPowerSubgroup (v := v) m M with hH
  have hKI : ∀ g ∈ H, g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v m := fun g hg => (Subgroup.mem_inf.1 hg).1
  let f : TameTaylorWilesSystems.Gv v m → TameTaylorWilesSystems.Gv v m ⧸ H := fun x => ((x * δ : TameTaylorWilesSystems.Gv v m) : TameTaylorWilesSystems.Gv v m ⧸ H)
  have hXK : ∀ x ∈ X, x ∈ H := fun x hx =>
    DiamondIsotypicPart.mem_iwahoriPowerSubgroup_of_diag_pow (hX.1 x hx) fun i => ⟨1, by simp, by rw [(hN x hx).1.2.1 i]; simp⟩
  have finj : ∀ x ∈ X, ∀ x' ∈ X, f x = f x' → x = x' := fun x hx x' hx' e => by
    have e' := QuotientGroup.eq.1 e
    have h1 : δ⁻¹ * (x⁻¹ * x') * δ ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v m := by
      have := hKI _ e'; simpa [mul_assoc] using this
    obtain ⟨z, -, hz⟩ := hX.2 x' (hX.1 x' hx')
    exact (hz x ⟨hx, h1⟩).trans (hz x' ⟨hx', by simp⟩).symm
  have horb : MulAction.orbit H (δ : TameTaylorWilesSystems.Gv v m ⧸ H) = ↑(X.image f) := by
    ext h; constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨x, ⟨hxX, hx⟩, -⟩ := hX.2 k (hKI _ k.2)
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hxX, ?_⟩)
      change ((x * δ : TameTaylorWilesSystems.Gv v m) : TameTaylorWilesSystems.Gv v m ⧸ H) = (((k : TameTaylorWilesSystems.Gv v m) * δ : TameTaylorWilesSystems.Gv v m) : TameTaylorWilesSystems.Gv v m ⧸ H)
      rw [QuotientGroup.eq]
      have e : (x * δ)⁻¹ * ((k : TameTaylorWilesSystems.Gv v m) * δ) = δ⁻¹ * (x⁻¹ * k) * δ := by group
      rw [e]
      exact KOneConjugation.conj_level_aux hKd (hN x hxX) k.2 hx
    · intro hm
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hm)
      exact ⟨⟨x, hXK x hx⟩, rfl⟩
  rw [ArithmeticGroupCohomology.dbl, horb, finsum_mem_coe_finset, map_sum, LinearMap.sum_apply, Finset.sum_image finj]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [MonoidHom.id_apply, Representation.asAlgebraHom_single_one]
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H (x * δ)
  show σ (Quotient.out ((x * δ : TameTaylorWilesSystems.Gv v m) : TameTaylorWilesSystems.Gv v m ⧸ H)) y = _
  rw [hk, map_mul, Module.End.mul_apply, hK _ k.2]
end DiamondHeckePart
end WeightedShifting
end
end
section
open scoped Matrix NumberField
open IsDedekindDomain
noncomputable section
namespace WeightedShifting
namespace KOneDiagonal
open TameTaylorWilesSystems.IwahoriCharacters TameTaylorWilesSystems.IntegralUnitriangular₂ TameTaylorWilesSystems.DoubleCosetRepresentatives₅
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {m : ℕ}

theorem diag_mul {g h : TameTaylorWilesSystems.Gv v m} (hg : g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v m) (hh : h ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v m) (l : Fin m) :
    Valued.v ((g * h).val l l - g.val l l * h.val l l) < 1 := by
  have hg' := (memIw TameTaylorWilesSystems.finIdx).1 hg
  have hh' := (memIw TameTaylorWilesSystems.finIdx).1 hh
  rw [Units.val_mul, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ l), add_sub_cancel_left]
  refine Valuation.map_sum_lt _ one_ne_zero fun t ht => ?_
  rw [map_mul]
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase ht) with h | h
  · exact (mul_le_of_le_one_right' (hh'.1 t l).1).trans_lt (hg'.2 l t h)
  · exact (mul_le_of_le_one_left' (hg'.1 l t).1).trans_lt (hh'.2 t l h)

def PP (M : ℕ) (g : TameTaylorWilesSystems.Gv v m) : Prop :=
  g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v m ∧ ∀ i, ∃ y : TameTaylorWilesSystems.Fv v, Valued.v y = 1 ∧ Valued.v (g.val i i - y ^ M) < 1

theorem powerCondition_one (M : ℕ) : PP (v := v) (m := m) M 1 :=
  ⟨one_mem _, fun i => ⟨1, by simp, by simp⟩⟩

theorem powerCondition_mul {M : ℕ} {g h : TameTaylorWilesSystems.Gv v m} (hg : PP M g) (hh : PP M h) : PP M (g * h) := by
  refine ⟨mul_mem hg.1 hh.1, fun i => ?_⟩
  obtain ⟨y, hy, hgi⟩ := hg.2 i
  obtain ⟨y', hy', hhi⟩ := hh.2 i
  refine ⟨y * y', by rw [map_mul, hy, hy', one_mul], ?_⟩
  have h1 := diag_mul hg.1 hh.1 i
  have hv : Valued.v (h.val i i) ≤ 1 := (((memIw TameTaylorWilesSystems.finIdx).1 hh.1).1 i i).1
  have e : (g * h).val i i - (y * y') ^ M = ((g * h).val i i - g.val i i * h.val i i) +
      ((g.val i i - y ^ M) * h.val i i + y ^ M * (h.val i i - y' ^ M)) := by ring
  rw [e]
  refine Valuation.map_add_lt _ h1 (Valuation.map_add_lt _ ?_ ?_)
  · rw [map_mul]; exact (mul_le_of_le_one_right' hv).trans_lt hgi
  · rw [map_mul, map_pow, hy, one_pow, one_mul]; exact hhi

theorem powerCondition_inv {M : ℕ} {g : TameTaylorWilesSystems.Gv v m} (hg : PP M g) : PP M g⁻¹ := by
  refine ⟨inv_mem hg.1, fun i => ?_⟩
  obtain ⟨y, hy, hgi⟩ := hg.2 i
  have hy0 : y ≠ 0 := fun h => by rw [h, map_zero] at hy; exact zero_ne_one hy
  refine ⟨y⁻¹, by rw [map_inv₀, hy, inv_one], ?_⟩
  have h1 := diag_mul (inv_mem hg.1) hg.1 i
  rw [inv_mul_cancel, Units.val_one, Matrix.one_apply_eq] at h1
  have ha : Valued.v ((g⁻¹).val i i) ≤ 1 := (((memIw TameTaylorWilesSystems.finIdx).1 hg.1).1 i i).2
  set a := (g⁻¹).val i i
  set b := g.val i i
  have e0 : y ^ M * (y⁻¹) ^ M = 1 := by rw [← mul_pow, mul_inv_cancel₀ hy0, one_pow]
  have e : a - y⁻¹ ^ M = y⁻¹ ^ M * (a * (y ^ M - b) - (1 - a * b)) := by linear_combination (-a) * e0
  rw [e, map_mul, map_pow, map_inv₀, hy, inv_one, one_pow, one_mul]
  refine Valuation.map_sub_lt _ ?_ h1
  rw [map_mul, show y ^ M - b = -(b - y ^ M) by ring, Valuation.map_neg]
  exact (mul_le_of_le_one_left' ha).trans_lt hgi

theorem kOneDiagonalPowers_holds : DiamondCharacterStatements.KOneDiagonalPowers := by
  intro x m M g hg
  have hc := (Subgroup.mem_inf.1 hg).2
  exact (Subgroup.closure_induction (p := fun z _ => PP M z) (fun z hz => hz) (powerCondition_one M)
    (fun z w _ _ hz hw => powerCondition_mul hz hw) (fun z _ hz => powerCondition_inv hz) hc).2
end KOneDiagonal
end WeightedShifting
end
end
section
open scoped NumberField
open IsDedekindDomain
noncomputable section
namespace WeightedShifting
namespace ResiduePowers
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}

theorem localResidue_mul {a b : TameTaylorWilesSystems.Fv v} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) :
    TameTaylorWilesSystems.ParahoricBlocks.rs (a * b) = TameTaylorWilesSystems.ParahoricBlocks.rs a * TameTaylorWilesSystems.ParahoricBlocks.rs b := by
  have e := TameTaylorWilesSystems.ParahoricBlocks.residueMap_coe_integers₂ (v := v) (⟨a, ha⟩ * ⟨b, hb⟩)
  rw [map_mul, ← TameTaylorWilesSystems.ParahoricBlocks.residueMap_coe_integers₂, ← TameTaylorWilesSystems.ParahoricBlocks.residueMap_coe_integers₂] at e
  exact e

theorem localResidue_one : TameTaylorWilesSystems.ParahoricBlocks.rs (1 : TameTaylorWilesSystems.Fv v) = 1 := by
  have e := TameTaylorWilesSystems.ParahoricBlocks.residueMap_coe_integers₂ (v := v) 1
  rw [map_one] at e; exact e

theorem localResidue_pow {a : TameTaylorWilesSystems.Fv v} (ha : Valued.v a ≤ 1) (n : ℕ) : TameTaylorWilesSystems.ParahoricBlocks.rs (a ^ n) = TameTaylorWilesSystems.ParahoricBlocks.rs a ^ n := by
  induction n with
  | zero => simp [localResidue_one]
  | succ n ih => rw [pow_succ, localResidue_mul (by rw [map_pow]; exact pow_le_one' ha n) ha, ih, pow_succ]

theorem localResidue_ne_zero_of_valuation_eq_one {t : TameTaylorWilesSystems.Fv v} (ht : Valued.v t = 1) : TameTaylorWilesSystems.ParahoricBlocks.rs t ≠ 0 := fun h => by
  have e := TameTaylorWilesSystems.ParahoricBlocks.residueMap_coe_integers₂ (v := v) 0
  rw [map_zero] at e
  have := (TameTaylorWilesSystems.ParahoricBlocks.residueMap_eq_iff_valuation_sub_lt_one (v := v) ht.le (by simp)).1 (h.trans e.symm)
  rw [ZeroMemClass.coe_zero, sub_zero, ht] at this; exact lt_irrefl _ this

theorem rs_eq_pow_mul_pow_of_valuation_lt_one {u t y : TameTaylorWilesSystems.Fv v} (hu : Valued.v u = 1) (hy : Valued.v y = 1) (ht : Valued.v t = 1) {M a : ℕ}
    (h : Valued.v (t - u ^ a * y ^ M) < 1) : TameTaylorWilesSystems.ParahoricBlocks.rs t = TameTaylorWilesSystems.ParahoricBlocks.rs u ^ a * TameTaylorWilesSystems.ParahoricBlocks.rs y ^ M := by
  have h1 : Valued.v (u ^ a) ≤ 1 := by rw [map_pow, hu, one_pow]
  have h2 : Valued.v (y ^ M) ≤ 1 := by rw [map_pow, hy, one_pow]
  rw [(TameTaylorWilesSystems.ParahoricBlocks.residueMap_eq_iff_valuation_sub_lt_one ht.le (by rw [map_mul]; exact mul_le_one' h1 h2)).2 h, localResidue_mul h1 h2, localResidue_pow hu.le, localResidue_pow hy.le]
end ResiduePowers
end WeightedShifting
end
end
section
open scoped NumberField
open IsDedekindDomain
noncomputable section
namespace WeightedShifting
namespace ResidueCharacterExistence
open ResiduePowers
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}

set_option maxHeartbeats 1000000 in
theorem chr_exists {M : ℕ} {ϖ u : (TameTaylorWilesSystems.Fv v)ˣ} (hT : NormFunctor.TaylorWilesLocalData₂ (v := v) M ϖ u) {c : ℂ} (hc : c ^ M = 1) :
    ∃ χ : TameTaylorWilesSystems.Fv v → ℂ, TameTaylorWilesSystems.IsTameChar v χ ∧ χ u = c ∧ ∀ (t y : TameTaylorWilesSystems.Fv v) (a : ℕ), Valued.v t = 1 → Valued.v y = 1 →
      Valued.v (t - (u : TameTaylorWilesSystems.Fv v) ^ a * y ^ M) < 1 → χ t = c ^ a := by
  classical
  have hcard : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = Ideal.absNorm v.asIdeal :=
    AutomorphyLiftingStatement.card_res v
  have hq0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  haveI : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := Nat.finite_of_card_ne_zero (hcard ▸ hq0)
  haveI : IsCyclic (IsLocalRing.ResidueField (v.adicCompletionIntegers K))ˣ :=
    isCyclic_of_subgroup_isDomain (Units.coeHom _) (fun a b h => Units.ext h)
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (IsLocalRing.ResidueField (v.adicCompletionIntegers K))ˣ)
  set n := orderOf (g : IsLocalRing.ResidueField (v.adicCompletionIntegers K)) with hn
  have hnq : n = Ideal.absNorm v.asIdeal - 1 := by
    rw [hn, orderOf_units, orderOf_eq_card_of_forall_mem_powers hg, Nat.card_units, hcard]
  have hMn : M ∣ n := hnq ▸ hT.dvd
  have hex : ∀ r : IsLocalRing.ResidueField (v.adicCompletionIntegers K), r ≠ 0 → ∃ e : ℕ, (g : _) ^ e = r :=
    fun r h => by
      obtain ⟨e, he⟩ := (Submonoid.mem_powers_iff _ _).1 (hg (Units.mk0 r h))
      exact ⟨e, by rw [← Units.val_pow_eq_pow_val, he, Units.val_mk0]⟩
  let Lg : IsLocalRing.ResidueField (v.adicCompletionIntegers K) → ℕ := fun r =>
    if h : r ≠ 0 then Classical.choose (hex r h) else 0
  have hLg : ∀ r, r ≠ 0 → (g : IsLocalRing.ResidueField (v.adicCompletionIntegers K)) ^ Lg r = r := fun r h => by
    simp only [Lg, dif_pos h]; exact Classical.choose_spec (hex r h)
  obtain ⟨g0, hg0e⟩ := IsLocalRing.residue_surjective (g : IsLocalRing.ResidueField (v.adicCompletionIntegers K))
  have hv0 : Valued.v (g0 : TameTaylorWilesSystems.Fv v) = 1 := by
    refine le_antisymm g0.2 (not_lt.1 fun h => g.ne_zero ?_)
    rw [← hg0e]; exact (AutomorphyLiftingStatement.nonunit_iff v g0).2 h
  obtain ⟨a0, y0, hy0, h0⟩ := hT.gen _ hv0
  set ω := c ^ a0 with hω
  have hcn : c ^ n = 1 := by obtain ⟨k, hk⟩ := hMn; rw [hk, pow_mul, hc, one_pow]
  have hωn : ω ^ n = 1 := by rw [hω, ← pow_mul, mul_comm, pow_mul, hcn, one_pow]
  have hz : ∀ k : ℕ, (ω ^ k) ^ M = 1 := fun k => by
    have e : ((c ^ a0) ^ k) ^ M = (c ^ M) ^ (a0 * k) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    rw [hω, e, hc, one_pow]
  have modC : ∀ (z : ℂ) (d p r : ℕ), z ^ d = 1 → p ≡ r [MOD d] → z ^ p = z ^ r := fun z d p r hd h => by
    have h' := Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one hd) h
    unfold Nat.ModEq at h'
    rw [← pow_mod_orderOf z p, h', pow_mod_orderOf]
  have modG : ∀ p r : ℕ, (g : IsLocalRing.ResidueField (v.adicCompletionIntegers K)) ^ p = (g : _) ^ r →
      p ≡ r [MOD n] := fun p r h => by
    rw [hn, orderOf_units]
    exact pow_eq_pow_iff_modEq.1 (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]; exact h))
  have W : ∀ p r : ℕ, (g : IsLocalRing.ResidueField (v.adicCompletionIntegers K)) ^ p = (g : _) ^ r → ω ^ p = ω ^ r :=
    fun p r h => modC ω n p r hωn (modG p r h)
  have hu := hT.unit
  have hωu : ω ^ Lg (TameTaylorWilesSystems.ParahoricBlocks.rs (u : TameTaylorWilesSystems.Fv v)) = c := by
    have e1 : TameTaylorWilesSystems.ParahoricBlocks.rs (g0 : TameTaylorWilesSystems.Fv v) = (g : _) := by rw [TameTaylorWilesSystems.ParahoricBlocks.residueMap_coe_integers₂, hg0e]
    have e2 := rs_eq_pow_mul_pow_of_valuation_lt_one hu hy0 hv0 h0
    have e3 : (g : IsLocalRing.ResidueField (v.adicCompletionIntegers K)) ^ 1 =
        (g : _) ^ (Lg (TameTaylorWilesSystems.ParahoricBlocks.rs (u : TameTaylorWilesSystems.Fv v)) * a0 + Lg (TameTaylorWilesSystems.ParahoricBlocks.rs y0) * M) := by
      rw [pow_one, pow_add, pow_mul, pow_mul, hLg _ (localResidue_ne_zero_of_valuation_eq_one hu), hLg _ (localResidue_ne_zero_of_valuation_eq_one hy0), ← e2, e1]
    have e4 := Nat.ModEq.of_dvd hMn (modG _ _ e3)
    have e5 : Lg (TameTaylorWilesSystems.ParahoricBlocks.rs (u : TameTaylorWilesSystems.Fv v)) * a0 ≡ 1 [MOD M] := by
      have := Nat.add_mul_mod_self_right (Lg (TameTaylorWilesSystems.ParahoricBlocks.rs (u : TameTaylorWilesSystems.Fv v)) * a0) (Lg (TameTaylorWilesSystems.ParahoricBlocks.rs y0)) M
      unfold Nat.ModEq at e4 ⊢; rw [← this]; exact e4.symm
    rw [hω, ← pow_mul, mul_comm]
    conv_rhs => rw [← pow_one c]
    exact modC c M _ _ hc e5
  let χ : TameTaylorWilesSystems.Fv v → ℂ := fun t => if Valued.v t = 1 then ω ^ Lg (TameTaylorWilesSystems.ParahoricBlocks.rs t) else 0
  have hP : ∀ (t y : TameTaylorWilesSystems.Fv v) (a : ℕ), Valued.v t = 1 → Valued.v y = 1 →
      Valued.v (t - (u : TameTaylorWilesSystems.Fv v) ^ a * y ^ M) < 1 → χ t = c ^ a := fun t y a ht hy h => by
    simp only [χ, if_pos ht]
    have e2 := rs_eq_pow_mul_pow_of_valuation_lt_one hu hy ht h
    have e3 : (g : IsLocalRing.ResidueField (v.adicCompletionIntegers K)) ^ Lg (TameTaylorWilesSystems.ParahoricBlocks.rs t) =
        (g : _) ^ (Lg (TameTaylorWilesSystems.ParahoricBlocks.rs (u : TameTaylorWilesSystems.Fv v)) * a + Lg (TameTaylorWilesSystems.ParahoricBlocks.rs y) * M) := by
      rw [pow_add, pow_mul, pow_mul, hLg _ (localResidue_ne_zero_of_valuation_eq_one hu), hLg _ (localResidue_ne_zero_of_valuation_eq_one hy), hLg _ (localResidue_ne_zero_of_valuation_eq_one ht), e2]
    rw [W _ _ e3, pow_add, pow_mul, pow_mul, hωu, hz, mul_one]
  refine ⟨χ, ⟨?_, fun x y hx hy => ?_, fun x hx => ?_⟩, (hP u 1 1 hu (by simp) (by simp)).trans (pow_one c), hP⟩
  · exact (hP 1 1 0 (by simp) (by simp) (by simp)).trans (pow_zero c)
  · have hxy : Valued.v (x * y) = 1 := by rw [map_mul, hx, hy, one_mul]
    simp only [χ, if_pos hxy, if_pos hx, if_pos hy]
    rw [← pow_add]
    refine W _ _ ?_
    rw [pow_add, hLg _ (localResidue_ne_zero_of_valuation_eq_one hxy), hLg _ (localResidue_ne_zero_of_valuation_eq_one hx), hLg _ (localResidue_ne_zero_of_valuation_eq_one hy)]
    exact localResidue_mul hx.le hy.le
  · have hv : Valued.v x = 1 := by
      have := Valuation.map_one_add_of_lt (v := Valued.v) hx
      simpa using this
    exact (hP x 1 0 hv (by simp) (by simpa using hx)).trans (pow_zero c)

theorem diaChr : DiamondCharacterStatements.ExistsResidueCharacter := fun _ _ _ _ _ _ hT hc => chr_exists hT hc
end ResidueCharacterExistence
end WeightedShifting
end
end
section
namespace WeightedShifting

theorem diamondTameCharacters_holds : DiamondTameCharacters := by
  intro x m M ϖ u c hM hT hc
  choose χ hχt hχu hχP using fun s => ResidueCharacterExistence.diaChr x M ϖ u (c s) hM hT (hc s)
  refine ⟨χ, fun s => ⟨hχt s, hχu s⟩, fun V _ _ σ y hK hd => ?_⟩
  have hy := DiamondIsotypicPart.iso_part hT.unit hT.gen hχP σ y hK hd
  exact ⟨hy, fun j hj => DiamondHeckePart.level_part_aux (KOneDiagonal.kOneDiagonalPowers_holds x m M) hT.unif hj hχt σ y hy hK⟩

theorem blkOne_holds : BlkOne := DiamondBlockOne.blk_one
end WeightedShifting
end
section
open Matrix
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SiegelRadicalBlocks
open ArithmeticGroupCohomology (Level dbl)
theorem kill {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ H V) (K : Subgroup H)
    {y : V} (hy : ∀ g ∈ K, π g y = y) {x : MonoidAlgebra ℂ H} (hx : x ∈ (Level.triv ℂ K).ideal) :
    π.asAlgebraHom x y = 0 := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, rfl⟩ := hz
    simp [Level.triv, Representation.asAlgebraHom_single, hy k.1 k.2]
    change y - (1 : ℂ) • y = 0
    simp
  | zero => simp
  | add a b _ _ ha hb => simp [map_add, ha, hb]
  | smul c a _ ha =>
    rw [smul_eq_mul, map_mul, Module.End.mul_apply, ha, map_zero]
theorem blocks {A : Type} [CommRing A] {a b : ℕ} (p : AutomorphicCohomology.parJ A (a + b) a →* GL (Fin a) A × GL (Fin b) A)
    (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b p) (g : AutomorphicCohomology.parJ A (a + b) a) :
    Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm g.1.val =
      Matrix.fromBlocks (p g).1.val (Matrix.toBlocks₁₂ (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm g.1.val)) 0 (p g).2.val := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [(hp g).1 i j]
  · simp [Matrix.toBlocks₁₂]
  · have := g.2.1 (i := Fin.natAdd a i) (j := Fin.castAdd b j) (by have := j.2; simp [show ¬ a ≤ (j : ℕ) by omega])
    simpa using this
  · simp [(hp g).2 i j]
theorem rad {A : Type} [CommRing A] {a b : ℕ} (p : AutomorphicCohomology.parJ A (a + b) a →* GL (Fin a) A × GL (Fin b) A)
    (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b p) (g : AutomorphicCohomology.parJ A (a + b) a) (i j : Fin (a + b)) (hij : ¬ (i.val < a ∧ a ≤ j.val)) :
    (g.1 * (AutomorphicCohomology.blockDiagonalGL a b (p g))⁻¹).val i j = (1 : Matrix (Fin (a + b)) (Fin (a + b)) A) i j := by
  set B := Matrix.toBlocks₁₂ (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm g.1.val)
  have e1 : g.1.val = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (p g).1.val B 0 (p g).2.val) := by
    rw [← blocks p hp g]; simp
  have e2 : ((AutomorphicCohomology.blockDiagonalGL a b (p g))⁻¹).val = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks ((p g).1⁻¹).val 0 0 ((p g).2⁻¹).val) := by
    rw [← map_inv]; rfl
  have e3 : (g.1 * (AutomorphicCohomology.blockDiagonalGL a b (p g))⁻¹).val = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks 1 (B * ((p g).2⁻¹).val) 0 1) := by
    rw [Units.val_mul, e1, e2, ← Matrix.coe_reindexAlgEquiv ℤ A, ← map_mul,
      Matrix.fromBlocks_multiply]
    simp
  rw [e3]
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j => simp [Matrix.one_apply]
    | right j => exact absurd ⟨i.2, by simp⟩ hij
  | right i => induction j using Fin.addCases with
    | left j => simp [Matrix.one_apply, Fin.ext_iff]; omega
    | right j => simp [Matrix.one_apply]
end SiegelRadicalBlocks
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer.LB (cv)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SiegelJacquetStatements
def EigenvectorNotInJacquetKernel : Prop := LocSatQ → LocSatQ2 → ∀ [IwahoriModel.Rank] (x : Pt) (M : ℕ) (ϖ u : (Fv x.k x.v)ˣ)
  (K U : Subgroup (GLv (Fin (2 * IwahoriModel.Rank.r)) x.v)) (ρ : Rp (GLv (Fin (2 * IwahoriModel.Rank.r)) x.v)) (y : ρ.Y)
  (cδ cU : Fin IwahoriModel.Rank.r → ℂ) (cB : Fin (IwahoriModel.Rank.r + 1) → ℂ), SymplecticTransfer.Smooth ρ.π → TameTaylorWilesSystems.Unif ϖ →
  (∀ g, g ∈ K ↔ InParQ x.v IwahoriModel.Rank.r M (reFin g)) → (∀ g, g ∈ U ↔ InRad IwahoriModel.Rank.r g) →
  IsParahoricEigenvector x.v K ϖ u ρ y cδ cU cB → (∀ s, cU s ≠ 0) → y ∉ cv ρ.π U
def JacquetKernelCongruences : Prop := LocSatQ → LocSatQ2 → ∀ [IwahoriModel.Rank] (x : Pt) (M : ℕ) (ϖ u : (Fv x.k x.v)ˣ)
  (K U : Subgroup (GLv (Fin (2 * IwahoriModel.Rank.r)) x.v)) (ρ : Rp (GLv (Fin (2 * IwahoriModel.Rank.r)) x.v)) (y : ρ.Y)
  (cδ cU : Fin IwahoriModel.Rank.r → ℂ) (cB : Fin (IwahoriModel.Rank.r + 1) → ℂ), TameTaylorWilesSystems.Unif ϖ →
  (∀ g, g ∈ K ↔ InParQ x.v IwahoriModel.Rank.r M (reFin g)) → (∀ g, g ∈ U ↔ InRad IwahoriModel.Rank.r g) →
  IsParahoricEigenvector x.v K ϖ u ρ y cδ cU cB →
    (∀ s : Fin IwahoriModel.Rank.r, cU s • y - ((Ideal.absNorm x.v.asIdeal : ℂ) ^ (((s : ℕ) + 1) * IwahoriModel.Rank.r)) •
      ρ.π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ firstDiagonalBlock (NormFunctor.IwahoriPowerSubgroup (v := x.v) IwahoriModel.Rank.r M) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS IwahoriModel.Rank.r ((s : ℕ) + 1)))) y ∈ cv ρ.π U) ∧
    ∀ k : Fin (IwahoriModel.Rank.r + 1), cB k • y - ((Ideal.absNorm x.v.asIdeal : ℂ) ^ ((k : ℕ) * IwahoriModel.Rank.r)) •
      ρ.π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ secondDiagonalBlock (SymplecticTransfer.IntegralGLSubgroup x.v (Fin IwahoriModel.Rank.r)) (UnitaryTraceFormula.tk x.v IwahoriModel.Rank.r k)⁻¹) y ∈ cv ρ.π U
theorem jacquet_of_notInKernel_of_congruences (h1 : EigenvectorNotInJacquetKernel) (h2 : JacquetKernelCongruences) : SiegelJacquetEigenvector := by
  intro a b _ x M ϖ u K U ρ y cδ cU cB hs hϖ hK hU he hc
  exact ⟨h1 a b x M ϖ u K U ρ y cδ cU cB hs hϖ hK hU he hc, h2 a b x M ϖ u K U ρ y cδ cU cB hϖ hK hU he⟩
end SiegelJacquetStatements
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer.LB (cv action_sub_mem_coinvariantsKer)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace BlockGroupAlgebraMap
theorem mapAlg {H G V : Type} [Group H] [Group G] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
    (f : H →* G) (z : MonoidAlgebra ℂ H) :
    π.asAlgebraHom (MonoidAlgebra.mapDomain f z) = Representation.asAlgebraHom (π.comp f : Representation ℂ H V) z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, ha, hb]
  | single g c => simp [MonoidAlgebra.mapDomain_single, Representation.asAlgebraHom_single]
theorem blockDiag_mem_parahoric {F : Type} [Field F] [NumberField F] {w : Pl F} {m M : ℕ} {K : Subgroup (GL (Fin (m + m)) (Fv F w))}
    (hK : ∀ g, g ∈ K ↔ InParQ w m M g) {x y : GL (Fin m) (Fv F w)} (hx : x ∈ NormFunctor.IwahoriPowerSubgroup (v := w) m M)
    (hy : y ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) : AutomorphicCohomology.blockDiagonalGL m m (x, y) ∈ K := by
  have e : AutomorphicCohomology.blockDiagonalGL m m (x, y) = UnitaryTraceFormula.UltrametricIntegralMatrices.gB x y 0 := Units.ext (by rw [AutomorphicCohomology.BlockMatrixDecomposition.blockDiagonalGL_val]; rfl)
  rw [e]; exact SiegelDiagonalElement.inK hK hx hy (fun i j => by simp)
theorem lvo [Rank] {F : Type} [Field F] [NumberField F] {w : Pl F}
    (U : Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (hU : ∀ g, g ∈ U ↔ InRad Rank.r g)
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin (2 * Rank.r)) (Fv F w)) V)
    (p : AutomorphicCohomology.parJ (Fv F w) (Rank.r + Rank.r) Rank.r →* GL (Fin Rank.r) (Fv F w) × GL (Fin Rank.r) (Fv F w))
    (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection Rank.r Rank.r p) (y : V) (o : MonoidAlgebra ℂ (AutomorphicCohomology.parJ (Fv F w) (Rank.r + Rank.r) Rank.r)) :
    π.asAlgebraHom (MonoidAlgebra.mapDomain (reFin.symm.toMonoidHom.comp (AutomorphicCohomology.parJ (Fv F w) (Rank.r + Rank.r) Rank.r).subtype) o) y -
      π.asAlgebraHom (MonoidAlgebra.mapDomain (reFin.symm.toMonoidHom.comp ((AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r).comp p)) o) y ∈ cv π U := by
  induction o using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
    convert add_mem ha hb using 1; abel
  | single g c =>
    simp only [MonoidAlgebra.mapDomain_single, Representation.asAlgebraHom_single, LinearMap.smul_apply, MonoidHom.comp_apply,
      ← smul_sub]
    refine Submodule.smul_mem _ c ?_
    have hn : reFin.symm (g.1 * (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r (p g))⁻¹) ∈ U := by
      rw [hU]; intro i j hij
      rw [ReindexTransfer.reFin_symm_val, SiegelRadicalBlocks.rad p hp g _ _ (by simpa using hij)]
      simp [Matrix.one_apply, Fin.ext_iff]
    have key := action_sub_mem_coinvariantsKer (π := π) hn (π (reFin.symm (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r (p g))) y)
    rw [← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel_right] at key
    simpa using key
end BlockGroupAlgebraMap
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer.LB (cv action_sub_mem_coinvariantsKer)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace SiegelJacquetCongruences
theorem subEq [Rank] {F : Type} [Field F] [NumberField F] {w : Pl F} :
    (AutomorphicCohomology.parJ (Fv F w) (2 * Rank.r) Rank.r).subtype.comp (ReindexTransfer.rho (Fv F w)) =
      reFin.symm.toMonoidHom.comp (AutomorphicCohomology.parJ (Fv F w) (Rank.r + Rank.r) Rank.r).subtype := MonoidHom.ext fun _ => rfl
theorem mapDomain_sub_smul {H G : Type} [Group H] [Group G] (f : H →* G) (a b : MonoidAlgebra ℂ H) (c : ℂ) :
    MonoidAlgebra.mapDomain f (a - c • b) = MonoidAlgebra.mapDomain f a - c • MonoidAlgebra.mapDomain f b := by
  have := map_sub (MonoidAlgebra.mapDomainAlgHom ℂ ℂ f) a (c • b)
  rw [map_smul] at this
  exact this
theorem smul_sub_leftBlock_doubleCoset_mem_jacquetKernel (hL : LocSatQ) [Rank] (x : Pt) (M : ℕ) (ϖ u : (Fv x.k x.v)ˣ)
    (K U : Subgroup (GLv (Fin (2 * Rank.r)) x.v)) (ρ : Rp (GLv (Fin (2 * Rank.r)) x.v)) (y : ρ.Y)
    (cδ cU : Fin Rank.r → ℂ) (cB : Fin (Rank.r + 1) → ℂ) (hϖ : TameTaylorWilesSystems.Unif ϖ)
    (hK : ∀ g, g ∈ K ↔ InParQ x.v Rank.r M (reFin g)) (hU : ∀ g, g ∈ U ↔ InRad Rank.r g)
    (he : IsParahoricEigenvector x.v K ϖ u ρ y cδ cU cB) (s : Fin Rank.r) :
    cU s • y - ((Ideal.absNorm x.v.asIdeal : ℂ) ^ (((s : ℕ) + 1) * Rank.r)) •
      ρ.π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ firstDiagonalBlock (NormFunctor.IwahoriPowerSubgroup (v := x.v) Rank.r M) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS Rank.r ((s : ℕ) + 1)))) y ∈ cv ρ.π U := by
  obtain ⟨p, hp⟩ := AutomorphicCohomology.RationalParabolicEmbedding.lvProj (Fv x.k x.v) Rank.r Rank.r
  have hk : (s : ℕ) + 1 ≤ Rank.r := s.2
  obtain ⟨⟨o, h1, h2⟩, -⟩ := hL x.k x.v ℂ Rank.r M ((s : ℕ) + 1) (ReindexTransfer.kp K) p ϖ (ReindexTransfer.mem_transportedLevel_iff_parahoric K hK) hp hϖ hk
  have k1 := SiegelRadicalBlocks.kill ρ.π K he.fix (ReindexTransfer.transfer ℂ K _ o h1)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, he.up s, ← ResidueCardinalityCongruence.mapDomain_comp_monoidHom_eq, subEq] at k1
  have hf : ∀ k ∈ (NormFunctor.IwahoriPowerSubgroup (v := x.v) Rank.r M).prod (SymplecticTransfer.IntegralGLSubgroup x.v (Fin Rank.r)),
      (reFin.symm.toMonoidHom.comp (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r)) k ∈ K := fun k hk =>
    BlockGroupAlgebraMap.blockDiag_mem_parahoric (ReindexTransfer.mem_transportedLevel_iff_parahoric K hK) hk.1 hk.2
  have k2 := SiegelRadicalBlocks.kill ρ.π K he.fix (ResidueCardinalityCongruence.mapDomain_mem_triv_ideal _ _ K hf h2)
  rw [mapDomain_sub_smul, ResidueCardinalityCongruence.map_dbl, ResidueCardinalityCongruence.map_dbl, ← ResidueCardinalityCongruence.mapDomain_comp_monoidHom_eq, map_sub,
    map_smul, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero] at k2
  rw [k1, ← show ArithmeticGroupCohomology.dbl ℂ ((reFin.symm.toMonoidHom.comp (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r)).comp ((MonoidHom.inl _ _).comp (MonoidHom.id _)))
      (NormFunctor.IwahoriPowerSubgroup (v := x.v) Rank.r M) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS Rank.r ((s : ℕ) + 1))) =
      ArithmeticGroupCohomology.dbl ℂ firstDiagonalBlock (NormFunctor.IwahoriPowerSubgroup (v := x.v) Rank.r M) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS Rank.r ((s : ℕ) + 1))) from rfl, ← k2]
  exact BlockGroupAlgebraMap.lvo U hU ρ.π p hp y o
theorem smul_sub_rightBlock_doubleCoset_mem_jacquetKernel (hL : LocSatQ2) [Rank] (x : Pt) (M : ℕ) (ϖ u : (Fv x.k x.v)ˣ)
    (K U : Subgroup (GLv (Fin (2 * Rank.r)) x.v)) (ρ : Rp (GLv (Fin (2 * Rank.r)) x.v)) (y : ρ.Y)
    (cδ cU : Fin Rank.r → ℂ) (cB : Fin (Rank.r + 1) → ℂ)
    (hK : ∀ g, g ∈ K ↔ InParQ x.v Rank.r M (reFin g)) (hU : ∀ g, g ∈ U ↔ InRad Rank.r g)
    (he : IsParahoricEigenvector x.v K ϖ u ρ y cδ cU cB) (k : Fin (Rank.r + 1)) :
    cB k • y - ((Ideal.absNorm x.v.asIdeal : ℂ) ^ ((k : ℕ) * Rank.r)) •
      ρ.π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ secondDiagonalBlock (SymplecticTransfer.IntegralGLSubgroup x.v (Fin Rank.r)) (UnitaryTraceFormula.tk x.v Rank.r k)⁻¹) y ∈ cv ρ.π U := by
  obtain ⟨p, hp⟩ := AutomorphicCohomology.RationalParabolicEmbedding.lvProj (Fv x.k x.v) Rank.r Rank.r
  have hk : (k : ℕ) ≤ Rank.r := Nat.lt_succ_iff.1 k.2
  obtain ⟨o, h1, h2⟩ := hL x.k x.v ℂ Rank.r M (k : ℕ) (ReindexTransfer.kp K) p (ReindexTransfer.mem_transportedLevel_iff_parahoric K hK) hp hk
  have k1 := SiegelRadicalBlocks.kill ρ.π K he.fix (ReindexTransfer.transfer ℂ K _ o h1)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, he.two k, ← ResidueCardinalityCongruence.mapDomain_comp_monoidHom_eq, subEq] at k1
  have hf : ∀ k ∈ (NormFunctor.IwahoriPowerSubgroup (v := x.v) Rank.r M).prod (SymplecticTransfer.IntegralGLSubgroup x.v (Fin Rank.r)),
      (reFin.symm.toMonoidHom.comp (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r)) k ∈ K := fun k hk =>
    BlockGroupAlgebraMap.blockDiag_mem_parahoric (ReindexTransfer.mem_transportedLevel_iff_parahoric K hK) hk.1 hk.2
  have k2 := SiegelRadicalBlocks.kill ρ.π K he.fix (ResidueCardinalityCongruence.mapDomain_mem_triv_ideal _ _ K hf h2)
  rw [mapDomain_sub_smul, ResidueCardinalityCongruence.map_dbl, ResidueCardinalityCongruence.map_dbl, ← ResidueCardinalityCongruence.mapDomain_comp_monoidHom_eq, map_sub,
    map_smul, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero] at k2
  rw [k1, ← show ArithmeticGroupCohomology.dbl ℂ ((reFin.symm.toMonoidHom.comp (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r)).comp ((MonoidHom.inr _ _).comp (MonoidHom.id _)))
      (SymplecticTransfer.IntegralGLSubgroup x.v (Fin Rank.r)) (UnitaryTraceFormula.tk x.v Rank.r k)⁻¹ =
      ArithmeticGroupCohomology.dbl ℂ secondDiagonalBlock (SymplecticTransfer.IntegralGLSubgroup x.v (Fin Rank.r)) (UnitaryTraceFormula.tk x.v Rank.r k)⁻¹ from rfl, ← k2]
  exact BlockGroupAlgebraMap.lvo U hU ρ.π p hp y o
theorem jacquetKernelCongruences_holds : SiegelJacquetStatements.JacquetKernelCongruences := fun hL hL2 _ x M ϖ u K U ρ y cδ cU cB hϖ hK hU he =>
  ⟨smul_sub_leftBlock_doubleCoset_mem_jacquetKernel hL x M ϖ u K U ρ y cδ cU cB hϖ hK hU he, smul_sub_rightBlock_doubleCoset_mem_jacquetKernel hL2 x M ϖ u K U ρ y cδ cU cB hK hU he⟩
end SiegelJacquetCongruences
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
namespace SiegelJacquetModule
theorem jacquet_of_eigenvectorNotInJacquetKernel (h : SiegelJacquetStatements.EigenvectorNotInJacquetKernel) : SiegelJacquetEigenvector := SiegelJacquetStatements.jacquet_of_notInKernel_of_congruences h SiegelJacquetCongruences.jacquetKernelCongruences_holds
end SiegelJacquetModule
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer.LB (cv fx)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace ContractingElementStatements
def dlt [Rank] {F : Type} [Field F] [NumberField F] {w : Pl F} (ϖ : (Fv F w)ˣ) : GLv (Fin (2 * Rank.r)) w :=
  reFin.symm (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS Rank.r Rank.r), 1))
def IntegralRadicalContraction : Prop := ∀ [Rank] (x : Pt) (M : ℕ) (ϖ : (Fv x.k x.v)ˣ) (K U : Subgroup (GLv (Fin (2 * Rank.r)) x.v)),
  TameTaylorWilesSystems.Unif ϖ → (∀ g, g ∈ K ↔ InParQ x.v Rank.r M (reFin g)) → (∀ g, g ∈ U ↔ InRad Rank.r g) →
  IsCompact ((U ⊓ SymplecticTransfer.IntegralGLSubgroup x.v (Fin (2 * Rank.r)) : Subgroup _) : Set (GLv (Fin (2 * Rank.r)) x.v)) ∧
  (∀ n ∈ U ⊓ SymplecticTransfer.IntegralGLSubgroup x.v (Fin (2 * Rank.r)), dlt ϖ * n * (dlt ϖ)⁻¹ ∈ U ⊓ SymplecticTransfer.IntegralGLSubgroup x.v (Fin (2 * Rank.r))) ∧
  (∀ n ∈ U, ∃ k : ℕ, dlt ϖ ^ k * n * (dlt ϖ ^ k)⁻¹ ∈ U ⊓ SymplecticTransfer.IntegralGLSubgroup x.v (Fin (2 * Rank.r))) ∧
  U ⊓ SymplecticTransfer.IntegralGLSubgroup x.v (Fin (2 * Rank.r)) ≤ K
def HkU : Prop := ∀ [Rank] (x : Pt) (M : ℕ) (ϖ : (Fv x.k x.v)ˣ) (K U : Subgroup (GLv (Fin (2 * Rank.r)) x.v))
  (ρ : Rp (GLv (Fin (2 * Rank.r)) x.v)) (y : ρ.Y) (c : ℂ),
  TameTaylorWilesSystems.Unif ϖ → (∀ g, g ∈ K ↔ InParQ x.v Rank.r M (reFin g)) → (∀ g, g ∈ U ↔ InRad Rank.r g) →
  (∀ g ∈ K, ρ.π g y = y) → ρ.π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) K (dlt ϖ)) y = c • y → c ≠ 0 → y ≠ 0 →
  ∃ (I : Finset (GLv (Fin (2 * Rank.r)) x.v)) (f : GLv (Fin (2 * Rank.r)) x.v → GLv (Fin (2 * Rank.r)) x.v),
    (∀ i ∈ I, f i ∈ U ⊓ SymplecticTransfer.IntegralGLSubgroup x.v (Fin (2 * Rank.r))) ∧ ∑ i ∈ I, ρ.π (f i * dlt ϖ) y = c • y
end ContractingElementStatements
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer.LB (cv fx)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace JacquetNonvanishingAssembly
open ContractingElementStatements
theorem cv_eq_bot_of_trivial_subgroup {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V) (U : Subgroup G)
    (hU : ∀ g ∈ U, g = 1) : cv π U = ⊥ :=
  le_bot_iff.1 (SymplecticTransfer.LB.coinvariantsKer_le₂ fun a ha ξ => by rw [hU a ha, map_one]; simp)
theorem eigenvectorNotInJacquetKernel_of (hG : IntegralRadicalContraction) (hH : HkU) : SiegelJacquetStatements.EigenvectorNotInJacquetKernel := by
  intro hL hL2 _ x M ϖ u K U ρ y cδ cU cB hs hϖ hK hU he hc
  rcases Nat.eq_zero_or_pos Rank.r with h0 | hpos
  · have : ∀ g ∈ U, g = 1 := fun g hg => by
      have := (hU g).1 hg
      refine Units.ext (Matrix.ext fun i j => ?_)
      rw [Units.val_one]
      exact this i j (fun h => by omega)
    rw [cv_eq_bot_of_trivial_subgroup ρ.π U this, Submodule.mem_bot]
    exact he.ne
  · set s : Fin Rank.r := ⟨Rank.r - 1, by omega⟩
    have es : (s : ℕ) + 1 = Rank.r := by simp [s]; omega
    have hup := he.up s
    rw [es] at hup
    obtain ⟨I, f, hf, hT⟩ := hH x M ϖ K U ρ y (cU s) hϖ hK hU he.fix hup (hc s) he.ne
    obtain ⟨hcp, hδ, hex, hle⟩ := hG x M ϖ K U hϖ hK hU
    exact JacquetLemmaCore.core hs U _ hcp (dlt ϖ) hδ hex (fun g hg => he.fix g (hle hg)) he.ne I f hf (hc s) hT
end JacquetNonvanishingAssembly
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer.LB (cv fx)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace ContractingElementConjugation
open ContractingElementStatements
variable [Rank] {F : Type} [Field F] [NumberField F] {w : Pl F}

def expo : Fin (2 * Rank.r) → ℤ := fun i => if i.val < Rank.r then 1 else 0

theorem blk_val (ϖ : (Fv F w)ˣ) (i j : Fin (Rank.r + Rank.r)) :
    (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS Rank.r Rank.r), 1)).val i j =
      if i = j then (if i.val < Rank.r then (ϖ : Fv F w) else 1) else 0 := by
  rw [AutomorphicCohomology.BlockMatrixDecomposition.blockDiagonalGL_val]
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j =>
      by_cases h : i = j
      · subst h; simp [TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂, TameTaylorWilesSystems.firstS, Matrix.diagonal_apply]
      · simp [TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂, TameTaylorWilesSystems.firstS, h]
    | right j =>
      rw [if_neg (fun e => by rw [Fin.ext_iff] at e; simp at e; omega)]
      simp [-Fin.natAdd_eq_addNat]
  | right i => induction j using Fin.addCases with
    | left j =>
      rw [if_neg (fun e => by rw [Fin.ext_iff] at e; simp at e; omega)]
      simp [-Fin.natAdd_eq_addNat]
    | right j =>
      by_cases h : i = j
      · subst h; simp [-Fin.natAdd_eq_addNat]
      · simp [Matrix.one_apply, h, -Fin.natAdd_eq_addNat]

theorem contractingElement_val (ϖ : (Fv F w)ˣ) (i j : Fin (2 * Rank.r)) :
    (dlt ϖ).val i j = if i = j then (if i.val < Rank.r then (ϖ : Fv F w) else 1) else 0 := by
  show (reFin.symm _).val i j = _
  rw [ReindexTransfer.reFin_symm_val, blk_val]
  simp [Fin.ext_iff]

theorem contractingElement_eq_diagonal (ϖ : (Fv F w)ˣ) : dlt ϖ = (TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ expo : GLv (Fin (2 * Rank.r)) w) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [contractingElement_val]
  by_cases e : i = j
  · subst e
    by_cases h : i.val < Rank.r
    · simp [TameTaylorWilesSystems.uniformiserDiagonal₂, expo, h]
    · simp [TameTaylorWilesSystems.uniformiserDiagonal₂, expo, h]
  · simp [TameTaylorWilesSystems.uniformiserDiagonal₂, Matrix.diagonal_apply_ne _ e, e]

theorem uniformizerDiagonal_mul (ϖ : (Fv F w)ˣ) (n m : Fin (2 * Rank.r) → ℤ) :
    (TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n : GLv (Fin (2 * Rank.r)) w) * TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ m = TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ (n + m) := by
  refine Units.ext ?_
  simp [TameTaylorWilesSystems.uniformiserDiagonal₂, Matrix.diagonal_mul_diagonal, zpow_add]

theorem contractingElement_pow (ϖ : (Fv F w)ˣ) (k : ℕ) : dlt ϖ ^ k = (TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ (k • expo) : GLv (Fin (2 * Rank.r)) w) := by
  induction k with
  | zero => refine Units.ext ?_; simp [TameTaylorWilesSystems.uniformiserDiagonal₂]
  | succ k ih => rw [pow_succ, ih, contractingElement_eq_diagonal, uniformizerDiagonal_mul, succ_nsmul]

theorem contractingElement_pow_conj_val (ϖ : (Fv F w)ˣ) {g : GLv (Fin (2 * Rank.r)) w} (hg : InRad Rank.r g) (k : ℕ) (i j : Fin (2 * Rank.r)) :
    (dlt ϖ ^ k * g * (dlt ϖ ^ k)⁻¹).val i j =
      if (i.val < Rank.r ∧ Rank.r ≤ j.val) then (ϖ : Fv F w) ^ k * g.val i j else (1 : Matrix _ _ (Fv F w)) i j := by
  rw [contractingElement_pow, TameTaylorWilesSystems.ParahoricBlocks.conj_val']
  split_ifs with h
  · have e : (k • expo) i - (k • expo) j = (k : ℤ) := by
      simp [expo, h.1, not_lt.2 h.2]
    rw [e, zpow_natCast, Units.val_pow_eq_pow_val]
  · rw [hg i j h]
    by_cases e : i = j
    · subst e; simp [Matrix.one_apply]
    · simp [Matrix.one_apply_ne e]

end ContractingElementConjugation
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer.LB (cv fx)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace RadicalContraction
open ContractingElementStatements ContractingElementConjugation
variable [Rank] {F : Type} [Field F] [NumberField F] {w : Pl F}

theorem inRad_conj (ϖ : (Fv F w)ˣ) {g : GLv (Fin (2 * Rank.r)) w} (hg : InRad Rank.r g) (k : ℕ) :
    InRad Rank.r (dlt ϖ ^ k * g * (dlt ϖ ^ k)⁻¹) := fun i j h => by rw [contractingElement_pow_conj_val ϖ hg, if_neg h]

theorem int_conj (ϖ : (Fv F w)ˣ) {g : GLv (Fin (2 * Rank.r)) w} (hg : InRad Rank.r g) (k : ℕ)
    (h : ∀ i j : Fin (2 * Rank.r), i.val < Rank.r ∧ Rank.r ≤ j.val → ‖(ϖ : Fv F w)‖ ^ k * ‖g.val i j‖ ≤ 1) :
    SymplecticTransfer.IsIntegralMatrix₃ w (dlt ϖ ^ k * g * (dlt ϖ ^ k)⁻¹).val := fun i j => by
  rw [contractingElement_pow_conj_val ϖ hg]
  split_ifs with hij
  · rw [norm_mul, norm_pow]; exact h i j hij
  · by_cases e : i = j
    · subst e; simp
    · simp [Matrix.one_apply_ne e]

theorem inv_conj (d g : GLv (Fin (2 * Rank.r)) w) : (d * g * d⁻¹)⁻¹ = d * g⁻¹ * d⁻¹ := by group

theorem nrm_lt {ϖ : (Fv F w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) : ‖(ϖ : Fv F w)‖ < 1 := by
  rw [DefiniteUnitaryGroup.nlt, hϖ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num

theorem closedU (U : Subgroup (GLv (Fin (2 * Rank.r)) w)) (hU : ∀ g, g ∈ U ↔ InRad Rank.r g) :
    IsClosed (U : Set (GLv (Fin (2 * Rank.r)) w)) := by
  have e : (U : Set (GLv (Fin (2 * Rank.r)) w)) = ⋂ i, ⋂ j, ⋂ (_ : ¬ ((i : Fin (2 * Rank.r)).val < Rank.r ∧ Rank.r ≤ (j : Fin (2 * Rank.r)).val)),
      {g : GLv (Fin (2 * Rank.r)) w | g.val i j = (1 : Matrix _ _ (Fv F w)) i j} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_setOf_eq, hU]
    rfl
  rw [e]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const

theorem conj_mem (ϖ : (Fv F w)ˣ) (hϖ : TameTaylorWilesSystems.Unif ϖ) (U : Subgroup (GLv (Fin (2 * Rank.r)) w))
    (hU : ∀ g, g ∈ U ↔ InRad Rank.r g) (k : ℕ) (n : GLv (Fin (2 * Rank.r)) w)
    (hn : n ∈ U) (hb : ∀ i j : Fin (2 * Rank.r), ‖(ϖ : Fv F w)‖ ^ k * ‖n.val i j‖ ≤ 1 ∧
      ‖(ϖ : Fv F w)‖ ^ k * ‖(n⁻¹).val i j‖ ≤ 1) :
    dlt ϖ ^ k * n * (dlt ϖ ^ k)⁻¹ ∈ U ⊓ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  have r1 := (hU n).1 hn
  have r2 := (hU _).1 (inv_mem hn)
  refine ⟨(hU _).2 (inRad_conj ϖ r1 k), SymplecticTransfer.mem_integralGLSubgroup.2 ⟨int_conj ϖ r1 k fun i j _ => (hb i j).1, ?_⟩⟩
  rw [inv_conj]
  exact int_conj ϖ r2 k fun i j _ => (hb i j).2

theorem le_K (M : ℕ) (K U : Subgroup (GLv (Fin (2 * Rank.r)) w))
    (hK : ∀ g, g ∈ K ↔ InParQ w Rank.r M (reFin g)) (hU : ∀ g, g ∈ U ↔ InRad Rank.r g) :
    U ⊓ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) ≤ K := by
  rintro g ⟨hg, hk⟩
  have r := (hU g).1 hg
  refine (hK g).2 ⟨(ReindexTransfer.mem_integralGL_iff_reindex w g).1 hk, fun i j => ?_, ⟨1, one_mem _, fun i j => ?_⟩⟩
  · rw [ReindexTransfer.reFin_val, r _ _ (by simp), Matrix.one_apply_ne (by simp [Fin.ext_iff]; omega), map_zero]
    exact zero_lt_one
  · rw [ReindexTransfer.reFin_val, r _ _ (by simp), Units.val_one]
    simp [Matrix.one_apply, Fin.ext_iff]

theorem exists_nonneg_entry_bound {ι : Type} [Fintype ι] (f : ι → ι → ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ i j, f i j ≤ B :=
  ⟨∑ i, ∑ j, |f i j|, by positivity, fun i j => (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun j => |f i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |f i j|) (fun _ _ => by positivity) (Finset.mem_univ i)))⟩

theorem integralRadicalContraction_holds : IntegralRadicalContraction := by
  intro _ x M ϖ K U hϖ hK hU
  have hlt := nrm_lt hϖ
  have h0 : 0 ≤ ‖(ϖ : Fv x.k x.v)‖ := norm_nonneg _
  refine ⟨?_, fun n hn => ?_, fun n hn => ?_, le_K M K U hK hU⟩
  · rw [Subgroup.coe_inf]
    exact SymplecticTransfer.integralGLSubgroup_compact.inter_left (closedU U hU)
  · have hi := SymplecticTransfer.mem_integralGLSubgroup.1 hn.2
    have := conj_mem ϖ hϖ U hU 1 n hn.1 fun i j =>
      ⟨by rw [pow_one]; exact mul_le_one₀ hlt.le (norm_nonneg _) (hi.1 i j),
       by rw [pow_one]; exact mul_le_one₀ hlt.le (norm_nonneg _) (hi.2 i j)⟩
    simpa using this
  · obtain ⟨B, hB0, hB⟩ := exists_nonneg_entry_bound fun i j => max ‖n.val i j‖ ‖(n⁻¹).val i j‖
    have hbd : ∀ i j, ‖n.val i j‖ ≤ B ∧ ‖(n⁻¹).val i j‖ ≤ B := fun i j =>
      ⟨(le_max_left _ _).trans (hB i j), (le_max_right _ _).trans (hB i j)⟩
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (B + 1) by positivity) hlt
    have hk' : ‖(ϖ : Fv x.k x.v)‖ ^ k * (B + 1) ≤ 1 := by
      rw [lt_div_iff₀ (by positivity)] at hk; exact hk.le
    have hp : 0 ≤ ‖(ϖ : Fv x.k x.v)‖ ^ k := by positivity
    refine ⟨k, conj_mem ϖ hϖ U hU k n hn fun i j => ⟨?_, ?_⟩⟩
    · nlinarith [(hbd i j).1]
    · nlinarith [(hbd i j).2]

end RadicalContraction
end WeightedShifting
end
end
section
namespace WeightedShifting
namespace JacquetNonvanishing
theorem eigenvectorNotInJacquetKernel_of_heckeSum (h : ContractingElementStatements.HkU) : SiegelJacquetStatements.EigenvectorNotInJacquetKernel := JacquetNonvanishingAssembly.eigenvectorNotInJacquetKernel_of RadicalContraction.integralRadicalContraction_holds h
end JacquetNonvanishing
end WeightedShifting
end
section
open scoped Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SiegelDiagonalDecomposition
open UnitaryTraceFormula.ParabolicDescentClasses
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m M : ℕ}
theorem diagonalPowerOnSet_first_val (ϖ : (Fv F w)ˣ) :
    (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m m)).val = (ϖ : Fv F w) • (1 : Matrix (Fin m) (Fin m) (Fv F w)) := by
  ext i j
  have hi : i ∈ TameTaylorWilesSystems.firstS m m := by simp [TameTaylorWilesSystems.firstS]
  by_cases h : i = j
  · subst h; simp [TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂, hi]
  · simp [TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
theorem mul_diagonalPowerOnSet_first_comm (ϖ : (Fv F w)ˣ) (a : GL (Fin m) (Fv F w)) :
    a * TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m m) = TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m m) * a := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, diagonalPowerOnSet_first_val, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
theorem unif_le {ϖ : (Fv F w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) : Valued.v (ϖ : Fv F w) ≤ 1 := by
  rw [hϖ, ← WithZero.exp_zero]
  exact WithZero.exp_le_exp.2 (by norm_num)
theorem blockDiagUniformizer_int {ϖ : (Fv F w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) : ∀ i j, Valued.v ((ParahoricCosetStatements.blockDiagUniformizer w m m ϖ).val i j) ≤ 1 := by
  rw [BlockTriangularMembership.blockDiagUniformizer_eq, val_blockTriangularGL]
  refine BlockTriangularMembership.blockMatrix_valued_le_one _ _ _ (fun i j => ?_) (fun i j => ?_) (fun i j => by simp)
  · rw [diagonalPowerOnSet_first_val]
    by_cases h : i = j
    · subst h; simpa using unif_le hϖ
    · simp [Matrix.one_apply_ne h]
  · by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
theorem yBlk {p : AutomorphicCohomology.parJ (Fv F w) (m + m) m →* GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w)}
    (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p) (y : AutomorphicCohomology.parJ (Fv F w) (m + m) m) :
    y.1 = gB (p y).1 (p y).2 (Matrix.toBlocks₁₂ (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm y.1.val)) := by
  refine Units.ext ?_
  rw [val_blockTriangularGL, bm, ← SiegelRadicalBlocks.blocks p hp y]
  simp
theorem decomp {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g) {ϖ : (Fv F w)ˣ}
    (hϖ : TameTaylorWilesSystems.Unif ϖ) {x : GL (Fin (m + m)) (Fv F w)} (hx : x ∈ K) :
    ∃ N : Matrix (Fin m) (Fin m) (Fv F w), (∀ i j, Valued.v (N i j) ≤ 1) ∧
      ∃ k ∈ K, x * ParahoricCosetStatements.blockDiagUniformizer w m m ϖ = gB 1 1 N * ParahoricCosetStatements.blockDiagUniformizer w m m ϖ * k := by
  obtain ⟨y, hy1, ⟨a, ha, hpa⟩, hb⟩ := ParahoricCosetRepresentatives.qRep_holds F w m M m K (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks (Fv F w) m m) ϖ hK
    (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks_spec _ m m) hϖ le_rfl x hx
  set p := AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks (Fv F w) m m with hpd
  set D := ParahoricCosetStatements.blockDiagUniformizer w m m ϖ with hD
  set k1 := y.1⁻¹ * (x * D) with hk1
  set b := (p y).2 with hbd
  set N0 := Matrix.toBlocks₁₂ (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm y.1.val) with hN0d
  have hy : y.1 = gB 1 1 (N0 * (b⁻¹).val) * gB a b 0 * D := by
    rw [yBlk (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks_spec _ m m) y, hpa, hD, BlockTriangularMembership.blockDiagUniformizer_eq, blockTriangularGL_mul, blockTriangularGL_mul]
    congr 1
    · simp
    · simp [hbd, hpd]
    · simp [Matrix.mul_assoc, hbd, hpd, hN0d]
  have hcomm : gB a b 0 * D = D * gB a b 0 := by
    rw [hD, BlockTriangularMembership.blockDiagUniformizer_eq, blockTriangularGL_mul, blockTriangularGL_mul]
    congr 1
    · exact mul_diagonalPowerOnSet_first_comm ϖ a
    · simp
    · simp
  have hk1K : k1 ∈ K := hy1
  have hxI := (ParahoricBlockLemmas.valuation_entries_le_one_of_mem_integralGL (SiegelDiagonalElement.kLe hK hx)).1
  have hkI := (ParahoricBlockLemmas.valuation_entries_le_one_of_mem_integralGL (SiegelDiagonalElement.kLe hK (inv_mem hk1K))).1
  have hye : y.1 = x * D * k1⁻¹ := by simp [hk1, mul_assoc]
  have hyI := ParahoricBlockLemmas.mulInt _ _ (ParahoricBlockLemmas.mulInt _ _ hxI (blockDiagUniformizer_int hϖ)) hkI
  have hN0 : ∀ i j, Valued.v (N0 i j) ≤ 1 := fun i j => by
    simp only [hN0d, Matrix.toBlocks₁₂, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    rw [hye, Units.val_mul, Units.val_mul]
    exact hyI _ _
  refine ⟨N0 * (b⁻¹).val, ParahoricBlockLemmas.mulInt _ _ hN0 (ParahoricBlockLemmas.valuation_entries_le_one_of_mem_integralGL hb).2, gB a b 0 * k1,
    mul_mem (BlockTriangularMembership.gBinK hK ha hb (fun i j => by simp)) hk1K, ?_⟩
  calc x * D = y.1 * k1 := by simp [hk1]
    _ = gB 1 1 (N0 * (b⁻¹).val) * (gB a b 0 * D) * k1 := by rw [hy, mul_assoc (gB 1 1 _)]
    _ = gB 1 1 (N0 * (b⁻¹).val) * D * (gB a b 0 * k1) := by rw [hcomm]; simp only [mul_assoc]
end SiegelDiagonalDecomposition
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AutomorphicComparison (Rp GLv)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace SiegelRadicalDecomposition
open UnitaryTraceFormula.ParabolicDescentClasses
theorem contractingElement_eq_blockDiagUniformizer [Rank] {F : Type} [Field F] [NumberField F] {w : Pl F} (ϖ : (Fv F w)ˣ) :
    ContractingElementStatements.dlt ϖ = reFin.symm (ParahoricCosetStatements.blockDiagUniformizer w Rank.r Rank.r ϖ) := rfl
theorem unipotentBlock_mem_radical [Rank] {A : Type} [Field A] (N : Matrix (Fin Rank.r) (Fin Rank.r) A) :
    InRad Rank.r (reFin.symm (gB (1 : GL (Fin Rank.r) A) 1 N)) := by
  intro i j hij
  have h := SiegelRadicalBlocks.rad (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks A Rank.r Rank.r) (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks_spec _ _ _) ⟨gB 1 1 N, BlockTriangularMembership.blockTriangular_mem_parabolic 1 1 N⟩
    (Fin.cast (two_mul _) i) (Fin.cast (two_mul _) j) (by simpa using hij)
  rw [BlockTriangularMembership.leviProj_blockTriangular (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks_spec _ _ _), Prod.mk_one_one, map_one, inv_one, mul_one] at h
  rw [ReindexTransfer.reFin_symm_val, h]
  simp [Matrix.one_apply, Fin.ext_iff]
theorem decomp2 [Rank] (x : Pt) (M : ℕ) (ϖ : (Fv x.k x.v)ˣ) (K U : Subgroup (GLv (Fin (2 * Rank.r)) x.v))
    (hϖ : TameTaylorWilesSystems.Unif ϖ) (hK : ∀ g, g ∈ K ↔ InParQ x.v Rank.r M (reFin g)) (hU : ∀ g, g ∈ U ↔ InRad Rank.r g)
    {g : GLv (Fin (2 * Rank.r)) x.v} (hg : g ∈ K) :
    ∃ n ∈ U ⊓ SymplecticTransfer.IntegralGLSubgroup x.v (Fin (2 * Rank.r)), ∃ k ∈ K, g * ContractingElementStatements.dlt ϖ = n * ContractingElementStatements.dlt ϖ * k := by
  have hK' := ReindexTransfer.mem_transportedLevel_iff_parahoric K hK
  obtain ⟨N, hN, k, hk, e⟩ := SiegelDiagonalDecomposition.decomp hK' hϖ (x := reFin g) (by show reFin.symm (reFin g) ∈ K; simpa using hg)
  refine ⟨reFin.symm (gB 1 1 N), Subgroup.mem_inf.2 ⟨(hU _).2 (unipotentBlock_mem_radical N), ?_⟩, reFin.symm k, hk, ?_⟩
  · rw [ReindexTransfer.mem_integralGL_iff_reindex, MulEquiv.apply_symm_apply]; exact BlockTriangularMembership.blockTriangular_mem_integralGL (one_mem _) (one_mem _) hN
  · apply reFin.injective
    simp only [map_mul, contractingElement_eq_blockDiagUniformizer, MulEquiv.apply_symm_apply]
    exact e
end SiegelRadicalDecomposition
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AutomorphicComparison (Rp GLv)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace SiegelHeckeCosets
theorem coset_rep [Rank] (x : Pt) (M : ℕ) (ϖ : (Fv x.k x.v)ˣ) (K U : Subgroup (GLv (Fin (2 * Rank.r)) x.v))
    (ρ : Rp (GLv (Fin (2 * Rank.r)) x.v)) (y : ρ.Y) (hϖ : TameTaylorWilesSystems.Unif ϖ) (hK : ∀ g, g ∈ K ↔ InParQ x.v Rank.r M (reFin g))
    (hU : ∀ g, g ∈ U ↔ InRad Rank.r g) (hy : ∀ g ∈ K, ρ.π g y = y) {h : GLv (Fin (2 * Rank.r)) x.v ⧸ K}
    (hh : h ∈ MulAction.orbit K ((ContractingElementStatements.dlt ϖ : GLv (Fin (2 * Rank.r)) x.v) : GLv (Fin (2 * Rank.r)) x.v ⧸ K)) :
    ∃ n ∈ U ⊓ SymplecticTransfer.IntegralGLSubgroup x.v (Fin (2 * Rank.r)), ρ.π h.out y = ρ.π (n * ContractingElementStatements.dlt ϖ) y := by
  obtain ⟨k, rfl⟩ := hh
  obtain ⟨n, hn, k2, hk2, e⟩ := SiegelRadicalDecomposition.decomp2 x M ϖ K U hϖ hK hU k.2
  obtain ⟨h', eh⟩ := QuotientGroup.mk_out_eq_mul K (k.1 * ContractingElementStatements.dlt ϖ)
  refine ⟨n, hn, ?_⟩
  have e1 : (k • ((ContractingElementStatements.dlt ϖ : GLv (Fin (2 * Rank.r)) x.v) : GLv (Fin (2 * Rank.r)) x.v ⧸ K)) =
      ((k.1 * ContractingElementStatements.dlt ϖ : GLv (Fin (2 * Rank.r)) x.v) : GLv (Fin (2 * Rank.r)) x.v ⧸ K) := rfl
  dsimp only
  rw [e1, eh, e, map_mul, Module.End.mul_apply, hy _ h'.2, map_mul, Module.End.mul_apply, hy _ hk2]
theorem hkU_holds : ContractingElementStatements.HkU := by
  intro _ x M ϖ K U ρ y c hϖ hK hU hy hc hc0 hy0
  classical
  set O := MulAction.orbit K ((ContractingElementStatements.dlt ϖ : GLv (Fin (2 * Rank.r)) x.v) : GLv (Fin (2 * Rank.r)) x.v ⧸ K) with hO
  have hd : ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) K (ContractingElementStatements.dlt ϖ) = ∑ᶠ h ∈ O, MonoidAlgebra.single (h.out) (1 : ℂ) := rfl
  rw [hd] at hc
  by_cases hfin : O.Finite
  · rw [finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum, LinearMap.sum_apply] at hc
    simp only [Representation.asAlgebraHom_single, LinearMap.smul_apply, one_smul] at hc
    let f : GLv (Fin (2 * Rank.r)) x.v → GLv (Fin (2 * Rank.r)) x.v := fun g =>
      if hh : ∃ n ∈ U ⊓ SymplecticTransfer.IntegralGLSubgroup x.v (Fin (2 * Rank.r)), ρ.π g y = ρ.π (n * ContractingElementStatements.dlt ϖ) y then hh.choose else 1
    have hf : ∀ h ∈ O, f h.out ∈ U ⊓ SymplecticTransfer.IntegralGLSubgroup x.v (Fin (2 * Rank.r)) ∧ ρ.π h.out y = ρ.π (f h.out * ContractingElementStatements.dlt ϖ) y := by
      intro h hh
      have ex := coset_rep x M ϖ K U ρ y hϖ hK hU hy hh
      simp only [f, dif_pos ex]
      exact ex.choose_spec
    refine ⟨hfin.toFinset.image Quotient.out, f, ?_, ?_⟩
    · intro i hi
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hi
      exact (hf h (hfin.mem_toFinset.1 hh)).1
    · rw [Finset.sum_image (by intro a _ b _ e; exact Quotient.out_injective e), ← hc]
      exact Finset.sum_congr rfl fun h hh => ((hf h (hfin.mem_toFinset.1 hh)).2).symm
  · exfalso
    have hs : Function.support (fun h : GLv (Fin (2 * Rank.r)) x.v ⧸ K => MonoidAlgebra.single (h.out) (1 : ℂ)) = Set.univ :=
      Set.eq_univ_of_forall fun h => by simp [Function.mem_support]
    rw [finsum_mem_eq_zero_of_infinite (by rw [hs, Set.inter_univ]; exact hfin), map_zero, LinearMap.zero_apply] at hc
    exact smul_ne_zero hc0 hy0 hc.symm
end SiegelHeckeCosets
theorem SiegelHeckeOperator.hkU_holds : ContractingElementStatements.HkU := SiegelHeckeCosets.hkU_holds
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AutomorphicComparison (Rp GLv)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace BorelRadicalFactors
theorem mem_un_of_upper_unitriangular {x : Pt} {a : ℕ} {u : TameTaylorWilesSystems.Gv x.v a}
    (h : ∀ i k : Fin a, k ≤ i → u.val i k = (1 : Matrix (Fin a) (Fin a) (TameTaylorWilesSystems.Fv x.v)) i k) : u ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v a :=
  SymplecticTransfer.mem_unipotentRadicalGL.2 fun i k hw => h i k (by
    by_contra c
    have := TameTaylorWilesSystems.ParahoricBlocks.ns_add_one_le_of_lt (not_le.1 c)
    omega)
theorem reFinVal [Rank] {A : Type} [CommRing A] (g : GL (Fin (2 * Rank.r)) A) (i j : Fin (Rank.r + Rank.r)) :
    (reFin g).val i j = g.val (Fin.cast (two_mul _).symm i) (Fin.cast (two_mul _).symm j) := rfl
theorem blockTriangular_of_mem_unipotent [Rank] {x : Pt} {g : GLv (Fin (2 * Rank.r)) x.v} (hu : g ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v (2 * Rank.r)) :
    (reFin g).val.BlockTriangular (fun z : Fin (Rank.r + Rank.r) => decide (Rank.r ≤ z.val)) := by
  intro i j hij
  have hi : Rank.r ≤ i.val := by
    by_contra c; revert hij; beta_reduce; rw [decide_eq_false c]; cases decide (Rank.r ≤ j.val) <;> decide
  have hj : ¬ Rank.r ≤ j.val := by
    intro c; revert hij; beta_reduce; rw [decide_eq_true c]; cases decide (Rank.r ≤ i.val) <;> decide
  rw [reFinVal, TameTaylorWilesSystems.ParahoricBlocks.unipotent_entry_eq_one_of_le hu _ _ (by rw [Fin.le_def]; simp; omega), Matrix.one_apply_ne]
  intro e; rw [Fin.ext_iff] at e; simp at e; omega
theorem inPar [Rank] {x : Pt} {g : GLv (Fin (2 * Rank.r)) x.v} (hu : g ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v (2 * Rank.r)) :
    reFin g ∈ AutomorphicCohomology.parJ (Fv x.k x.v) (Rank.r + Rank.r) Rank.r :=
  ⟨blockTriangular_of_mem_unipotent hu, by rw [← map_inv]; exact blockTriangular_of_mem_unipotent (inv_mem hu)⟩
theorem unipotent_eq_radical_mul_blocks [Rank] (x : Pt) (g : GLv (Fin (2 * Rank.r)) x.v) (hu : g ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v (2 * Rank.r)) :
    ∃ a b c, InRad Rank.r a ∧ b ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v Rank.r ∧ c ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v Rank.r ∧ g = a * firstDiagonalBlock b * secondDiagonalBlock c := by
  obtain ⟨p, hp⟩ := AutomorphicCohomology.RationalParabolicEmbedding.lvProj (Fv x.k x.v) Rank.r Rank.r
  set g' : AutomorphicCohomology.parJ (Fv x.k x.v) (Rank.r + Rank.r) Rank.r := ⟨reFin g, inPar hu⟩ with hg'
  refine ⟨reFin.symm (g'.1 * (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r (p g'))⁻¹), (p g').1, (p g').2, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [ReindexTransfer.reFin_symm_val, SiegelRadicalBlocks.rad p hp g' _ _ (by simpa using hij)]
    simp [Matrix.one_apply, Fin.ext_iff]
  · refine mem_un_of_upper_unitriangular fun i k h => ?_
    rw [(hp g').1 i k]
    show (reFin g).val _ _ = _
    rw [reFinVal, TameTaylorWilesSystems.ParahoricBlocks.unipotent_entry_eq_one_of_le hu _ _ (by rw [Fin.le_def]; simp; exact h)]
    simp [Matrix.one_apply, Fin.ext_iff]
  · refine mem_un_of_upper_unitriangular fun i k h => ?_
    rw [(hp g').2 i k]
    show (reFin g).val _ _ = _
    rw [reFinVal, TameTaylorWilesSystems.ParahoricBlocks.unipotent_entry_eq_one_of_le hu _ _ (by rw [Fin.le_def]; simp; exact h)]
    simp [Matrix.one_apply, Fin.ext_iff]
  · show g = reFin.symm (g'.1 * (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r (p g'))⁻¹) * reFin.symm (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r ((p g').1, 1)) *
      reFin.symm (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r (1, (p g').2))
    rw [mul_assoc, ← map_mul, ← map_mul, ← map_mul (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r), Prod.mk_mul_mk, mul_one, one_mul,
      inv_mul_cancel_right]
    simp [hg']
theorem diamond_eigenvalue_pow_eq_one [Rank] (x : Pt) (M : ℕ) (ϖ u : (Fv x.k x.v)ˣ) (K : Subgroup (GLv (Fin (2 * Rank.r)) x.v))
    (ρ : Rp (GLv (Fin (2 * Rank.r)) x.v)) (y : ρ.Y) (cδ cU : Fin Rank.r → ℂ) (cB : Fin (Rank.r + 1) → ℂ)
    (hT : NormFunctor.TaylorWilesLocalData₂ (v := x.v) M ϖ u) (hK : ∀ g, g ∈ K ↔ InParQ x.v Rank.r M (reFin g))
    (he : IsParahoricEigenvector x.v K ϖ u ρ y cδ cU cB) (s : Fin Rank.r) : cδ s ^ M = 1 := by
  have hk : TameTaylorWilesSystems.diagonalPowerOnSet u {s} ^ M ∈ NormFunctor.IwahoriPowerSubgroup (v := x.v) Rank.r M := by
    rw [show TameTaylorWilesSystems.diagonalPowerOnSet u {s} = NormFunctor.diagonalUnitAt u s from rfl, NormFunctor.IwahoriNormalityHecke.diagonalUnitAt_eq_diagonal_mulSingle]
    exact NormFunctor.IwahoriNormalityHecke.diagonal_pow_mem_iwahoriPowerSubgroup (NormFunctor.IwahoriNormalityHecke.unit_v hT.unit s)
  have hg : reFin.symm (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r (TameTaylorWilesSystems.diagonalPowerOnSet u {s} ^ M, 1)) ∈ K :=
    BlockGroupAlgebraMap.blockDiag_mem_parahoric (ReindexTransfer.mem_transportedLevel_iff_parahoric K hK) hk (one_mem _)
  have e : reFin.symm (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r (TameTaylorWilesSystems.diagonalPowerOnSet u {s} ^ M, 1)) =
      reFin.symm (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r (TameTaylorWilesSystems.diagonalPowerOnSet u {s}, 1)) ^ M := by
    rw [← map_pow, ← map_pow, Prod.pow_mk, one_pow]
  have hp : ∀ n : ℕ, ρ.π (reFin.symm (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r (TameTaylorWilesSystems.diagonalPowerOnSet u {s}, 1)) ^ n) y = cδ s ^ n • y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, map_mul, Module.End.mul_apply, he.diagonalEigenvalue s, map_smul, ih, smul_smul, pow_succ']
  have h1 := he.fix _ hg
  rw [e, hp M] at h1
  have h2 : (cδ s ^ M - 1) • y = 0 := by rw [sub_smul, h1, one_smul, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right he.ne)
end BorelRadicalFactors
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
theorem borelRadicalGeneration_holds : BorelRadicalGeneration := fun x g hu => BorelRadicalFactors.unipotent_eq_radical_mul_blocks x g hu
theorem diamondEigenvaluesRootsOfUnity_holds : DiamondEigenvaluesRootsOfUnity := fun x M ϖ u K ρ y cδ cU cB hM hT hK he s =>
  BorelRadicalFactors.diamond_eigenvalue_pow_eq_one x M ϖ u K ρ y cδ cU cB hT hK he s
end WeightedShifting
end
end
