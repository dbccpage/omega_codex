import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.PatchedGaloisPoint
import Gln.Reciprocity.RegularWeight.LocalFields.Units.PrincipalUnits
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.DepthAssociatedPrimes
section

open scoped Pointwise
open CharactersWithLocalConditions

set_option linter.unusedVariables false

noncomputable section
namespace FramedDeformation.FiniteGaloisCompositum

theorem gal_le {A B : Fld} (h : A ≤ B) : Gal B ≤ Gal A := fun g hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (h hx)

theorem fin_quot (N : Fld) [FiniteDimensional ℚ N] : Finite (G ⧸ Gal N) :=
  Subgroup.quotient_finite_of_isOpen _ (IntermediateField.fixingSubgroup_isOpen N)

theorem gal_fin (A B : Fld) (hA : FiniteDimensional ℚ A) (hB : FiniteDimensional ℚ B) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ (∀ σ g : G, g ∈ Gal N → σ * g * σ⁻¹ ∈ Gal N) ∧
      Gal N ≤ Gal A ∧ Gal N ≤ Gal B := by
  obtain ⟨N, h1, h2, h3, h4⟩ := DworkFamily.M.MonodromyResidueSums.gal_closure A B hA hB
  exact ⟨N, h1, fun σ g hg => h2.2 σ (DworkFamily.M.MonodromyResidueSums.mem_gal_bot σ) g hg, gal_le h3, gal_le h4⟩

theorem conj_dec {P : Ideal Zb} {g : G} (hg : g ∈ Dec P) (γ : G) : γ * g * γ⁻¹ ∈ Dec (γ • P) := by
  have hg' : g • P = P := hg
  show (γ * g * γ⁻¹) • (γ • P) = γ • P
  rw [mul_smul, mul_smul, inv_smul_smul, hg']

theorem max_l (l : ℕ) [hl : Fact l.Prime] : ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P :=
  ModularityOverCMFields.PotentialModularityOverBase.max_over hl.out

theorem max_smul {P : Ideal Zb} (hP : P.IsMaximal) (σ : G) : (σ • P).IsMaximal := by
  have := hP
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_equiv _

theorem natCast_mem_smul₂ {P : Ideal Zb} {n : ℕ} (h : (n : Zb) ∈ P) (σ : G) : (n : Zb) ∈ σ • P := by
  have e : σ • (n : Zb) = n := map_natCast (MulSemiringAction.toRingHom G Zb σ) n
  have := Ideal.smul_mem_pointwise_smul σ _ P h
  rwa [e] at this

theorem natCast_mem_of_mem_smul {P : Ideal Zb} {n : ℕ} {σ : G} (h : (n : Zb) ∈ σ • P) : (n : Zb) ∈ P := by
  have e : σ⁻¹ • (n : Zb) = n := map_natCast (MulSemiringAction.toRingHom G Zb σ⁻¹) n
  have := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 h
  rwa [e] at this

end FramedDeformation.FiniteGaloisCompositum
end
end
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace FramedDeformation.PatchedRepresentationBlock

variable [Rank] {l : ℕ} [Fact l.Prime] {E : LocalLiftingRing.Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m}

def blk (Z : PatchedRingCoordinates D q k) (ψ : Pt Z.R) (hr : Rank.r = m) (γ : ℕ → G) : Matrix (Fin Rank.r) (Fin Rank.r) (Ql l) :=
  Matrix.reindex (finCongr hr.symm) (finCongr hr.symm) (((Z.r γ).toBlocks₁₁).map ψ)

theorem patchedRep_val_eq_ite (Z : PatchedRingCoordinates D q k) (ψ : Pt Z.R) (hr : Rank.r = m) (γ : ℕ → G) :
    (ReciprocityAssembly.A.rhoP Z ψ hr γ).val = if IsUnit (blk Z ψ hr γ).det then blk Z ψ hr γ else 1 := by
  unfold ReciprocityAssembly.A.rhoP blk
  dsimp only
  split_ifs <;> rfl

theorem mul_toBlocks11_of_toBlocks12_eq_zero {R : Type} [CommRing R] (A B : BlockMatrix₃ m R) (h : A.toBlocks₁₂ = 0) :
    (A * B).toBlocks₁₁ = A.toBlocks₁₁ * B.toBlocks₁₁ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks A, ← Matrix.fromBlocks_toBlocks B, Matrix.fromBlocks_multiply]
  rw [Matrix.toBlocks_fromBlocks₁₁, h, Matrix.zero_mul, add_zero]

theorem galLe (hok : D.Ok) : Gal D.L ≤ Gal D.F := fun _ hg => IntermediateField.fixingSubgroup_le hok.cm.le hg

theorem blkMul (Z : PatchedRingCoordinates D q k) (U : Ultrafilter ℕ) (hA : Z.A U) (hok : D.Ok) (ψ : Pt Z.R) (hr : Rank.r = m)
    (a b : G) (ha : a ∈ Gal D.L) (hb : b ∈ Gal D.L) :
    blk Z ψ hr (fun _ => a * b) = blk Z ψ hr (fun _ => a) * blk Z ψ hr (fun _ => b) := by
  have e : (fun _ : ℕ => a * b) = (fun _ : ℕ => a) * (fun _ : ℕ => b) := rfl
  unfold blk
  rw [e, hA.mul _ _ (fun _ => galLe hok ha) (fun _ => galLe hok hb), mul_toBlocks11_of_toBlocks12_eq_zero _ _ (hA.ev _ (fun _ => ha)).1,
    ← AlgHom.mapMatrix_apply, map_mul, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem blkOne (Z : PatchedRingCoordinates D q k) (U : Ultrafilter ℕ) (hA : Z.A U) (ψ : Pt Z.R) (hr : Rank.r = m) :
    blk Z ψ hr (fun _ => 1) = 1 := by
  have e : (fun _ : ℕ => (1 : G)) = 1 := rfl
  unfold blk
  rw [e, hA.one]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.reindex_apply, Matrix.toBlocks₁₁, Matrix.one_apply]
  · simp [Matrix.reindex_apply, Matrix.toBlocks₁₁, Matrix.one_apply, hij]

theorem patchedRep_charpoly_conj (Z : PatchedRingCoordinates D q k) (U : Ultrafilter ℕ) (hA : Z.A U) (hok : D.Ok) (ψ : Pt Z.R) (hr : Rank.r = m)
    (h x : G) (hh : h ∈ Gal D.L) (hx : x ∈ Gal D.L) :
    (ReciprocityAssembly.A.rhoP Z ψ hr fun _ => h * x * h⁻¹).val.charpoly = (ReciprocityAssembly.A.rhoP Z ψ hr fun _ => x).val.charpoly := by
  have e1 := blkMul Z U hA hok ψ hr (h * x) h⁻¹ (mul_mem hh hx) (inv_mem hh)
  have e2 := blkMul Z U hA hok ψ hr h x hh hx
  have e3 := blkMul Z U hA hok ψ hr h⁻¹ h (inv_mem hh) hh
  rw [inv_mul_cancel, blkOne Z U hA ψ hr] at e3
  rw [e2] at e1
  rw [patchedRep_val_eq_ite, patchedRep_val_eq_ite, e1]
  set A := blk Z ψ hr fun _ => h
  set B := blk Z ψ hr fun _ => x
  set Ci := blk Z ψ hr fun _ => h⁻¹
  have hcp : (A * B * Ci).charpoly = B.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← e3, Matrix.one_mul]
  have hCA : Ci.det * A.det = 1 := by rw [← Matrix.det_mul, ← e3, Matrix.det_one]
  have hdet : (A * B * Ci).det = B.det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    calc A.det * B.det * Ci.det = B.det * (Ci.det * A.det) := by ring
      _ = B.det := by rw [hCA, mul_one]
  rw [hdet]
  split_ifs
  · exact hcp
  · rfl

end FramedDeformation.PatchedRepresentationBlock
end
end
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements
open IwahoriModel (Rank)
open scoped Classical Pointwise
open Polynomial

noncomputable section
namespace FramedDeformation.RootProductCyclotomicPower

theorem closedQ (l : ℕ) [Fact l.Prime] : IsClosed (Set.range (algebraMap ℚ_[l] (Ql l))) := by
  have hi : Isometry (algebraMap ℚ_[l] (Ql l)) :=
    AddMonoidHomClass.isometry_of_norm _ fun x => PadicAlgCl.norm_extends l x
  exact hi.isUniformInducing.isComplete_range.isClosed

theorem rootProd {K : Type*} [Field K] {m : ℕ} (lam : Fin m → K) (a : Fin m) :
    (∏ b, (X - C (lam b))).IsRoot (lam a) := by
  rw [IsRoot.def, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)

theorem epsPow (l : ℕ) [Fact l.Prime] (g : G) (e : ℤ) : eps l g ^ e ∈ Set.range (algebraMap ℚ_[l] (Ql l)) := by
  unfold AutomorphyLiftingStatement.eps
  exact ⟨_, map_zpow₀ _ _ e⟩

end FramedDeformation.RootProductCyclotomicPower

theorem ReciprocityAssembly.A.galoisPointExists_holds : ReciprocityAssembly.A.GaloisPointExists := by
  intro _ l _ E L _ _ m q k D Z hr P₀ N Wp _ Pw γw Ks Xs Dg U hok hA hDL hN hP₀ hl hnorm hPw hcov hgen hdiag
  obtain ⟨g, hg, heps, hlam⟩ := hgen N hN
  refine ⟨g, hg, heps, fun ψ₀ hψ₀ => ?_⟩
  obtain ⟨s, hX⟩ := hdiag ψ₀ hψ₀
  choose lam hcp hmar hout using fun w => hlam w s
  have hgN : g ∈ Gal N := (Subgroup.mem_inf.1 hg).2
  have hgD : g • P₀ = P₀ := MulAction.mem_stabilizer_iff.1 (Subgroup.mem_inf.1 hg).1
  have hxL : ∀ w, γw w * g * (γw w)⁻¹ ∈ Gal L := fun w => hnorm _ g hgN
  have hxD : ∀ w, γw w * g * (γw w)⁻¹ ∈ Dec (Pw w) := fun w => by
    refine MulAction.mem_stabilizer_iff.2 ?_
    rw [hPw, mul_smul, mul_smul, inv_smul_smul, hgD]
  have hcp0 : ∀ w, (ReciprocityAssembly.A.rhoP Z ψ₀ hr fun _ => γw w * g * (γw w)⁻¹).val.charpoly =
      ∏ a, (X - C (lam w a)) := by
    intro w
    obtain ⟨Xm, hXw⟩ := hX w
    rw [hXw _ (Subgroup.mem_inf.2 ⟨hxD w, hxL w⟩), Matrix.charpoly_mul_comm,
      ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.charpoly_reindex, hcp w]
  have hroot : ∀ w a, (AutomorphyLiftingStatement.gen (Xs w s) (γw w * g * (γw w)⁻¹)).val.charpoly.IsRoot (lam w a) := fun w a => by
    rw [hcp w]; exact FramedDeformation.RootProductCyclotomicPower.rootProd _ a
  obtain ⟨ε₁, hε₁, κ, hκ, hM⟩ := FramedDeformation.RootSeparationMargin.margin (W := Wp) m (2 * m + 2) lam (eps l g)
    (Set.range (algebraMap ℚ_[l] (Ql l))) (FramedDeformation.RootProductCyclotomicPower.closedQ l) (FramedDeformation.RootProductCyclotomicPower.epsPow l g)
    (fun w a h0 => hout w a w (lam w a) (hroot w a) ⟨0, by rw [h0, mul_zero, map_zero]⟩)
    (fun w a b e he hab => hmar w a b e (by exact_mod_cast he) hab)
    (fun w a w' b => hout w a w' (lam w' b) (hroot w' b))
  refine ⟨ε₁, hε₁, κ, hκ, fun ψ hψ σ σ' => ?_⟩
  have hcpσ : ∀ τ : G, ∃ w, (ReciprocityAssembly.A.rhoP Z ψ hr fun _ => τ * g * τ⁻¹).val.charpoly =
      (ReciprocityAssembly.A.rhoP Z ψ hr fun _ => γw w * g * (γw w)⁻¹).val.charpoly := fun τ => by
    obtain ⟨w, hw⟩ := hcov τ
    refine ⟨w, ?_⟩
    have e : τ * g * τ⁻¹ = (τ * (γw w)⁻¹) * (γw w * g * (γw w)⁻¹) * (τ * (γw w)⁻¹)⁻¹ := by group
    rw [e]
    exact FramedDeformation.PatchedRepresentationBlock.patchedRep_charpoly_conj Z U hA hok ψ hr _ _ (by rw [hDL]; exact hw) (by rw [hDL]; exact hxL w)
  obtain ⟨w, hw⟩ := hcpσ σ
  obtain ⟨w', hw'⟩ := hcpσ σ'
  have hP := hM (fun w => (ReciprocityAssembly.A.rhoP Z ψ hr fun _ => γw w * g * (γw w)⁻¹).val.charpoly)
    (fun w => ⟨Matrix.charpoly_monic _, by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hr],
      fun i => by rw [← hcp0 w]; exact hψ w i⟩) w w'
  unfold Classicality.eig
  rw [hw, hw']
  obtain ⟨hnd, hrest⟩ := hP
  refine ⟨hnd, fun x hx y hy y' hy' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hrest x hx y hy y' hy'
  exact ⟨h1, fun e he hxy => h2 e (by push_cast; exact he) hxy, h3⟩

end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.GenericElementStatements₂

def GenericInitialElementExists : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (n₀ mC l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E : Cf l)
  (I : PatchingInputRecord L n₀ mC l ι E), ∃ g : G, I.IsGenericForSeed g ∧ ∀ σ : G, σ * g * σ⁻¹ ∈ Gal L ⊓ Gal I.K0

def GenericStepElementExists : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (n₀ mC l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E : Cf l)
  (I : PatchingInputRecord L n₀ mC l ι E), ∃ g : G, I.IsGenericForStepPoints g ∧ ∀ σ : G, σ * g * σ⁻¹ ∈ Gal L ⊓ Gal I.K0

theorem norm_l_lt (l : ℕ) [Fact l.Prime] : ‖(l : Ql l)‖ < 1 := by
  have h1 : ((l : ℕ) : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) := by simp
  rw [h1, norm_algebraMap']; exact Padic.norm_p_lt_one

theorem ev_lt (l : ℕ) [Fact l.Prime] {r : ℝ} (hr : 0 < r) : ∀ᶠ n : ℕ in atTop, ‖(l : Ql l)‖ ^ (n + 1) < r := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (l : Ql l)) (norm_l_lt l)
  have t' := t.comp (tendsto_add_atTop_nat 1)
  exact t'.eventually (gt_mem_nhds hr)

theorem ev_fix (l : ℕ) [Fact l.Prime] (K : ℕ) (g : G) (hg : ∀ i : ℕ, 0 < i → AutomorphyLiftingStatement.eps l g ^ i ≠ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ k, 0 < k → k ≤ K → ‖(l : Ql l)‖ ^ (n + 1) < ‖AutomorphyLiftingStatement.eps l g ^ (2 * k) - 1‖ := by
  have h : ∀ k ∈ Finset.range (K + 1), ∀ᶠ n : ℕ in atTop,
      0 < k → ‖(l : Ql l)‖ ^ (n + 1) < ‖AutomorphyLiftingStatement.eps l g ^ (2 * k) - 1‖ := by
    intro k _
    by_cases hk : 0 < k
    · have hne : AutomorphyLiftingStatement.eps l g ^ (2 * k) - 1 ≠ 0 := sub_ne_zero.2 (hg _ (by omega))
      exact (ev_lt l (norm_pos_iff.2 hne)).mono fun n hn _ => hn
    · exact Eventually.of_forall fun n h => absurd h hk
  have := (Finset.eventually_all _).2 h
  exact this.mono fun n hn k hk hkK => hn k (Finset.mem_range.2 (by omega)) hk

def PreC : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (n₀ mC l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E : Cf l)
  (I : PatchingInputRecord L n₀ mC l ι E), ∃ cP L₁ gd gs, I.Pre cP L₁ gd gs

theorem assemble (hs : GenericInitialElementExists) (hd : GenericStepElementExists) : PreC := by
  intro L _ _ n₀ mC l _ ι E I
  obtain ⟨gd, hgd, cd⟩ := hd L n₀ mC l ι E I
  obtain ⟨gs, hgs, cs⟩ := hs L n₀ mC l ι E I
  have ev := ((ev_fix l ((4 * (n₀ * mC)) ^ 2 + 2) gd hgd.1).and (ev_fix l ((4 * (n₀ * mC)) ^ 2 + 2) gs hgs.1)).and
    (eventually_ge_atTop I.ds.choose)
  obtain ⟨cP, ⟨h1, h2⟩, h3⟩ := ev.exists
  obtain ⟨L₁, hL₁⟩ := (I.ds.choose_spec cP h3).1
  refine ⟨cP, L₁, gd, gs, hgd, hgs, h3, hL₁, ?_⟩
  intro g hg
  rcases hg with rfl | hg
  · exact ⟨cd, h1⟩
  · rw [Set.mem_singleton_iff] at hg; subst hg; exact ⟨cs, h2⟩

end ChangeOfWeight.GenericElementStatements₂
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.GenericStepElement

theorem genericStepElementExists_holds₂ : ChangeOfWeight.GenericElementStatements₂.GenericStepElementExists := by
  intro L _ _ n₀ mC l _ ι E I
  have hfM := I.top.fdM
  obtain ⟨N, hfd, hnorm, hNM, hNK⟩ := FramedDeformation.FiniteGaloisCompositum.gal_fin (I.M ⊔ L) I.K0
    (IntermediateField.finiteDimensional_sup _ _) I.fdK0
  have hNF : Gal N ≤ Gal I.D.F := fun x hx => I.top.MF x (FramedDeformation.FiniteGaloisCompositum.gal_le le_sup_left (hNM hx))
  have hNL : Gal N ≤ Gal I.D.L := FramedDeformation.FiniteGaloisCompositum.gal_le (I.top.LM.trans le_sup_left) |>.trans' hNM
  have hNL' : Gal N ≤ Gal L := FramedDeformation.FiniteGaloisCompositum.gal_le le_sup_right |>.trans' hNM
  obtain ⟨c', W, fW, Pw, jw, H, C, S, cw, hcwF, hcwL, -, huniq, -, -, -, -, gen⟩ := I.top.steps
  obtain ⟨P₀, hmax, hl⟩ := FramedDeformation.FiniteGaloisCompositum.max_l l
  have := hfd
  have := FramedDeformation.FiniteGaloisCompositum.fin_quot N
  let T := {p : W × (G ⧸ Gal N) // ∃ x : G, (x : G ⧸ Gal N) = p.2 ∧
    x • P₀ = (if (Pw p.1).2 then (Pw p.1).1.1 else cw • (Pw p.1).1.1)}
  have : Fintype T := Fintype.ofFinite T
  obtain ⟨g, hgDN, heps, hlam⟩ := gen T (fun t => t.1.1) (fun t => Classical.choose t.2) P₀ N hfd hmax hl
    (fun t => (Classical.choose_spec t.2).2.symm)
  have key : ∀ σ : G, ∃ (t : T) (τ : G), τ ∈ Gal I.D.F ∧ (τ ∈ Gal I.D.L ↔ (Pw t.1.1).2 = true) ∧
      τ * (σ * g * σ⁻¹) * τ⁻¹ = (if (Pw t.1.1).2 then Classical.choose t.2 * g * (Classical.choose t.2)⁻¹
        else cw⁻¹ * (Classical.choose t.2 * g * (Classical.choose t.2)⁻¹) * cw) := by
    intro σ
    have hm : (σ • P₀).IsMaximal := FramedDeformation.FiniteGaloisCompositum.max_smul hmax σ
    have hlσ : (l : Zb) ∈ σ • P₀ := FramedDeformation.FiniteGaloisCompositum.natCast_mem_smul₂ hl σ
    have hno : ¬ PolarisedDeformation.GreenbergWilesCohomology.Out I.D.F I.D.T (σ • P₀) := fun ho => I.top.ok.ell _ hm ho hlσ
    unfold PolarisedDeformation.GreenbergWilesCohomology.Out at hno
    push Not at hno
    obtain ⟨P', hP'T, h, hhF, hh⟩ := hno
    have hlP' : (l : Zb) ∈ P' := FramedDeformation.FiniteGaloisCompositum.natCast_mem_of_mem_smul (σ := h) (hh ▸ hlσ)
    by_cases hhL : h ∈ Gal I.D.L
    · obtain ⟨w, hw, -⟩ := huniq ⟨P', hP'T⟩ true hlP'
      have hx : (h⁻¹ * σ) • P₀ = (if (Pw w).2 then (Pw w).1.1 else cw • (Pw w).1.1) := by
        rw [hw, mul_smul, hh]; simp
      let t : T := ⟨(w, ((h⁻¹ * σ : G) : G ⧸ Gal N)), h⁻¹ * σ, rfl, hx⟩
      have hy := Classical.choose_spec t.2
      have hn : (h⁻¹ * σ)⁻¹ * Classical.choose t.2 ∈ Gal N := QuotientGroup.eq.1 hy.1.symm
      have e1 : Classical.choose t.2 * σ⁻¹ = h⁻¹ * (σ * ((h⁻¹ * σ)⁻¹ * Classical.choose t.2) * σ⁻¹) := by group
      have hs : (Pw t.1.1).2 = true := by simp [t, hw]
      refine ⟨t, Classical.choose t.2 * σ⁻¹, ?_, ?_, ?_⟩
      · rw [e1]; exact mul_mem (inv_mem hhF) (hNF (hnorm σ _ hn))
      · rw [e1]; exact ⟨fun _ => hs, fun _ => mul_mem (inv_mem hhL) (hNL (hnorm σ _ hn))⟩
      · rw [if_pos (α := G) hs]; group
    · obtain ⟨w, hw, -⟩ := huniq ⟨P', hP'T⟩ false hlP'
      have hx : (cw * h⁻¹ * σ) • P₀ = (if (Pw w).2 then (Pw w).1.1 else cw • (Pw w).1.1) := by
        rw [hw, mul_smul, mul_smul, hh]; simp
      let t : T := ⟨(w, ((cw * h⁻¹ * σ : G) : G ⧸ Gal N)), cw * h⁻¹ * σ, rfl, hx⟩
      have hy := Classical.choose_spec t.2
      have hn : (cw * h⁻¹ * σ)⁻¹ * Classical.choose t.2 ∈ Gal N := QuotientGroup.eq.1 hy.1.symm
      have e1 : cw⁻¹ * Classical.choose t.2 * σ⁻¹ =
          h⁻¹ * (σ * ((cw * h⁻¹ * σ)⁻¹ * Classical.choose t.2) * σ⁻¹) := by group
      have hs : (Pw t.1.1).2 = false := by simp [t, hw]
      refine ⟨t, cw⁻¹ * Classical.choose t.2 * σ⁻¹, ?_, ?_, ?_⟩
      · rw [e1]; exact mul_mem (inv_mem hhF) (hNF (hnorm σ _ hn))
      · rw [e1]
        refine ⟨fun hτ => absurd ?_ hhL, fun h' => absurd (hs.symm.trans h') (by decide)⟩
        have k2 : ∀ x y : G, x = y * (x⁻¹ * y)⁻¹ := fun x y => by group
        have := mul_mem (hNL (hnorm σ _ hn)) (inv_mem hτ)
        rwa [← k2] at this
      · rw [if_neg (α := G) (by simp [hs])]; group
  choose tf τf hτF hτL heq using key
  refine ⟨g, ⟨heps, fun k σ a => Classical.choose (hlam (tf σ) k) a, ?_, ?_⟩, ?_⟩
  · intro k σ
    have sp := Classical.choose_spec (hlam (tf σ) k)
    have hγ := (Classical.choose_spec (tf σ).2).2
    have hgD := (Subgroup.mem_inf.1 hgDN).1
    have hgN := (Subgroup.mem_inf.1 hgDN).2
    refine ⟨(Pw (tf σ).1.1).1, τf σ, hτF σ, ?_, ?_⟩
    · rw [heq σ]
      show _ ∈ Dec _ ⊓ Gal _
      by_cases hs : (Pw (tf σ).1.1).2 = true
      · rw [if_pos (α := G) hs]
        have hγ' : Classical.choose (tf σ).2 • P₀ = (Pw (tf σ).1.1).1.1 := hγ.trans (if_pos hs)
        refine Subgroup.mem_inf.2 ⟨?_, hNF (hnorm _ g hgN)⟩
        have := FramedDeformation.FiniteGaloisCompositum.conj_dec hgD (Classical.choose (tf σ).2)
        rw [hγ'] at this
        exact this
      · rw [if_neg (α := G) hs]
        have hγ' : Classical.choose (tf σ).2 • P₀ = cw • (Pw (tf σ).1.1).1.1 := hγ.trans (if_neg hs)
        refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
        · have := FramedDeformation.FiniteGaloisCompositum.conj_dec (FramedDeformation.FiniteGaloisCompositum.conj_dec hgD (Classical.choose (tf σ).2)) cw⁻¹
          rw [inv_inv, hγ', inv_smul_smul] at this
          exact this
        · have := hnorm cw⁻¹ _ (hnorm (Classical.choose (tf σ).2) g hgN)
          rw [inv_inv] at this
          exact hNF this
    · by_cases hs : (Pw (tf σ).1.1).2 = true
      · rw [if_pos ((hτL σ).2 hs), (heq σ).trans (if_pos (α := G) hs)]
        refine Eq.trans ?_ sp.1
        simp only [hs, ↓reduceIte]
        try rfl
      · rw [if_neg (fun h' => hs ((hτL σ).1 h')), (heq σ).trans (if_neg (α := G) hs)]
        refine Eq.trans ?_ sp.1
        simp only [hs, Bool.false_eq_true, ↓reduceIte]
        try rfl
  · intro k σ σ' a a'
    have sp := Classical.choose_spec (hlam (tf σ) k)
    have sp' := Classical.choose_spec (hlam (tf σ') k)
    refine ⟨?_, fun e he hne => sp.2.1 a a' e he hne, ?_⟩
    · intro h0
      have h1 : |(1 : ℤ)| ≤ 2 * ((n₀ * mC : ℕ) : ℤ) + 2 := by
        rw [abs_one]; have := Int.natCast_nonneg (n₀ * mC); linarith
      apply sp.2.1 a a 1 (by exact_mod_cast h1) (Or.inr one_ne_zero)
      simp only at h0 ⊢
      rw [h0]; simp
    · have hr : (∏ b, (Polynomial.X - Polynomial.C (Classical.choose (hlam (tf σ') k) b))).IsRoot
          (Classical.choose (hlam (tf σ') k) a') := by
        simp only [Polynomial.IsRoot.def, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_eq_zero (Finset.mem_univ a') (sub_self _)
      rw [← sp'.1] at hr
      exact sp.2.2 a (tf σ') _ hr
  · intro σ
    have := hnorm σ g (Subgroup.mem_inf.1 hgDN).2
    exact Subgroup.mem_inf.2 ⟨hNL' this, hNK this⟩

end FramedDeformation.GenericStepElement
end
end
section

theorem ChangeOfWeight.GenericElementStatements₂.genericStepElementExists_holds : ChangeOfWeight.GenericElementStatements₂.GenericStepElementExists := FramedDeformation.GenericStepElement.genericStepElementExists_holds₂

end
