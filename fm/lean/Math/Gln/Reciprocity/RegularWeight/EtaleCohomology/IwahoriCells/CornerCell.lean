import Gln.Reciprocity.RegularWeight.EtaleCohomology.IwahoriCells.OperatorLocalisation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing CornerPieceDefinitions PullbackConnectingCompatibility CornerRestrictionConditions CornerPieceInclusions CornerLiftAnnihilation CornerBijectionStep CornerNilpotentKernel CornerDiagramChase
variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem stA6 (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (h2 : AnnihilationTransfer Λ l) (h3 : CollarNilpotence Λ l) (h4 : LimitCellToThickCell Λ l) : CornerAnnihilation Λ l := by
  intro O K _ _ _ _ _ hl hL ν n q B r S hsm hq d i f b hlo hcel
  classical
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by ring⟩
  have hMd := h.md O K hl hL
  have hPB0 : S.X.HasProperBaseChange Λ := hMd.2.1 S.X S.qp
  have hPB : ∀ μ : ModelModification Λ S.X, μ.B.HasProperBaseChange Λ := fun μ => (hMd.2.2.1 S.X μ).1 hPB0
  have hfam : Fam Λ S.U := ⟨hPB0, S.comm⟩
  have hMo := h.mo O K hl hL ν S.X S.J S.Δ
  have hM : M2 Λ S.X S.Δ := hMo.2.1
  have hI : IdentityModificationExists Λ S.X := fun μ => (hMo.2.2.2.1 μ).1
  obtain ⟨-, -, del, hex, hdel⟩ := h.og O K hl hL
  have H10 := (h1 O K hl hL S.X).2.2.2.2.2.2.2.2.2 S.Gn S.U hfam
  have PRE := (h1 O K hl hL S.X).2.2.2.2.2.1
  rw [corner_eq_piece_degreeAboveLocus]
  intro μ s ρ hs hρ z
  obtain ⟨μa, oa, hcut, -⟩ := hMo.1 μ ((Finset.univ.erase i).image fun j => (j, (d j : ℚ))) (by
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨j, _, rfl⟩ := hx
    exact Nat.cast_nonneg _)
  obtain ⟨μ₀, ob, -, hrep⟩ := (h1 O K hl hL S.X).1 ν S.J S.Δ μa
    {OtherDegreeAboveLocus S d i, OtherDegreeNeLocus S d i, DegreeAboveLocus S d i 0, DegreeAboveLocus S d i (1 / 2), DegreeAboveLocus S d i (3 / 4), DegreeBelowLocus S i ((d i : ℚ) + 1 / 4),
      DegreeBelowLocus S i ((d i : ℚ) + 5 / 8)} (by
    intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isCuttable_Fp
    · exact isCuttable_Np
    · exact isCuttable_Fe _
    · exact isCuttable_Fe _
    · exact isCuttable_Fe _
    · exact IsCuttable.dn i _
    · exact IsCuttable.dn i _)
  have hg : Gd d i μ₀ := ⟨fun j hj => (hM μ₀ μa ob).2.2.1 j _ (hcut (j, (d j : ℚ)) (Finset.mem_image_of_mem _ hj)),
    hrep _ (by simp), hrep _ (by simp), hrep _ (by simp), hrep _ (by simp), hrep _ (by simp), hrep _ (by simp),
    hrep _ (by simp)⟩
  obtain ⟨o, -, -⟩ := (hM μa μ oa).2.2.2.2.1 μ₀ ob
  have hs0 := PRE μ₀ μ o s _ hs
  have st0 : (P0 S d i Set.univ (DegreeAboveLocus S d i 0)).IsStablePiece S.U := stable_P0 up_univ (upwardClosed_degreeAboveLocus 0)
  have st3 : (P0 S d i Set.univ (DegreeAboveLocus S d i (3 / 4))).IsStablePiece S.U := stable_P0 up_univ (upwardClosed_degreeAboveLocus _)
  obtain ⟨ρ₀, hρ₀, -⟩ := H10.1 μ₀ (s.pre o.r) _ (b + 1) hs0 st0
  have eq0 := H10.2.1 μ₀ μ o s (s.pre o.r) _ _ (b + 1) ρ ρ₀ hs hs0 (to_P0 subset_rfl subset_rfl) st0 st0 hρ hρ₀
  obtain ⟨s3, hs3⟩ := ex_reps h1 hl hL (a := P0 S d i Set.univ (DegreeAboveLocus S d i (3 / 4))) hg.2.1 hg.2.2.1
    (isRepresentableSet_univ h1 hl hL _) hg.2.2.2.2.2.1
  obtain ⟨ρ3, hρ3, -⟩ := H10.1 μ₀ s3 _ (b + 1) hs3 st3
  have t03 : (P0 S d i Set.univ (DegreeAboveLocus S d i 0)).HasPieceMap (P0 S d i Set.univ (DegreeAboveLocus S d i (3 / 4))) :=
    to_P0 subset_rfl (Fe_subset_of_le (by norm_num))
  have eq03 := H10.2.1 μ₀ μ₀ (idOver hI μ₀) (s.pre o.r) s3 _ _ (b + 1) ρ₀ ρ3 hs0 hs3 t03 st0 st3 hρ₀ hρ3
  simp only [← pieceMap_eq_idOver_pullback hI] at eq03
  obtain ⟨μ₃, o₃, c, ac3, hc, hc2, hg3, hrl, hac3, θ, hθ⟩ :=
    chase h1 h2 h.kl hl hL hM hI hfam hPB del hex hdel hg hs0 hs3 b (o.pul s (s.pre o.r) (b + 1) z)
  have hs3' := PRE μ₃ μ₀ o₃ s3 _ hs3
  have stc : (CollarCutPiece S d i c Set.univ (DegreeAboveLocus S d i (3 / 4))).IsStablePiece S.U := Pc_stable c up_univ (upwardClosed_degreeAboveLocus _)
  obtain ⟨ρc, hρc, -⟩ := H10.1 μ₃ ac3 _ (b + 1) hac3 stc
  obtain ⟨ρ3', hρ3', -⟩ := H10.1 μ₃ (s3.pre o₃.r) _ (b + 1) hs3' st3
  have eqc := H10.2.1 μ₃ μ₃ (idOver hI μ₃) ac3 (s3.pre o₃.r) _ _ (b + 1) ρc ρ3' hac3 hs3' (to_cutPieceBasePiece hc) stc st3 hρc hρ3'
  simp only [← pieceMap_eq_idOver_pullback hI] at eqc
  have eq3 := H10.2.1 μ₃ μ₀ o₃ s3 (s3.pre o₃.r) _ _ (b + 1) ρ3 ρ3' hs3 hs3' (to_P0 subset_rfl subset_rfl) st3 st3
    hρ3 hρ3'
  obtain ⟨m, hm⟩ := klE h1 h2 h3 h4 hl hL hsm hq hfam hlo f (b + 1) hcel hc (by linarith) hg3 hrl μ₃ ac3 ρc hac3 hρc θ
  have k3 : ρ3 (S.u ^ m * f) (dgo Λ μ₀.B (s.pre o.r) s3 (b + 1) (o.pul s (s.pre o.r) (b + 1) z)) = 0 := by
    apply ((hM μ₃ μ₀ o₃).2.2.2.2.2.1 s3 (b + 1)).1
    rw [eq3, ← hθ, ← eqc, hm, map_zero, map_zero]
  rw [← eq03] at k3
  obtain ⟨m', hm'⟩ := corner_map_ker_killed_by_pow h1 h2 h3 hl hL hsm hq hfam hg hs0 hs3 b hρ₀ _ k3
  refine ⟨m' + m, ((hM μ₀ μ o).2.2.2.2.2.1 s (b + 1)).1 ?_⟩
  have e : ρ₀ (S.u ^ (m' + m) * f) = ρ₀ (S.u ^ m') * ρ₀ (S.u ^ m * f) := by rw [← map_mul, pow_add, mul_assoc]
  rw [eq0, map_zero, e]
  exact hm'

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ConjugatedOperatorAction
variable {Λ : Type} [CommRing Λ]

def conjAct {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M']
    (e : M' ≃ₗ[Λ] M) (ρ : R →+* Module.End Λ M') : R →+* Module.End Λ M :=
  (LinearEquiv.conjRingEquiv e).toRingHom.comp ρ

theorem conjAct_apply {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M']
    (e : M' ≃ₗ[Λ] M) (ρ : R →+* Module.End Λ M') (f : R) (z : M) : conjAct e ρ f z = e (ρ f (e.symm z)) := by
  simp [conjAct, LinearEquiv.conjRingEquiv, LinearEquiv.arrowCongrAddEquiv]

theorem kil_conjAct {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M']
    (e : M' ≃ₗ[Λ] M) (ρ : R →+* Module.End Λ M') (u f : R) (h : KillsAfterInverting ρ u f) : KillsAfterInverting (conjAct e ρ) u f := by
  intro z
  obtain ⟨m, hm⟩ := h (e.symm z)
  exact ⟨m, by rw [conjAct_apply, hm, map_zero]⟩

theorem unit_q {l k : ℕ} [hc : Coef Λ l k] {q : ℕ} (hq : ¬ l ∣ q) : IsUnit (q : Λ) := by
  obtain ⟨e⟩ := hc.iso
  have hco : Nat.Coprime q (l ^ k) := Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hc.pr).mpr hq).symm
  have hu : IsUnit (q : ZMod (l ^ k)) := (ZMod.unitOfCoprime q hco).isUnit
  have : ((q : Λ)) = e.symm (q : ZMod (l ^ k)) := by rw [map_natCast]
  rw [this]
  exact hu.map e.symm

open MvPolynomial in
theorem a7_step (h7 : SwapAlgebra Λ) {Gn : Type} [Fintype Gn] [DecidableEq Gn] (i : Gn) (g₁ g₂ : {g // g ≠ i}) (q e : ℕ)
    (a c : ℤ) (Q : MvPolynomial Gn ℤ) (QP : MvPolynomial (Option {g // g ≠ i}) ℤ)
    (halg : ∀ (R : Type 1) [CommRing R] (u : Gn → Rˣ) (t : R), IsUnit (q : R) →
      (u i : R) * t = (a : R) * (u i : R) ^ 2 + (q : R) ^ e * ((u g₁.1 : R) * u g₂.1) →
      Associated (MvPolynomial.aeval (fun g : Option {g // g ≠ i} => g.elim t fun g => (u g.1 : R)) QP)
        (MvPolynomial.aeval (fun g => (u g : R)) Q) ∧
      t ^ 2 - (c : R) * ((u g₁.1 : R) * u g₂.1) ∣ MvPolynomial.aeval (fun g => (u g : R)) Q)
    (hq : IsUnit (q : Λ)) {M M' : Type 1} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M']
    (ρ : MvPolynomial Gn ℤ →+* Module.End Λ M) (ρ' : MvPolynomial (Option {g // g ≠ i}) ℤ →+* Module.End Λ M')
    (Φ : M' ≃ₗ[Λ] M)
    (hU : ∀ g z, Φ (ρ' (X (some g)) z) = ρ (X g.1) (Φ z))
    (hc : ∀ z, Φ.symm (ρ (X i) (Φ (ρ' (X none) z))) = ρ' (X none) (Φ.symm (ρ (X i) (Φ z))))
    (hr : ∀ z, Φ.symm (ρ (X i) (Φ (ρ' (X none) z))) =
      a • Φ.symm (ρ (X i) (ρ (X i) (Φ z))) + ((q : ℤ) ^ e) • ρ' (X (some g₁)) (ρ' (X (some g₂)) z))
    (N : ℕ) (hK : KillsAfterInverting ρ' (∏ g, X (some g)) (QP ^ N * (X none ^ 2 - C c * (X (some g₁) * X (some g₂))) ^ 2)) :
    KillsAfterInverting ρ (∏ g, X g) (Q ^ (N + 2)) := by
  have h1 : ∀ g, conjAct Φ ρ' (X (some g)) = ρ (X g.1) := by
    intro g; ext z; rw [conjAct_apply, hU, LinearEquiv.apply_symm_apply]
  have h2 : ρ (X i) * conjAct Φ ρ' (X none) = conjAct Φ ρ' (X none) * ρ (X i) := by
    ext z
    have := congrArg Φ (hc (Φ.symm z))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
    simpa [Module.End.mul_apply, conjAct_apply] using this
  have h3 : ρ (X i) * conjAct Φ ρ' (X none) =
      ρ (C a * X i ^ 2 + (q : MvPolynomial Gn ℤ) ^ e * (X g₁.1 * X g₂.1)) := by
    ext z
    have := congrArg Φ (hr (Φ.symm z))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, map_add, map_zsmul,
      map_zsmul, LinearEquiv.apply_symm_apply, hU, hU, LinearEquiv.apply_symm_apply] at this
    rw [Module.End.mul_apply, conjAct_apply, this]
    simp [map_add, map_mul, map_pow, Module.End.mul_apply, pow_two, eq_intCast MvPolynomial.C, Module.End.intCast_apply]
    simp only [← Nat.cast_pow, Module.End.natCast_apply, natCast_zsmul]
  exact (h7 Gn i g₁ g₂ q e a c Q QP halg hq M ρ (conjAct Φ ρ') h1 h2 h3 N).2 (kil_conjAct Φ ρ' _ _ hK)

end ConjugatedOperatorAction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def TargetCellGeometricInput : Prop := ForallSwaps l fun _ _ _ _ _ _ _ _ q _ _ S d i w => ∀ b : ℤ,
  ∃ (μ : ModelModification Λ S.X) (s : TruncationPiece μ.B.M) (ρ : MvPolynomial S.Gn ℤ →+* Module.End Λ (HS Λ μ.B s b)),
    μ.Reps s (S.cell₃ fun j => d j + if j = i then 1 else 0) ∧ IsAct S.U μ s b ρ ∧ (Subsingleton (HS Λ μ.B s b) ∨
    ∃ (μP : ModelModification Λ w.XP) (sP : TruncationPiece μP.B.M)
      (ρ' : MvPolynomial (Option {g // g ≠ S.st i}) ℤ →+* Module.End Λ (HS Λ μP.B sP b))
      (Φ : HS Λ μP.B sP b ≃ₗ[Λ] HS Λ μ.B s b), μP.Reps sP w.pe ∧ IsAct w.UP μP sP b ρ' ∧
      (∀ g z, Φ (ρ' (X (some g)) z) = ρ (X g.1) (Φ z)) ∧
      (∀ z, Φ.symm (ρ (X (S.st i)) (Φ (ρ' (X none) z))) = ρ' (X none) (Φ.symm (ρ (X (S.st i)) (Φ z)))) ∧
      ∀ z, Φ.symm (ρ (X (S.st i)) (Φ (ρ' (X none) z))) =
        w.a true • Φ.symm (ρ (X (S.st i)) (ρ (X (S.st i)) (Φ z))) +
          ((q : ℤ) ^ w.b true) • ρ' (X (some w.g₁)) (ρ' (X (some w.g₂)) z))
namespace CellStability₂
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
theorem uP_eq {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} [DecidableEq S.Gn]
    (w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i) : w.uP = ∏ g, X (some g) := by
  unfold DegreeSwap.uP
  convert rfl
theorem cell_piece_stable (S : Sys (K := K) ν n q B r) (d : S.J → ℕ) : (S.cell₃ d).IsStablePiece S.U := by
  intro g y' y hR
  refine ⟨fun ⟨j, hj⟩ => ⟨j, lt_of_lt_of_le hj (S.mono g j y' y hR)⟩, fun hN hF => ⟨?_, fun _ => trivial, fun h => h.elim⟩⟩
  rintro ⟨j, hj⟩
  have e : S.Δ.deg j y = d j := by
    by_contra hne; exact hN ⟨j, hne⟩
  have h1 := S.mono g j y' y hR
  have h2 : S.Δ.deg j y' ≤ d j := by
    by_contra hlt; exact hF ⟨j, by simpa using lt_of_not_ge hlt⟩
  exact hj (le_antisymm h2 (e ▸ h1))
end CellStability₂
theorem stB4_of_geo {k : ℕ} [Coef Λ l k] (h1 : StA1 Λ l) (h7 : SwapAlgebra Λ) (hmd : ModelProperties Λ l) (hg : TargetCellGeometricInput Λ l) : SwapAnnihilationReturn Λ l := by
  intro O K _ _ _ _ _ hl hL ν n q B r S hs hq d i hd hd' w N b hK
  obtain ⟨μ, s, ρ, hs1, hρ, hrest⟩ := hg O K hl hL ν n q B r S hs hq d i hd hd' w b
  have hfam : Fam Λ S.U := ⟨(hmd O K hl hL).2.1 S.X S.qp, S.comm⟩
  refine ((h1 O K hl hL S.X).2.2.2.2.2.2.2.2.2 S.Gn S.U hfam).2.2.1 μ s _ b ρ _ _ hs1 (CellStability₂.cell_piece_stable S _) hρ ?_
  rcases hrest with hsub | ⟨μP, sP, ρ', Φ, hsP, hρ', hU, hc, hr⟩
  · exact fun z => ⟨0, Subsingleton.elim _ _⟩
  classical
  have hK' := hK μP sP ρ' hsP hρ'
  rw [CellStability₂.uP_eq] at hK'
  exact ConjugatedOperatorAction.a7_step h7 (S.st i) w.g₁ w.g₂ q (w.b true) (w.a true) w.c S.Q w.QP (w.alg true) (ConjugatedOperatorAction.unit_q hq)
    ρ ρ' Φ hU hc hr N hK'
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
set_option linter.unusedSectionVars false
namespace CuttableCoverAdmissibility
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem isCuttable_iUnion {ν : TraitValuation O} {A : IntegralModel₂ O K} {J ι : Type} [Fintype ι] (Δ : DegreeFunctions ν A J) (f : ι → Set A.Pt)
    (hf : ∀ a, IsCuttable Δ (f a)) : IsCuttable Δ (⋃ a, f a) := by
  classical
  have : ∀ s : Finset ι, IsCuttable Δ (⋃ a ∈ s, f a) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using IsCuttable.emp
    | insert a s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact IsCuttable.sup (hf a) ih
  simpa using this Finset.univ

theorem isCuttable_gt {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) (j : J) (m : ℕ) :
    IsCuttable Δ {y | (m : ℝ) < Δ.deg j y} := by
  have := IsCuttable.up (Δ := Δ) j (m : ℚ)
  simpa using this

theorem isCuttable_ne {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) (j : J) (m : ℕ) :
    IsCuttable Δ {y | Δ.deg j y ≠ m} := by
  have := IsCuttable.sup (IsCuttable.up (Δ := Δ) j (m : ℚ)) (IsCuttable.dn (Δ := Δ) j (m : ℚ))
  convert this using 1
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_union, Rat.cast_natCast]
  constructor
  · intro h; rcases lt_or_gt_of_ne h with h | h
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact h.ne'
    · exact h.ne

variable {ν : TraitValuation O} {n q : ℕ} {J Gn : Type} [DecidableEq J] [Fintype J]
  {X : IntegralModel₂ O K} {Δ : DegreeFunctions ν X J} {U : Gn → ModelCorrespondence X X} {st : J → Gn} {Y : (J → ℕ) → X.M.Opens} {Q : MvPolynomial Gn ℤ}
  {d : J → ℕ} {i : J} (w : DegreeSwap ν n q X Δ U st Y Q d i)

theorem tF_isCuttable : IsCuttable w.ΔP w.tF := by
  have := isCuttable_iUnion w.ΔP (fun j : {j // j ≠ i} => {y | ((d j.1 : ℕ) : ℝ) < w.ΔP.deg j y}) fun j => isCuttable_gt _ _ _
  convert this using 1
  ext y; simp [DegreeSwap.tF]

theorem tN_isCuttable : IsCuttable w.ΔP w.tN := by
  have := isCuttable_iUnion w.ΔP (fun j : {j // j ≠ i} => {y | w.ΔP.deg j y ≠ d j.1}) fun j => isCuttable_ne _ _ _
  convert this using 1
  ext y; simp [DegreeSwap.tN]

theorem blockCoordinateAssemble_isCuttable (d : J → ℕ) : IsCuttable Δ {y | ∃ j, (d j : ℝ) + ((0 : ℚ) : ℝ) < Δ.deg j y} := by
  have := isCuttable_iUnion Δ (fun j : J => {y | ((d j : ℕ) : ℝ) < Δ.deg j y}) fun j => isCuttable_gt _ _ _
  convert this using 1
  ext y; simp

theorem isCuttable_exists_deg_ne (d : J → ℕ) : IsCuttable Δ {y | ∃ j, Δ.deg j y ≠ d j} := by
  have := isCuttable_iUnion Δ (fun j : J => {y | Δ.deg j y ≠ d j}) fun j => isCuttable_ne _ _ _
  convert this using 1
  ext y; simp

theorem blockCoordinateAssemble_map (y : X.Pt) (hy : ∃ j, (((d j + if j = i then 1 else 0 : ℕ)) : ℝ) + ((0 : ℚ) : ℝ) < Δ.deg j y) :
    y.map w.p.π w.p.ov ∈ w.tF := by
  obtain ⟨j, hj⟩ := hy
  by_cases hji : j = i
  · subst hji
    by_contra hno
    have hle : ∀ j', j' ≠ j → Δ.deg j' y ≤ d j' := by
      intro j' hj'
      by_contra hlt
      exact hno ⟨⟨j', hj'⟩, by rw [w.deg_p]; exact lt_of_not_ge hlt⟩
    have := w.hi y hle
    simp at hj
    linarith
  · refine ⟨⟨j, hji⟩, ?_⟩
    rw [w.deg_p]
    simpa [hji] using hj

theorem red_map_mem_parahoricOpen_of_deg_eq (y : X.Pt) (hy : ∀ j, j ≠ i → Δ.deg j y = d j) : (y.map w.p.π w.p.ov).red.pt ∈ w.YP := by
  rw [w.lim.mem]
  intro j
  rw [w.deg_p]
  exact hy j.1 j.2

theorem map_notMem_tube_union_of_deg_eq (y : X.Pt) (hy : ∀ j, Δ.deg j y = (((d j + if j = i then 1 else 0 : ℕ)) : ℝ)) :
    y.map w.p.π w.p.ov ∉ w.tN ∪ w.pointsReducingIntoZ := by
  have hy' : ∀ j, j ≠ i → Δ.deg j y = d j := fun j hj => by simpa [hj] using hy j
  rintro (⟨j, hj⟩ | hz)
  · apply hj; rw [w.deg_p]; exact hy' j.1 j.2
  · have hY := red_map_mem_parahoricOpen_of_deg_eq w y hy'
    have := (w.Z_iff y hY).mpr (Or.inr (by simpa using hy i))
    exact this hz

theorem pe_stable : w.pe.IsStablePiece w.UP := by
  intro g y' y hR
  refine ⟨fun ⟨j, hj⟩ => ⟨j, lt_of_lt_of_le hj (w.mono g j y' y hR)⟩, fun hN hF => ⟨?_, fun _ => trivial, fun h => h.elim⟩⟩
  have hN1 : ∀ j, w.ΔP.deg j y = d j.1 := fun j => by
    by_contra hne; exact hN (Or.inl ⟨j, hne⟩)
  have hN2 : ∀ j, w.ΔP.deg j y' = d j.1 := fun j => by
    have h1 := w.mono g j y' y hR
    have h2 : w.ΔP.deg j y' ≤ d j.1 := by
      by_contra hlt; exact hF ⟨j, lt_of_not_ge hlt⟩
    exact le_antisymm h2 (hN1 j ▸ h1)
  have hY : y.red.pt ∈ w.YP := (w.lim.mem y).mpr hN1
  have hY' : y'.red.pt ∈ w.YP := (w.lim.mem y').mpr hN2
  rintro (⟨j, hj⟩ | hz)
  · exact hj (hN2 j)
  · exact hN (Or.inr ((w.Z_st g y' y hR hY' hY).mp hz))

theorem adm_cov : AbstractPiece.Adm (fun (yP : w.XP.Pt) (y : X.Pt) => yP = y.map w.p.π w.p.ov) w.pe
    ⟨{y | ∃ j, (((d j + if j = i then 1 else 0 : ℕ)) : ℝ) + ((0 : ℚ) : ℝ) < Δ.deg j y},
      {y | ∃ j, Δ.deg j y ≠ ((d j + if j = i then 1 else 0 : ℕ))}, Set.univ, ∅, fun _ ⟨j, h⟩ => ⟨j, by
        rw [Rat.cast_zero, add_zero] at h; exact h.ne'⟩⟩ := by
  rintro y' y rfl
  refine ⟨blockCoordinateAssemble_map w y, fun hN _ => ⟨map_notMem_tube_union_of_deg_eq w y fun j => ?_, fun _ => trivial, fun h => h.elim⟩⟩
  by_contra hne; exact hN ⟨j, hne⟩

end CuttableCoverAdmissibility
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PointMapFunctoriality
open IntegralModel₂
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem pt_map_id {A : IntegralModel₂ O K} (y : A.Pt) : y.map (𝟙 _) (Category.id_comp _) = y :=
  Subtype.ext (Category.comp_id _)

theorem pt_map_map {A B C : IntegralModel₂ O K} (y : A.Pt) (a : A.M ⟶ B.M) (ha : a ≫ B.f = A.f) (b : B.M ⟶ C.M)
    (hb : b ≫ C.f = B.f) (hab : (a ≫ b) ≫ C.f = A.f) : (y.map a ha).map b hb = y.map (a ≫ b) hab :=
  Subtype.ext (Category.assoc _ _ _)

theorem pt_map_congr {A B : IntegralModel₂ O K} (y : A.Pt) {a a' : A.M ⟶ B.M} (h : a = a') (ha : a ≫ B.f = A.f)
    (ha' : a' ≫ B.f = A.f) : y.map a ha = y.map a' ha' := by subst h; rfl

theorem red_map {A B : IntegralModel₂ O K} (y : A.Pt) (a : A.M ⟶ B.M) (ha : a ≫ B.f = A.f) :
    (y.map a ha).red = y.red.map a ha :=
  Subtype.ext (Category.assoc _ _ _).symm

theorem closedPoint_map_pt {A B : IntegralModel₂ O K} (x : A.SpecialFibrePoints₂) (a : A.M ⟶ B.M) (ha : a ≫ B.f = A.f) :
    (x.map a ha).pt = a x.pt := by
  rfl

theorem closedPoint_map_map {A B C : IntegralModel₂ O K} (x : A.SpecialFibrePoints₂) (a : A.M ⟶ B.M) (ha : a ≫ B.f = A.f) (b : B.M ⟶ C.M)
    (hb : b ≫ C.f = B.f) (hab : (a ≫ b) ≫ C.f = A.f) : (x.map a ha).map b hb = x.map (a ≫ b) hab :=
  Subtype.ext (Category.assoc _ _ _)

theorem closedPoint_map_congr {A B : IntegralModel₂ O K} (x : A.SpecialFibrePoints₂) {a a' : A.M ⟶ B.M} (h : a = a') (ha : a ≫ B.f = A.f)
    (ha' : a' ≫ B.f = A.f) : x.map a ha = x.map a' ha' := by subst h; rfl

theorem red_map_pt {A B : IntegralModel₂ O K} (y : A.Pt) (a : A.M ⟶ B.M) (ha : a ≫ B.f = A.f) :
    (y.map a ha).red.pt = a y.red.pt := by rw [red_map, closedPoint_map_pt]

theorem iso_inj {X Y : SmallScheme₂} (a : X ⟶ Y) (U : Y.Opens) [IsIso (a ∣_ U)] {x₁ x₂ : X}
    (h₁ : a x₁ ∈ U) (h₂ : a x₂ ∈ U) (h : a x₁ = a x₂) : x₁ = x₂ := by
  have hi : Function.Injective (a ∣_ U) := fun p q hpq => by
    have e2 := congrArg (inv (a ∣_ U)) hpq
    rwa [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, IsIso.hom_inv_id] at e2
  rw [morphismRestrict_base] at hi
  exact congrArg Subtype.val (hi (a₁ := ⟨x₁, h₁⟩) (a₂ := ⟨x₂, h₂⟩) (Subtype.ext h))

theorem closedPoint_map_inj_of_mem_isoLocus {A B : IntegralModel₂ O K} (a : B.M ⟶ A.M) (ha : a ≫ A.f = B.f) (U : A.M.Opens) [IsIso (a ∣_ U)]
    (hinj : Function.Injective (SpecialFibrePoints₂.pt : B.SpecialFibrePoints₂ → B.M)) {x₁ x₂ : B.SpecialFibrePoints₂} (h₁ : (x₁.map a ha).pt ∈ U)
    (h : x₁.map a ha = x₂.map a ha) : x₁ = x₂ := by
  have h₂ : (x₂.map a ha).pt ∈ U := h ▸ h₁
  rw [closedPoint_map_pt] at h₁ h₂
  apply hinj
  refine iso_inj a U h₁ h₂ ?_
  rw [← closedPoint_map_pt x₁ a ha, ← closedPoint_map_pt x₂ a ha, h]


theorem rep_sq {Λ : Type} [CommRing Λ] {A A₀ : IntegralModel₂ O K} (p : A.M ⟶ A₀.M) (hp : p ≫ A₀.f = A.f) (μ₀ : ModelModification Λ A₀)
    (μ : ModelModification Λ A) (p' : μ.B.M ⟶ μ₀.B.M) (hp' : p' ≫ μ₀.B.f = μ.B.f) (hsq : p' ≫ μ₀.a = μ.a ≫ p)
    (hsp : p' ⁻¹' μ₀.B.sp = μ.B.sp) {T : Set μ₀.B.M} {S : Set A₀.Pt} (h : μ₀.Rep T S) :
    μ.Rep (p' ⁻¹' T) {y | y.map p hp ∈ S} := by
  refine ⟨h.1.preimage p'.continuous, ?_, fun y => ?_⟩
  · rw [← hsp]; exact Set.preimage_mono h.2.1
  · have e := h.2.2 (y.map p' hp')
    rw [red_map_pt] at e
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [e, pt_map_map _ _ _ _ _ (by rw [Category.assoc, μ₀.ov, hp']),
      pt_map_map _ _ _ _ _ (by rw [Category.assoc, hp, μ.ov])]
    exact Iff.of_eq (congrArg (· ∈ S) (pt_map_congr _ hsq _ _))

theorem exists_closedPoint_map_eq {Λ : Type} [CommRing Λ] (hL : LiftP O K) {A : IntegralModel₂ O K} (μ : ModelModification Λ A)
    (hb : Function.Bijective fun y : μ.B.Pt => y.map μ.a μ.ov) (x : A.SpecialFibrePoints₂) : ∃ x' : μ.B.SpecialFibrePoints₂, x'.map μ.a μ.ov = x := by
  obtain ⟨y, hy, -⟩ := hL A x ⊤ (by simp)
  obtain ⟨y', hy'⟩ := hb.2 y
  exact ⟨y'.red, by rw [← red_map]; exact (congrArg Pt.red hy').trans hy⟩

theorem mapDomain_apply_of {α β : Type*} (f : α → β) (v : α →₀ ℤ) (x : α) (h : ∀ z, f z = f x → z = x) :
    v.mapDomain f (f x) = v x := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single x]
  · simp
  · intro z _ hz; rw [Finsupp.single_apply, if_neg]; exact fun e => hz (h z e)
  · intro hx; simp only [Finsupp.mem_support_iff, not_not] at hx; simp [hx]

theorem red_lift {Λ : Type} [CommRing Λ] {A' A : IntegralModel₂ O K} (γ : ModelCorrespondence A' A) (μ' : ModelModification Λ A') (μ : ModelModification Λ A)
    (G : WeightedCorrespondence μ'.B μ.B) (hG : IsLift γ μ' μ G) (Y' : A'.M.Opens) (Y : A.M.Opens) [IsIso (μ'.a ∣_ Y')]
    (hinj : Function.Injective (SpecialFibrePoints₂.pt : μ'.B.SpecialFibrePoints₂ → μ'.B.M)) (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) (hρ : γ.Red Y' Y ρ)
    (y : μ.B.Pt) (hy : μ.a y.red.pt ∈ Y) (x' : μ'.B.SpecialFibrePoints₂) (hx' : μ'.a x'.pt ∈ Y') :
    ρ (y.red.map μ.a μ.ov) (x'.map μ'.a μ'.ov) = (G.hk (Finsupp.single y 1)).mapDomain Pt.red x' := by
  have h1 := (hρ (y.map μ.a μ.ov) (by rw [red_map_pt]; exact hy)).1 (x'.map μ'.a μ'.ov) (by rw [closedPoint_map_pt]; exact hx')
  rw [red_map] at h1
  rw [h1, ← hG.2.1 y, ← Finsupp.mapDomain_comp]
  have e : (Pt.red ∘ fun y : μ'.B.Pt => y.map μ'.a μ'.ov) = (fun x : μ'.B.SpecialFibrePoints₂ => x.map μ'.a μ'.ov) ∘ Pt.red :=
    funext fun y => red_map y μ'.a μ'.ov
  rw [e, Finsupp.mapDomain_comp]
  refine mapDomain_apply_of _ _ _ fun z hz => (closedPoint_map_inj_of_mem_isoLocus μ'.a μ'.ov Y' hinj (by rw [closedPoint_map_pt]; exact hx') hz.symm).symm

theorem der_lift {Λ : Type} [CommRing Λ] {A' A : IntegralModel₂ O K} (γ : ModelCorrespondence A' A) (μ' : ModelModification Λ A') (μ : ModelModification Λ A)
    (G : WeightedCorrespondence μ'.B μ.B) (hG : IsLift γ μ' μ G) (Y' : A'.M.Opens) (Y : A.M.Opens) [IsIso (μ.a ∣_ Y)]
    (hinj : Function.Injective (SpecialFibrePoints₂.pt : μ.B.SpecialFibrePoints₂ → μ.B.M)) (ρ : A'.SpecialFibrePoints₂ → A.SpecialFibrePoints₂ →₀ ℤ) (hρ : γ.Der Y' Y ρ)
    (y : μ'.B.Pt) (hy : μ'.a y.red.pt ∈ Y') (x : μ.B.SpecialFibrePoints₂) (hx : μ.a x.pt ∈ Y) :
    ρ (y.red.map μ'.a μ'.ov) (x.map μ.a μ.ov) = (G.kh (Finsupp.single y 1)).mapDomain Pt.red x := by
  have h1 := (hρ (y.map μ'.a μ'.ov) (by rw [red_map_pt]; exact hy)).1 (x.map μ.a μ.ov) (by rw [closedPoint_map_pt]; exact hx)
  rw [red_map] at h1
  rw [h1, ← hG.2.2 y, ← Finsupp.mapDomain_comp]
  have e : (Pt.red ∘ fun y : μ.B.Pt => y.map μ.a μ.ov) = (fun x : μ.B.SpecialFibrePoints₂ => x.map μ.a μ.ov) ∘ Pt.red :=
    funext fun y => red_map y μ.a μ.ov
  rw [e, Finsupp.mapDomain_comp]
  refine mapDomain_apply_of _ _ _ fun z hz => (closedPoint_map_inj_of_mem_isoLocus μ.a μ.ov Y hinj (by rw [closedPoint_map_pt]; exact hx) hz.symm).symm

theorem hk_pos {A' A : IntegralModel₂ O K} (γ : ModelCorrespondence A' A) (y : A.Pt) (hfin : {z : γ.C.Pt | z.map γ.c₂ γ.o₂ = y}.Finite)
    (y' : A'.Pt) (h : γ.Rel y' y) : 0 < (γ.hk (Finsupp.single y 1)).mapDomain Pt.red y'.red := by
  classical
  obtain ⟨z₀, h₁, h₂⟩ := h
  have : Fintype {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y} := hfin.fintype
  rw [ModelCorrespondence.hk, Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_fintype, Finsupp.mapDomain_finset_sum,
    Finsupp.finset_sum_apply]
  have hz : (⟨z₀, h₂⟩ : {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y}) ∈ Finset.univ := Finset.mem_univ _
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun z : {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y} =>
    (Finsupp.mapDomain Pt.red (Finsupp.single (z.1.map γ.c₁ γ.o₁) (1 : ℤ))) y'.red) (fun z _ => ?_) hz)
  · simp [Finsupp.mapDomain_single, h₁]
  · simp only [Finsupp.mapDomain_single, Finsupp.single_apply]; split_ifs <;> norm_num

theorem quasiFinite_lift_of_base_counts {Λ : Type} [CommRing Λ] {A' A : IntegralModel₂ O K} (γ : ModelCorrespondence A' A) (μ' : ModelModification Λ A') (μ : ModelModification Λ A)
    (G : WeightedCorrespondence μ'.B μ.B) (hG : IsLift γ μ' μ G) (Y' : A'.M.Opens) (Y : A.M.Opens) [IsIso (μ'.a ∣_ Y')]
    (hinj : Function.Injective (SpecialFibrePoints₂.pt : μ'.B.SpecialFibrePoints₂ → μ'.B.M)) (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) (hρ : γ.Red Y' Y ρ)
    (hfin : ∀ y, {z : γ.C.Pt | z.map γ.c₂ γ.o₂ = y}.Finite) (L' : Set μ'.B.M) (L : Set μ.B.M)
    (hL' : ∀ x ∈ L', μ'.a x ∈ Y') (hL : ∀ x ∈ L, μ.a x ∈ Y) : G.HasFiniteTargets L' L := by
  intro x hx
  let φ : μ'.B.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ := fun x' => x'.map μ'.a μ'.ov
  let s : Set A'.SpecialFibrePoints₂ := {x'' | ρ (x.map μ.a μ.ov) x'' ≠ 0 ∧ x''.pt ∈ Y'}
  have hs : s.Finite := (ρ (x.map μ.a μ.ov)).finite_support.subset fun x'' h => by simpa using h.1
  refine (Set.Finite.preimage (f := φ) ?_ hs).subset ?_
  · intro x₁ h₁ x₂ _ e
    exact closedPoint_map_inj_of_mem_isoLocus μ'.a μ'.ov Y' hinj h₁.2 e
  · rintro x' ⟨hx', y', y, hr, rfl, rfl⟩
    have hr' := hG.1 y' y |>.mp hr
    have hy : (y.map μ.a μ.ov).red.pt ∈ Y := by rw [red_map_pt]; exact hL _ hx
    have hy' : (y'.map μ'.a μ'.ov).red.pt ∈ Y' := by rw [red_map_pt]; exact hL' _ hx'
    have e := (hρ (y.map μ.a μ.ov) hy).1 _ hy'
    have p := hk_pos γ _ (hfin _) _ hr'
    rw [← e] at p
    refine ⟨?_, ?_⟩
    · have : ρ (y.map μ.a μ.ov).red (y'.map μ'.a μ'.ov).red ≠ 0 := p.ne'
      rw [red_map, red_map] at this; exact this
    · show (y'.red.map μ'.a μ'.ov).pt ∈ Y'
      rw [← red_map]; exact hy'

end PointMapFunctoriality
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
set_option linter.unusedSectionVars false
namespace HeckeOperatorCommutation
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem hk_eq_lmapDomain {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (f : A.Pt → A'.Pt) (h : ∀ y, γ.hk (Finsupp.single y 1) = Finsupp.single (f y) 1) :
    γ.hk = Finsupp.lmapDomain ℤ ℤ f := by
  apply Finsupp.lhom_ext'
  intro y
  apply LinearMap.ext_ring
  simp [h]

theorem hecke_comp_comm {Λ : Type} [CommRing Λ] {A A₀ : IntegralModel₂ O K} (p : Cov A A₀) (μ : ModelModification Λ A) (μ₀ : ModelModification Λ A₀) (p' : Cov μ.B μ₀.B)
    (hsq : p'.π ≫ μ₀.a = μ.a ≫ p.π) (γ : WeightedCorrespondence μ₀.B μ.B)
    (hγ : ∀ y, γ.hk (Finsupp.single y 1) = Finsupp.single (y.map p'.π p'.ov) 1)
    (u : ModelCorrespondence A A) (uP : ModelCorrespondence A₀ A₀) (G : WeightedCorrespondence μ.B μ.B) (GP : WeightedCorrespondence μ₀.B μ₀.B) (hG : IsLift u μ μ G) (hGP : IsLift uP μ₀ μ₀ GP)
    (hpc : ∀ y, (u.hk (Finsupp.single y 1)).mapDomain (fun y => y.map p.π p.ov) = uP.hk (Finsupp.single (y.map p.π p.ov) 1))
    (hb₀ : Function.Injective fun y : μ₀.B.Pt => y.map μ₀.a μ₀.ov) :
    GP.hk ∘ₗ γ.hk = γ.hk ∘ₗ G.hk := by
  have hm := hk_eq_lmapDomain γ _ hγ
  apply Finsupp.lhom_ext'
  intro y
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, hγ]
  rw [hm, Finsupp.lmapDomain_apply]
  apply Finsupp.mapDomain_injective hb₀
  rw [hGP.2.1, ← Finsupp.mapDomain_comp]
  have e1 : (y.map p'.π p'.ov).map μ₀.a μ₀.ov = (y.map μ.a μ.ov).map p.π p.ov := by
    rw [PointMapFunctoriality.pt_map_map, PointMapFunctoriality.pt_map_map]
    all_goals first | exact PointMapFunctoriality.pt_map_congr _ hsq _ _ | rw [Category.assoc, p.ov, μ.ov] | rw [Category.assoc, μ₀.ov, p'.ov]
  have e2 : ((fun y : μ₀.B.Pt => y.map μ₀.a μ₀.ov) ∘ fun y : μ.B.Pt => y.map p'.π p'.ov) =
      (fun y : A.Pt => y.map p.π p.ov) ∘ fun y : μ.B.Pt => y.map μ.a μ.ov := by
    funext z
    simp only [Function.comp_apply]
    rw [PointMapFunctoriality.pt_map_map, PointMapFunctoriality.pt_map_map]
    all_goals first | exact PointMapFunctoriality.pt_map_congr _ hsq _ _ | rw [Category.assoc, p.ov, μ.ov] | rw [Category.assoc, μ₀.ov, p'.ov]
  rw [e1, ← hpc, ← hG.2.1, e2, Finsupp.mapDomain_comp]

theorem op_comm {Λ : Type} [CommRing Λ] {l : ℕ} (hoc : OpComp Λ l) (hol : OpLin Λ l) (hoz : OpZero Λ l) [CharZero K]
    (hl : IsUnit (l : O)) (hL : LiftP O K) {A₀ A : IntegralModel₂ O K} (γ : WeightedCorrespondence A₀ A) (G : WeightedCorrespondence A A) (GP : WeightedCorrespondence A₀ A₀)
    (hk : GP.hk ∘ₗ γ.hk = γ.hk ∘ₗ G.hk) (pb₀ : A₀.HasProperBaseChange Λ) (pb : A.HasProperBaseChange Λ) (sP : TruncationPiece A₀.M) (s : TruncationPiece A.M)
    (h1 : γ.Adm sP s) (h2 : G.Adm s s) (h3 : GP.Adm sP sP) (hT : s.t.T ⊆ A.sp) (b : ℤ) (z : HS Λ A₀ sP b) :
    γ.op Λ sP s b (GP.op Λ sP sP b z) = G.op Λ s s b (γ.op Λ sP s b z) := by
  obtain ⟨δ1, -, hδ1, -, hδ1op⟩ := hoc O K hl hL A₀ A₀ A GP γ pb₀ pb₀
  obtain ⟨δ2, -, hδ2, -, hδ2op⟩ := hoc O K hl hL A₀ A A γ G pb₀ pb
  have a1 := hδ1op sP sP s h3 h1
  have a2 := hδ2op sP s s h1 h2
  obtain ⟨δ, -, hδ, hδop⟩ := hol O K hl hL A₀ A δ1 δ2 1 (-1) pb₀
  have a3 := hδop sP s a1.1 a2.1
  have h0 := hoz O K hl hL A₀ A δ pb₀ (by rw [hδ, hδ1, hδ2, hk]; simp) sP s a3.1 hT b
  have := congrArg (fun f => f z) (a3.2 b)
  simp only [h0, a1.2, a2.2, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    one_smul, neg_smul] at this
  exact (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact this.symm))

end HeckeOperatorCommutation
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
set_option linter.unusedSectionVars false
namespace ParahoricModificationData
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}

structure CornerTransportData (Λ : Type) [CommRing Λ] {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J}
    (w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i) (b : ℤ) where
  μ : ModelModification Λ S.X
  s : TruncationPiece μ.B.M
  ρ : MvPolynomial S.Gn ℤ →+* Module.End Λ (HS Λ μ.B s b)
  μP : ModelModification Λ w.XP
  sP : TruncationPiece μP.B.M
  ρ' : MvPolynomial (Option {g // g ≠ S.st i}) ℤ →+* Module.End Λ (HS Λ μP.B sP b)
  p' : Cov μ.B μP.B
  sq : p'.π ≫ μP.a = μ.a ≫ w.p.π
  γ : WeightedCorrespondence μP.B μ.B
  rel : ∀ y y', γ.Rel y y' ↔ y'.map p'.π p'.ov = y
  hk : ∀ y', γ.hk (Finsupp.single y' 1) = Finsupp.single (y'.map p'.π p'.ov) 1
  reps : μ.Reps s (S.cell₃ fun j => d j + if j = i then 1 else 0)
  act : IsAct S.U μ s b ρ
  repsP : μP.Reps sP w.pe
  actP : IsAct w.UP μP sP b ρ'
  fineP : μP.Fine w.ΔP
  isoX : IsIso (μ.a ∣_ S.Y fun j => d j + if j = i then 1 else 0)
  subY : S.Y (fun j => d j + if j = i then 1 else 0) ≤ w.p.π ⁻¹ᵁ w.YP
  repC : ∃ C, μ.Rep C {y | (d i : ℝ) < S.Δ.deg i y}
  hsp : p'.π ⁻¹' μP.B.sp = μ.B.sp

variable {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} {w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i} {b : ℤ}

include h hl hL in
theorem pbP (c : CornerTransportData Λ w b) : c.μP.B.HasProperBaseChange Λ :=
  ((h.md O K hl hL).2.2.1 w.XP c.μP).1 ((h.md O K hl hL).2.1 w.XP w.qp)

include h hl hL in
theorem pbX (c : CornerTransportData Λ w b) : c.μ.B.HasProperBaseChange Λ :=
  ((h.md O K hl hL).2.2.1 S.X c.μ).1 ((h.md O K hl hL).2.1 S.X S.qp)

include h h1 hl hL in
theorem adm_γ (c : CornerTransportData Λ w b) : c.γ.Adm c.sP c.s := by
  refine (h1 O K hl hL S.X).2.2.2.2.2.2.2.2.1 w.XP c.μP c.μ c.γ c.sP c.s w.pe _ c.repsP c.reps _ ?_ (CuttableCoverAdmissibility.adm_cov w)
  intro y' y hR
  rw [(c.rel y' y).mp hR |>.symm, PointMapFunctoriality.pt_map_map, PointMapFunctoriality.pt_map_map]
  · exact PointMapFunctoriality.pt_map_congr _ c.sq _ _
  all_goals first | rw [Category.assoc, w.p.ov, c.μ.ov] | rw [Category.assoc, c.μP.ov, c.p'.ov]

include h h1 hl hL in
theorem hU (c : CornerTransportData Λ w b) (g : {g // g ≠ S.st i}) (z : HS Λ c.μP.B c.sP b) :
    c.γ.op Λ c.sP c.s b (c.ρ' (X (some g)) z) = c.ρ (X g.1) (c.γ.op Λ c.sP c.s b z) := by
  obtain ⟨G, hG1, hG2, hG3, -⟩ := (h.gc O K hl hL).1 S.X S.X (S.U g.1) c.μ c.μ
  obtain ⟨GP, hP1, hP2, hP3, -⟩ := (h.gc O K hl hL).1 w.XP w.XP (w.UP (some g)) c.μP c.μP
  have hGl : IsLift (S.U g.1) c.μ c.μ G := ⟨hG1, hG2, hG3⟩
  have hPl : IsLift (w.UP (some g)) c.μP c.μP GP := ⟨hP1, hP2, hP3⟩
  rw [c.actP (some g) GP hPl, c.act g.1 G hGl]
  have hinj : Function.Injective fun y : c.μP.B.Pt => y.map c.μP.a c.μP.ov :=
    ((h.md O K hl hL).2.2.1 w.XP c.μP).2.1.1
  have a2 : G.Adm c.s c.s := (h1 O K hl hL S.X).2.2.2.2.2.2.2.2.1 S.X c.μ c.μ G c.s c.s _ _ c.reps c.reps _
    (fun y' y hR => (hG1 y' y).mp hR) (CellStability₂.cell_piece_stable S _ g.1)
  have a3 : GP.Adm c.sP c.sP := (h1 O K hl hL w.XP).2.2.2.2.2.2.2.2.1 w.XP c.μP c.μP GP c.sP c.sP _ _ c.repsP c.repsP _
    (fun y' y hR => (hP1 y' y).mp hR) (CuttableCoverAdmissibility.pe_stable w (some g))
  exact HeckeOperatorCommutation.op_comm h.operatorComposition h.ol h.oz hl hL c.γ G GP
    (HeckeOperatorCommutation.hecke_comp_comm w.p c.μ c.μP c.p' c.sq c.γ c.hk _ _ G GP hGl hPl (w.p_comm g) hinj)
    (pbP h hl hL c) (pbX h hl hL c) c.sP c.s (adm_γ h h1 hl hL c) a2 a3 c.reps.2.2.1.2.1 b z

end ParahoricModificationData
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CuttableUnionRepresentatives
open IntegralModel₂
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem isCuttable_iUnion {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {ι : Type} [Fintype ι] {S : ι → Set A.Pt}
    (h : ∀ j, IsCuttable Δ (S j)) : IsCuttable Δ (⋃ j, S j) := by
  classical
  have : ∀ s : Finset ι, IsCuttable Δ (⋃ j ∈ s, S j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using IsCuttable.emp
    | insert a s _ ih => rw [Finset.set_biUnion_insert]; exact IsCuttable.sup (h a) ih
  simpa using this Finset.univ

theorem isCuttable_up {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) (j : J) (m : ℕ) :
    IsCuttable Δ {y | (m : ℝ) < Δ.deg j y} := by
  have := IsCuttable.up (Δ := Δ) j (m : ℚ); simpa using this

theorem isCuttable_dn {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) (j : J) (m : ℕ) :
    IsCuttable Δ {y | Δ.deg j y < m} := by
  have := IsCuttable.dn (Δ := Δ) j (m : ℚ); simpa using this

theorem isCuttable_ne {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) (j : J) (m : ℕ) :
    IsCuttable Δ {y | Δ.deg j y ≠ m} := by
  have e : {y | Δ.deg j y ≠ m} = {y | (m : ℝ) < Δ.deg j y} ∪ {y | Δ.deg j y < m} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_union]; exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim (fun h => h.ne') (fun h => h.ne)⟩
  rw [e]; exact (isCuttable_up Δ j m).sup (isCuttable_dn Δ j m)

theorem sub_of_pts {A : IntegralModel₂ O K} (hd : ∀ T : Set A.M, IsLocallyClosed T → T ⊆ A.sp → T.Nonempty → ∃ y : A.Pt, y.red.pt ∈ T)
    {T U : Set A.M} (hT : IsLocallyClosed T) (hsp : T ⊆ A.sp) (hU : IsOpen U)
    (h : ∀ y : A.Pt, y.red.pt ∈ T → y.red.pt ∈ U) : T ⊆ U := by
  by_contra hn
  obtain ⟨x, hxT, hxU⟩ := Set.not_subset.mp hn
  obtain ⟨y, hy⟩ := hd (T ∩ Uᶜ) (hT.inter hU.isClosed_compl.isLocallyClosed) (Set.inter_subset_left.trans hsp) ⟨x, hxT, hxU⟩
  exact hy.2 (h y hy.1)

theorem rep_eq {Λ : Type} [CommRing Λ] {A : IntegralModel₂ O K}
    (h3 : ∀ (μ : ModelModification Λ A) T T' S S', μ.Rep T S → μ.Rep T' S' → (T ⊆ T' ↔ S ⊆ S') ∧ μ.Rep (T ∪ T') (S ∪ S') ∧
      μ.Rep (T ∩ T') (S ∩ S')) {μ : ModelModification Λ A} {T T' : Set μ.B.M} {S : Set A.Pt} (h : μ.Rep T S) (h' : μ.Rep T' S) : T = T' :=
  subset_antisymm ((h3 μ T T' S S h h').1.2 subset_rfl) ((h3 μ T' T S S h' h).1.2 subset_rfl)

end CuttableUnionRepresentatives
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace ParahoricModificationExistence
variable {Λ : Type} [CommRing Λ] {l : ℕ}
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q : ℕ} {J Gn : Type}
  [DecidableEq J] [Fintype J]
  {X : IntegralModel₂ O K} {Δ : DegreeFunctions ν X J} {U : Gn → ModelCorrespondence X X} {st : J → Gn} {Y : (J → ℕ) → X.M.Opens} {Q : MvPolynomial Gn ℤ}
  {d : J → ℕ} {i : J}

theorem refl_rep_divisor_tube (w : DegreeSwap ν n q X Δ U st Y Q d i) : (ModelModification.refl Λ w.XP).Rep w.Z w.pointsReducingIntoZ := by
  refine ⟨w.clZ, w.Zs.subset_compl_right, fun y => ?_⟩
  show _ ↔ y.map (𝟙 _) (Category.id_comp _) ∈ w.pointsReducingIntoZ
  rw [PointMapFunctoriality.pt_map_id]; rfl

theorem mP_ex (h1 : StA1 Λ l) (hmo : ModEx Λ l) [CharZero K] (hl : IsUnit (l : O)) (hL : LiftP O K)
    (w : DegreeSwap ν n q X Δ U st Y Q d i) :
    ∃ μP : ModelModification Λ w.XP, μP.Fine w.ΔP ∧ (∃ T, μP.Rep T w.tF) ∧ (∃ T, μP.Rep T w.tN) ∧ (∃ T, μP.Rep T w.pointsReducingIntoZ) ∧
      (∃ T, μP.Rep T Set.univ) ∧ ∃ T, μP.Rep T ∅ := by
  classical
  have hM := hmo O K hl hL ν w.XP _ w.ΔP
  obtain ⟨μP, o, hF, hR⟩ := (h1 O K hl hL w.XP).1 ν _ w.ΔP (ModelModification.refl Λ w.XP) {w.tF, w.tN} (by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact CuttableCoverAdmissibility.tF_isCuttable w
    · exact CuttableCoverAdmissibility.tN_isCuttable w)
  refine ⟨μP, hF hM.2.2.2.2.1, hR _ (by simp), hR _ (by simp), ⟨_, (hM.2.1 μP _ o).2.2.2.1 _ _ (refl_rep_divisor_tube w)⟩,
    ⟨_, ((h1 O K hl hL w.XP).2.2.2.1 μP).2⟩, ⟨_, ((h1 O K hl hL w.XP).2.2.2.1 μP).1⟩⟩

end ParahoricModificationExistence
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace SmoothLimitRepresentative
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {J : Type}

theorem gen_sub {A : IntegralModel₂ O K} (μ : ModelModification Λ A) {Y : A.M.Opens} (hY : Set.range A.g ⊆ Y) :
    Set.range μ.B.g ⊆ μ.a ⁻¹' (Y : Set A.M) := by
  rintro _ ⟨z, rfl⟩
  show μ.a (μ.B.g z) ∈ Y
  rw [← Scheme.Hom.comp_apply, ← μ.w, Scheme.Hom.comp_apply]
  exact hY ⟨_, rfl⟩

theorem rep_lim {A : IntegralModel₂ O K} (μ : ModelModification Λ A) {Δ : DegreeFunctions ν A J} {n : ℕ} {d : J → ℕ} {Y : A.M.Opens} (hY : Δ.Lim n d Y) :
    μ.Rep (μ.a ⁻¹' (Y : Set A.M))ᶜ {y | ¬ ∀ j, Δ.deg j y = d j} := by
  refine ⟨(Y.2.preimage μ.a.continuous).isClosed_compl, fun x hx => fun hg => hx (gen_sub μ hY.gen hg), fun y => ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [← PointMapFunctoriality.red_map_pt y μ.a μ.ov]
  exact not_congr (hY.mem _)

theorem smooth_pre {A : IntegralModel₂ O K} (μ : ModelModification Λ A) {Δ : DegreeFunctions ν A J} {n : ℕ} {d : J → ℕ} {Y : A.M.Opens} (hY : Δ.Lim n d Y)
    [IsIso (μ.a ∣_ Y)] : Smooth ((μ.a ⁻¹ᵁ Y).ι ≫ μ.B.f) := by
  have := hY.sm
  have : Smooth (Y.ι ≫ A.f) := SmoothOfRelativeDimension.smooth n _
  have e : (μ.a ⁻¹ᵁ Y).ι ≫ μ.B.f = (μ.a ∣_ Y) ≫ Y.ι ≫ A.f := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, μ.ov]
  rw [e]; infer_instance

theorem isLimitPiece_of_offSet_superset {A : IntegralModel₂ O K} (μ : ModelModification Λ A) {Δ : DegreeFunctions ν A J} {n : ℕ} {d : J → ℕ} {Y : A.M.Opens} (hY : Δ.Lim n d Y)
    [IsIso (μ.a ∣_ Y)]
    (h3 : ∀ T T' S S', μ.Rep T S → μ.Rep T' S' → (T ⊆ T' ↔ S ⊆ S') ∧ μ.Rep (T ∪ T') (S ∪ S') ∧ μ.Rep (T ∩ T') (S ∩ S'))
    (s : TruncationPiece μ.B.M) (a : AbstractPiece A.Pt) (hs : μ.Reps s a) (hN : {y | ¬ ∀ j, Δ.deg j y = d j} ⊆ a.N) :
    IsSmoothLocusPiece μ.B s ∧ (s.Y : Set μ.B.M) ⊆ μ.a ⁻¹ᵁ Y := by
  have hYs : (s.Y : Set μ.B.M) ⊆ μ.a ⁻¹ᵁ Y := by
    have := (h3 _ _ _ _ (rep_lim μ hY) hs.2.1).1.mpr hN
    exact fun x hx => by_contra fun h => (this h) hx
  refine ⟨⟨hs.1.2.1, fun x hx => by_contra fun h => hx (hs.2.1.2.1 h), hs.2.2.1.2.1, μ.a ⁻¹ᵁ Y, smooth_pre μ hY,
    fun x hx => hYs hx.1⟩, hYs⟩

end SmoothLimitRepresentative
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
set_option linter.unusedSectionVars false
namespace ParahoricDataExistence
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
variable {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J}

include h hl hL in
theorem cellOpen_succ_le_preimage_parahoricOpen (hd' : (fun j => d j + if j = i then 1 else 0) ∈ S.Cl) (w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i) :
    S.Y (fun j => d j + if j = i then 1 else 0) ≤ w.p.π ⁻¹ᵁ w.YP := by
  intro x hx
  by_cases hs : x ∈ S.X.sp
  · have hlc : IsLocallyClosed ((S.Y (fun j => d j + if j = i then 1 else 0) : Set S.X.M) ∩ S.X.sp) :=
      ⟨_, _, (S.Y _).2, S.X.isClosed_sp₂, rfl⟩
    have := CuttableUnionRepresentatives.sub_of_pts ((h.md O K hl hL).1 S.X).2.2.2.2.2.2.2.2 hlc Set.inter_subset_right
      ((w.YP.2).preimage w.p.π.base.hom.continuous) ?_ ⟨hx, hs⟩
    · exact this
    intro y hy
    have hm := ((S.lim _ hd').mem y).mp hy.1
    have := CuttableCoverAdmissibility.red_map_mem_parahoricOpen_of_deg_eq w y fun j hj => by simpa [hj] using hm j
    rw [PointMapFunctoriality.red_map_pt] at this
    exact this
  · simp only [IntegralModel₂.sp, Set.mem_compl_iff, not_not] at hs
    obtain ⟨z, rfl⟩ := hs
    show w.p.π (S.X.g z) ∈ w.YP
    have e : w.p.π (S.X.g z) = w.XP.g (w.p.d z) := by
      rw [← Scheme.Hom.comp_apply, ← w.p.w, Scheme.Hom.comp_apply]
    rw [e]
    exact w.lim.gen ⟨_, rfl⟩

include h hl hL in
theorem nonempty_parahoricModificationData (h1 : StA1 Λ l) (hd' : (fun j => d j + if j = i then 1 else 0) ∈ S.Cl)
    (w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i) (b : ℤ) : Nonempty (ParahoricModificationData.CornerTransportData Λ w b) := by
  classical
  have A1X := h1 O K hl hL S.X
  have A1P := h1 O K hl hL w.XP
  have MO := h.mo O K hl hL ν S.X S.J S.Δ
  obtain ⟨μP, hfP, ⟨TF, hTF⟩, ⟨TN, hTN⟩, ⟨TZ, hTZ⟩, ⟨Tu, hTu⟩, ⟨Te, hTe⟩⟩ := ParahoricModificationExistence.mP_ex h1 h.mo hl hL w
  have hTNZ := (A1P.2.2.1 μP _ _ _ _ hTN hTZ).2.1
  obtain ⟨sP, hsP⟩ := A1P.2.1 μP w.pe ⟨TF, hTF⟩ ⟨_, hTNZ⟩ ⟨Tu, hTu⟩ ⟨Te, hTe⟩
  have famP : Fam Λ w.UP := ⟨(h.md O K hl hL).2.1 w.XP w.qp, w.comm⟩
  obtain ⟨ρ', hρ', -⟩ := (A1P.2.2.2.2.2.2.2.2.2 _ w.UP famP).1 μP sP w.pe b hsP (CuttableCoverAdmissibility.pe_stable w)
  obtain ⟨μ₁, o₁, hf₁, hr₁⟩ := A1X.1 ν S.J S.Δ (ModelModification.refl Λ S.X)
    {(S.cell₃ fun j => d j + if j = i then 1 else 0).F, (S.cell₃ fun j => d j + if j = i then 1 else 0).N,
      {y | (d i : ℝ) < S.Δ.deg i y}} (by
      intro T hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl
      · exact CuttableCoverAdmissibility.blockCoordinateAssemble_isCuttable _
      · exact CuttableCoverAdmissibility.isCuttable_exists_deg_ne _
      · exact CuttableCoverAdmissibility.isCuttable_gt _ _ _)
  have fine₁ := hf₁ MO.2.2.2.2.1
  obtain ⟨μ', o', p', hsq, hiso⟩ := MO.2.2.2.2.2.2 w.XP w.p μP μ₁
  have pull : ∀ T Sx, μ₁.Rep T Sx → μ'.Rep (o'.r ⁻¹' T) Sx := fun T Sx hT => (MO.2.1 μ' μ₁ o').2.2.2.1 T Sx hT
  obtain ⟨TF1, hTF1⟩ := hr₁ (S.cell₃ fun j => d j + if j = i then 1 else 0).F (by simp)
  obtain ⟨TN1, hTN1⟩ := hr₁ (S.cell₃ fun j => d j + if j = i then 1 else 0).N (by simp)
  obtain ⟨TC1, hTC1⟩ := hr₁ {y | (d i : ℝ) < S.Δ.deg i y} (by simp)
  obtain ⟨s, hs⟩ := A1X.2.1 μ' _ ⟨_, pull _ _ hTF1⟩ ⟨_, pull _ _ hTN1⟩ ⟨_, (A1X.2.2.2.1 μ').2⟩ ⟨_, (A1X.2.2.2.1 μ').1⟩
  have famX : Fam Λ S.U := ⟨(h.md O K hl hL).2.1 S.X S.qp, S.comm⟩
  obtain ⟨ρ, hρ, -⟩ := (A1X.2.2.2.2.2.2.2.2.2 _ S.U famX).1 μ' s _ b hs (CellStability₂.cell_piece_stable S _)
  obtain ⟨γ₀, hγ₀r, hγ₀k, -⟩ := (h.gc O K hl hL).2.1 μ'.B μP.B p'
  obtain ⟨γ, hγr, hγk, -⟩ := (h.gc O K hl hL).1 μP.B μ'.B γ₀ (ModelModification.refl Λ μP.B) (ModelModification.refl Λ μ'.B)
  have hY := cellOpen_succ_le_preimage_parahoricOpen h hl hL hd' w
  have : IsIso (μP.a ∣_ w.YP) := hfP n _ _ w.lim
  have : IsIso (μ₁.a ∣_ S.Y fun j => d j + if j = i then 1 else 0) := fine₁ n _ _ (S.lim _ hd')
  exact ⟨{
    μ := μ', s := s, ρ := ρ, μP := μP, sP := sP, ρ' := ρ', p' := p', sq := hsq, γ := γ
    rel := fun y y' => (hγr y y').trans ((hγ₀r _ _).trans (by
      constructor <;> intro e <;> apply Subtype.ext <;> have e' := congrArg Subtype.val e <;>
        simpa [IntegralModel₂.Pt.map, ModelModification.refl] using e'))
    hk := fun y' => by
      have e1 : (fun y : μP.B.Pt => y.map (ModelModification.refl Λ μP.B).a (ModelModification.refl Λ μP.B).ov) = id :=
        funext fun y => Subtype.ext (Category.comp_id _)
      have := hγk y'
      erw [e1, Finsupp.mapDomain_id, hγ₀k] at this
      refine this.trans ?_
      congr 1
    reps := hs, act := hρ, repsP := hsP, actP := hρ', fineP := hfP
    isoX := hiso _ _ hY inferInstance inferInstance
    subY := hY
    repC := ⟨_, pull _ _ hTC1⟩
    hsp := (((h.md O K hl hL).2.2.2.1 μ'.B μP.B p'.π p'.d p'.w).2 p'.ov).2 }⟩

end ParahoricDataExistence
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
set_option linter.unusedSectionVars false
namespace DegreeLocusLimit
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
variable {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} {w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i} {b : ℤ}

include h hl hL in
theorem dgo_id (A : IntegralModel₂ O K) (s : TruncationPiece A.M) (b : ℤ) : dgo Λ A s s b = LinearMap.id := by
  have hB : Bdd (A.Ψ Λ) := ((h.md O K hl hL).1 A).2.2.2.1.bdd (bounded_single₂ _)
  ext z
  simp only [dgo, h.pc.id s hB, LinearMap.id_apply]
  exact DerivedArrowOver.id_act_c3 z

theorem le_self {X : SmallScheme₂} (s : TruncationPiece X) : s.TruncationPieceLeOver (𝟙 X) s := fun _ => ⟨id, fun hy _ => ⟨hy, id, id⟩⟩

include h h1 hl hL in
theorem parahoricModification_isLimitPiece (hd' : (fun j => d j + if j = i then 1 else 0) ∈ S.Cl) (c : ParahoricModificationData.CornerTransportData Λ w b) :
    IsSmoothLocusPiece c.μ.B c.s ∧ (c.s.Y : Set c.μ.B.M) ⊆ c.μ.a ⁻¹ᵁ S.Y (fun j => d j + if j = i then 1 else 0) := by
  have := c.isoX
  exact SmoothLimitRepresentative.isLimitPiece_of_offSet_superset c.μ (S.lim _ hd') ((h1 O K hl hL S.X).2.2.1 c.μ) c.s _ c.reps fun y hy => by
    simp only [Set.mem_setOf_eq, not_forall] at hy
    exact hy

include h h1 hl hL in
theorem deg_sub (hd' : (fun j => d j + if j = i then 1 else 0) ∈ S.Cl) (c : ParahoricModificationData.CornerTransportData Λ w b)
    (hE : IsEmpty c.μ.B.SpecialFibrePoints₂) : Subsingleton (HS Λ c.μ.B c.s b) := by
  obtain ⟨Rl, r1, -, -, r4, -⟩ := h.rl O K hl hL
  obtain ⟨δ, -, -, hδop⟩ := (h.og O K hl hL).1 c.μ.B
  have hlim := parahoricModification_isLimitPiece h h1 hl hL hd' c
  have hadm : δ.Adm c.s c.s := ((hδop c.s c.s).1).mpr (le_self c.s)
  have hR := r1 c.μ.B c.μ.B δ c.s c.s (fun _ => 0) (ParahoricModificationData.pbX h hl hL c) hlim.1 hlim.1 hadm
    (fun x => hE.elim x) (fun y => hE.elim y.red)
  have hz := r4 _ _ _ _ _ _ hR (fun x => hE.elim x) b
  rw [(hδop c.s c.s).2 (le_self c.s) b, dgo_id h hl hL] at hz
  constructor
  intro x y
  have hx := congrArg (fun f => f x) hz
  have hy := congrArg (fun f => f y) hz
  simp only [LinearMap.id_apply, LinearMap.zero_apply] at hx hy
  rw [hx, hy]

end DegreeLocusLimit
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
set_option linter.unusedSectionVars false
namespace LocusPointBijection
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}

theorem mem_L {A : IntegralModel₂ O K} {μ : ModelModification Λ A} {s : TruncationPiece μ.B.M} {a : AbstractPiece A.Pt} (hs : μ.Reps s a) (y : μ.B.Pt) :
    y.red.pt ∈ s.L ↔ y.map μ.a μ.ov ∉ a.N ∧ y.map μ.a μ.ov ∈ a.T ∧ y.map μ.a μ.ov ∉ a.T' := by
  have h2 := hs.2.1.2.2 y
  have h3 := hs.2.2.1.2.2 y
  have h4 := hs.2.2.2.2.2 y
  show y.red.pt ∈ (s.Y : Set μ.B.M) ∧ (y.red.pt ∈ s.t.T ∧ y.red.pt ∉ s.t.T') ↔ _
  rw [← h3, ← h4, ← h2, Set.mem_compl_iff, not_not]

variable {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} {w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i} {b : ℤ}

include hL in
theorem lift {A : IntegralModel₂ O K} (x : A.SpecialFibrePoints₂) : ∃ y : A.Pt, y.red = x := by
  obtain ⟨y, hy, -⟩ := hL A x ⊤ (by simp)
  exact ⟨y, hy⟩

include hL in
theorem mem_parahoricLocus_iff (c : ParahoricModificationData.CornerTransportData Λ w b) (x : c.μP.B.SpecialFibrePoints₂) :
    x.pt ∈ c.sP.L ↔ (x.map c.μP.a c.μP.ov).pt ∈ w.YP ∧ (x.map c.μP.a c.μP.ov).pt ∉ w.Z := by
  obtain ⟨y, rfl⟩ := lift hL x
  rw [mem_L c.repsP y, ← PointMapFunctoriality.red_map, w.lim.mem]
  simp only [DegreeSwap.pe, DegreeSwap.tN, DegreeSwap.pointsReducingIntoZ, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, Set.mem_empty_iff_false,
    not_false_eq_true, and_true, not_or, not_exists, not_not, true_and]

include hL in
theorem mem_locus_iff_map_mem_stratum (hd' : (fun j => d j + if j = i then 1 else 0) ∈ S.Cl) (c : ParahoricModificationData.CornerTransportData Λ w b) (x : c.μ.B.SpecialFibrePoints₂) :
    x.pt ∈ c.s.L ↔ (x.map c.μ.a c.μ.ov).pt ∈ S.Y (fun j => d j + if j = i then 1 else 0) := by
  obtain ⟨y, rfl⟩ := lift hL x
  rw [mem_L c.reps y, ← PointMapFunctoriality.red_map, (S.lim _ hd').mem]
  simp only [Sys.cell₃, Set.mem_setOf_eq, Set.mem_univ, Set.mem_empty_iff_false, not_false_eq_true, and_true,
    not_exists, not_not, true_and]

theorem yd (S : Sys (K := K) ν n q B r) (d : S.J → ℕ) (i : S.J) :
    S.Y (fun j => d j + if (true = true ∧ j = i) then 1 else 0) = S.Y (fun j => d j + if j = i then 1 else 0) := by
  simp

include hL in
theorem x_map (hd' : (fun j => d j + if j = i then 1 else 0) ∈ S.Cl) (x₁ : S.X.SpecialFibrePoints₂)
    (hx : x₁.pt ∈ S.Y (fun j => d j + if j = i then 1 else 0)) :
    (x₁.map w.p.π w.p.ov).pt ∈ w.YP ∧ (x₁.map w.p.π w.p.ov).pt ∉ w.Z := by
  obtain ⟨y, rfl⟩ := lift hL x₁
  have hm := ((S.lim _ hd').mem y).mp hx
  have hY := CuttableCoverAdmissibility.red_map_mem_parahoricOpen_of_deg_eq w y fun j hj => by simpa [hj] using hm j
  rw [← PointMapFunctoriality.red_map]
  exact ⟨hY, (w.Z_iff y hY).mpr (Or.inr (by simpa using hm i))⟩

theorem parahoricModification_closedPoint_map_comm (c : ParahoricModificationData.CornerTransportData Λ w b) (x : c.μ.B.SpecialFibrePoints₂) :
    (x.map c.p'.π c.p'.ov).map c.μP.a c.μP.ov = (x.map c.μ.a c.μ.ov).map w.p.π w.p.ov := by
  rw [PointMapFunctoriality.closedPoint_map_map, PointMapFunctoriality.closedPoint_map_map]
  · exact PointMapFunctoriality.closedPoint_map_congr _ c.sq _ _
  all_goals first | rw [Category.assoc, w.p.ov, c.μ.ov] | rw [Category.assoc, c.μP.ov, c.p'.ov]

include h hl hL in
theorem parahoric_closedPoint_map_inj (c : ParahoricModificationData.CornerTransportData Λ w b) {x₁ x₂ : c.μP.B.SpecialFibrePoints₂} (h₁ : x₁.pt ∈ c.sP.L)
    (he : x₁.map c.μP.a c.μP.ov = x₂.map c.μP.a c.μP.ov) : x₁ = x₂ := by
  have : IsIso (c.μP.a ∣_ w.YP) := c.fineP n _ _ w.lim
  exact PointMapFunctoriality.closedPoint_map_inj_of_mem_isoLocus c.μP.a c.μP.ov w.YP ((h.md O K hl hL).1 c.μP.B).2.2.2.2.2.1 ((mem_parahoricLocus_iff hL c x₁).mp h₁).1 he

include h hl hL in
theorem iwahori_closedPoint_map_inj (hd' : (fun j => d j + if j = i then 1 else 0) ∈ S.Cl) (c : ParahoricModificationData.CornerTransportData Λ w b) {x₁ x₂ : c.μ.B.SpecialFibrePoints₂}
    (h₁ : x₁.pt ∈ c.s.L) (he : x₁.map c.μ.a c.μ.ov = x₂.map c.μ.a c.μ.ov) : x₁ = x₂ := by
  have := c.isoX
  exact PointMapFunctoriality.closedPoint_map_inj_of_mem_isoLocus c.μ.a c.μ.ov _ ((h.md O K hl hL).1 c.μ.B).2.2.2.2.2.1 ((mem_locus_iff_map_mem_stratum hL hd' c x₁).mp h₁) he

include hL in
theorem cover_map_mem_locallyClosed (hd' : (fun j => d j + if j = i then 1 else 0) ∈ S.Cl) (c : ParahoricModificationData.CornerTransportData Λ w b) {x : c.μ.B.SpecialFibrePoints₂}
    (hx : x.pt ∈ c.s.L) : (x.map c.p'.π c.p'.ov).pt ∈ c.sP.L := by
  rw [mem_parahoricLocus_iff hL c, parahoricModification_closedPoint_map_comm c]
  exact x_map (w := w) hL hd' _ ((mem_locus_iff_map_mem_stratum hL hd' c x).mp hx)

include h hl hL in
theorem cover_map_inj_of_mem_locallyClosed (hd' : (fun j => d j + if j = i then 1 else 0) ∈ S.Cl) (c : ParahoricModificationData.CornerTransportData Λ w b) {x₁ x₂ : c.μ.B.SpecialFibrePoints₂}
    (h₁ : x₁.pt ∈ c.s.L) (h₂ : x₂.pt ∈ c.s.L) (he : x₁.map c.p'.π c.p'.ov = x₂.map c.p'.π c.p'.ov) : x₁ = x₂ := by
  have m₁ := (mem_locus_iff_map_mem_stratum hL hd' c x₁).mp h₁
  have m₂ := (mem_locus_iff_map_mem_stratum hL hd' c x₂).mp h₂
  have e₁ := x_map (w := w) hL hd' _ m₁
  obtain ⟨x', -, hu⟩ := w.bij true _ e₁.1 e₁.2
  rw [← yd] at m₁ m₂
  have a₁ := hu _ ⟨m₁, rfl⟩
  have a₂ := hu _ ⟨m₂, by rw [← parahoricModification_closedPoint_map_comm, ← parahoricModification_closedPoint_map_comm, he]⟩
  exact iwahori_closedPoint_map_inj h hl hL hd' c h₁ (a₁.trans a₂.symm)

include h hl hL in
theorem exists_cover_map_eq_of_mem_locallyClosed (hd' : (fun j => d j + if j = i then 1 else 0) ∈ S.Cl) (c : ParahoricModificationData.CornerTransportData Λ w b) {x : c.μP.B.SpecialFibrePoints₂}
    (hx : x.pt ∈ c.sP.L) : ∃ x' : c.μ.B.SpecialFibrePoints₂, x'.pt ∈ c.s.L ∧ x'.map c.p'.π c.p'.ov = x := by
  have m := (mem_parahoricLocus_iff hL c x).mp hx
  obtain ⟨x₁, ⟨hx₁, he⟩, -⟩ := w.bij true _ m.1 m.2
  rw [yd] at hx₁
  obtain ⟨x', rfl⟩ := PointMapFunctoriality.exists_closedPoint_map_eq hL c.μ ((h.md O K hl hL).2.2.1 S.X c.μ).2.1 x₁
  have hx' : x'.pt ∈ c.s.L := (mem_locus_iff_map_mem_stratum hL hd' c x').mpr hx₁
  refine ⟨x', hx', parahoric_closedPoint_map_inj h hl hL c (cover_map_mem_locallyClosed hL hd' c hx') ?_⟩
  rw [parahoricModification_closedPoint_map_comm, he]

end LocusPointBijection
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
set_option linter.unusedSectionVars false
namespace CoverClosedPointInverse
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
variable {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} {w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i} {b : ℤ}

theorem repPull (c : ParahoricModificationData.CornerTransportData Λ w b) {T : Set c.μP.B.M} {Sx : Set w.XP.Pt} (hT : c.μP.Rep T Sx) :
    c.μ.Rep (c.p'.π ⁻¹' T) {y | y.map w.p.π w.p.ov ∈ Sx} :=
  PointMapFunctoriality.rep_sq w.p.π w.p.ov c.μP c.μ c.p'.π c.p'.ov c.sq c.hsp hT

include h1 hl hL in
theorem sF (c : ParahoricModificationData.CornerTransportData Λ w b) : c.s.F = c.p'.π ⁻¹' c.sP.F := by
  refine CuttableUnionRepresentatives.rep_eq (h1 O K hl hL S.X).2.2.1 c.reps.1 ?_
  have := repPull c c.repsP.1
  convert this using 1
  ext y
  constructor
  · exact CuttableCoverAdmissibility.blockCoordinateAssemble_map w y
  · rintro ⟨j, hj⟩
    refine ⟨j.1, ?_⟩
    rw [w.deg_p] at hj
    simpa [j.2] using hj

include h1 hl hL in
theorem sYc (c : ParahoricModificationData.CornerTransportData Λ w b) : c.p'.π ⁻¹' (c.sP.Y : Set c.μP.B.M)ᶜ ⊆ (c.s.Y : Set c.μ.B.M)ᶜ := by
  refine ((h1 O K hl hL S.X).2.2.1 c.μ _ _ _ _ (repPull c c.repsP.2.1) c.reps.2.1).1.mpr ?_
  intro y hy
  by_contra hN
  refine CuttableCoverAdmissibility.map_notMem_tube_union_of_deg_eq w y (fun j => ?_) hy
  by_contra hne; exact hN ⟨j, hne⟩

include h1 hl hL in
theorem sY (c : ParahoricModificationData.CornerTransportData Λ w b) : c.s.Y ≤ c.p'.π ⁻¹ᵁ c.sP.Y := by
  intro x hx
  by_contra hn
  exact sYc h1 hl hL c hn hx

include h1 hl hL in
theorem tT (c : ParahoricModificationData.CornerTransportData Λ w b) : c.s.t.T = c.μ.B.sp ∧ c.s.t.T' = ∅ ∧ c.sP.t.T = c.μP.B.sp ∧ c.sP.t.T' = ∅ :=
  ⟨CuttableUnionRepresentatives.rep_eq (h1 O K hl hL S.X).2.2.1 c.reps.2.2.1 ((h1 O K hl hL S.X).2.2.2.1 c.μ).2,
    CuttableUnionRepresentatives.rep_eq (h1 O K hl hL S.X).2.2.1 c.reps.2.2.2 ((h1 O K hl hL S.X).2.2.2.1 c.μ).1,
    CuttableUnionRepresentatives.rep_eq (h1 O K hl hL w.XP).2.2.1 c.repsP.2.2.1 ((h1 O K hl hL w.XP).2.2.2.1 c.μP).2,
    CuttableUnionRepresentatives.rep_eq (h1 O K hl hL w.XP).2.2.1 c.repsP.2.2.2 ((h1 O K hl hL w.XP).2.2.2.1 c.μP).1⟩

include h1 hl hL in
theorem le (c : ParahoricModificationData.CornerTransportData Λ w b) : c.s.TruncationPieceLeOver c.p'.π c.sP := by
  obtain ⟨e1, e2, e3, e4⟩ := tT h1 hl hL c
  intro y
  refine ⟨fun hy => ?_, fun hy _ => ⟨sY h1 hl hL c hy, fun hT => ?_, fun hT => ?_⟩⟩
  · rw [sF h1 hl hL c] at hy; exact hy
  · rw [e3, ← Set.mem_preimage, c.hsp, ← e1]; exact hT
  · rw [e2] at hT; exact hT.elim

include h1 hl hL in
theorem preimage_inter_closure_subset (c : ParahoricModificationData.CornerTransportData Λ w b) : c.p'.π ⁻¹' (c.sP.Y : Set c.μP.B.M) ∩ closure c.s.L ⊆ c.s.L := by
  obtain ⟨e1, e2, -, -⟩ := tT h1 hl hL c
  obtain ⟨C, hC⟩ := c.repC
  have h3 := (h1 O K hl hL S.X).2.2.1 c.μ
  have hU := (h3 _ _ _ _ hC c.reps.2.1).2.1
  have hI := (h3 _ _ _ _ hC c.reps.2.1).2.2
  have hsp := ((h1 O K hl hL S.X).2.2.2.1 c.μ).2
  have k1 : c.μ.B.sp ⊆ C ∪ (c.s.Y : Set c.μ.B.M)ᶜ := (h3 _ _ _ _ hsp hU).1.mpr fun y _ => by
    by_cases hN : ∃ j, S.Δ.deg j y ≠ ((d j + if j = i then 1 else 0 : ℕ) : ℝ)
    · exact Or.inr hN
    · left
      simp only [not_exists, not_not] at hN
      have := hN i
      simp at this
      show (d i : ℝ) < S.Δ.deg i y
      linarith
  have k2 : C ∩ (c.s.Y : Set c.μ.B.M)ᶜ ⊆ c.p'.π ⁻¹' (c.sP.Y : Set c.μP.B.M)ᶜ :=
    (h3 _ _ _ _ hI (repPull c c.repsP.2.1)).1.mpr fun y ⟨hi, hN⟩ => by
      have hi' : (d i : ℝ) < S.Δ.deg i y := hi
      obtain ⟨j₀, hj₀⟩ := hN
      by_cases hall : ∀ j, j ≠ i → S.Δ.deg j y = d j
      · right
        have hY := CuttableCoverAdmissibility.red_map_mem_parahoricOpen_of_deg_eq w y hall
        by_contra hz
        rcases (w.Z_iff y hY).mp hz with e | e
        · linarith
        · apply hj₀
          by_cases hj : j₀ = i
          · subst hj; simp [e]
          · simp [hj, hall j₀ hj]
      · left
        simp only [not_forall] at hall
        obtain ⟨j, hj, hne⟩ := hall
        exact ⟨⟨j, hj⟩, by rw [w.deg_p]; exact hne⟩
  have hLsub : c.s.L ⊆ C ∩ c.μ.B.sp := by
    rintro x ⟨hx1, hx2, -⟩
    rw [e1] at hx2
    rcases k1 hx2 with h' | h'
    · exact ⟨h', hx2⟩
    · exact (h' hx1).elim
  have hcl : closure c.s.L ⊆ C ∩ c.μ.B.sp := closure_minimal hLsub (hC.1.inter c.μ.B.isClosed_sp₂)
  rintro x ⟨hx1, hx2⟩
  have hx := hcl hx2
  refine ⟨?_, by rw [e1]; exact hx.2, by rw [e2]; exact id⟩
  by_contra hn
  exact k2 ⟨hx.1, hn⟩ hx1

include h1 hl hL in
theorem parahoric_isLimit_and_subset_preimage (c : ParahoricModificationData.CornerTransportData Λ w b) : IsSmoothLocusPiece c.μP.B c.sP ∧ (c.sP.Y : Set c.μP.B.M) ⊆ c.μP.a ⁻¹ᵁ w.YP := by
  have : IsIso (c.μP.a ∣_ w.YP) := c.fineP n _ _ w.lim
  exact SmoothLimitRepresentative.isLimitPiece_of_offSet_superset c.μP w.lim ((h1 O K hl hL w.XP).2.2.1 c.μP) c.sP w.pe c.repsP fun y hy =>
    Or.inl (by simpa [DegreeSwap.tN, not_forall] using hy)

open Classical in
def bt (c : ParahoricModificationData.CornerTransportData Λ w b) [Nonempty c.μ.B.SpecialFibrePoints₂] (x : c.μP.B.SpecialFibrePoints₂) : c.μ.B.SpecialFibrePoints₂ :=
  if hx : ∃ x' : c.μ.B.SpecialFibrePoints₂, x'.pt ∈ c.s.L ∧ x'.map c.p'.π c.p'.ov = x then hx.choose else Classical.arbitrary _

theorem coverPreimage_mem_and_map_eq (c : ParahoricModificationData.CornerTransportData Λ w b) [Nonempty c.μ.B.SpecialFibrePoints₂] {x : c.μP.B.SpecialFibrePoints₂}
    (hx : ∃ x' : c.μ.B.SpecialFibrePoints₂, x'.pt ∈ c.s.L ∧ x'.map c.p'.π c.p'.ov = x) :
    (bt c x).pt ∈ c.s.L ∧ (bt c x).map c.p'.π c.p'.ov = x := by
  unfold bt
  rw [dif_pos hx]
  exact hx.choose_spec

include h hl hL in
theorem bt1 (hd' : (fun j => d j + if j = i then 1 else 0) ∈ S.Cl) (c : ParahoricModificationData.CornerTransportData Λ w b) [Nonempty c.μ.B.SpecialFibrePoints₂]
    {x' : c.μ.B.SpecialFibrePoints₂} (hx' : x'.pt ∈ c.s.L) :
    (x'.map c.p'.π c.p'.ov).pt ∈ c.sP.L ∧ bt c (x'.map c.p'.π c.p'.ov) = x' := by
  refine ⟨LocusPointBijection.cover_map_mem_locallyClosed hL hd' c hx', ?_⟩
  have := coverPreimage_mem_and_map_eq c ⟨x', hx', rfl⟩
  exact LocusPointBijection.cover_map_inj_of_mem_locallyClosed h hl hL hd' c this.1 hx' this.2

include h hl hL in
theorem bt2 (hd' : (fun j => d j + if j = i then 1 else 0) ∈ S.Cl) (c : ParahoricModificationData.CornerTransportData Λ w b) [Nonempty c.μ.B.SpecialFibrePoints₂]
    {x : c.μP.B.SpecialFibrePoints₂} (hx : x.pt ∈ c.sP.L) : (bt c x).pt ∈ c.s.L ∧ (bt c x).map c.p'.π c.p'.ov = x :=
  coverPreimage_mem_and_map_eq c (LocusPointBijection.exists_cover_map_eq_of_mem_locallyClosed h hl hL hd' c hx)

end CoverClosedPointInverse
end NearbyCycles
end
end
section
noncomputable section
namespace NearbyCycles
namespace FinsuppPullbackInjOn
variable {α β : Type}

theorem pull_fin (f : α → β) (L : Set α) (hinj : Set.InjOn f L) (v : β →₀ ℤ) :
    (Function.support (L.indicator fun x => v (f x))).Finite := by
  have hsub : Function.support (L.indicator fun x => v (f x)) ⊆ L := fun x hx => by
    by_contra h; exact hx (Set.indicator_of_notMem h _)
  refine Set.Finite.of_finite_image (v.support.finite_toSet.subset ?_) (hinj.mono hsub)
  rintro _ ⟨x, hx, rfl⟩
  have h1 := hsub hx
  simp only [Function.mem_support, Set.indicator_of_mem h1] at hx
  simpa using hx

def pull (f : α → β) (L : Set α) (hinj : Set.InjOn f L) (v : β →₀ ℤ) : α →₀ ℤ :=
  Finsupp.ofSupportFinite _ (pull_fin f L hinj v)

theorem pull_mem {f : α → β} {L : Set α} {hinj : Set.InjOn f L} {v : β →₀ ℤ} {x : α} (hx : x ∈ L) :
    pull f L hinj v x = v (f x) := by
  simp [pull, Finsupp.ofSupportFinite_coe, hx]

theorem pull_eq_zero_of_notMem {f : α → β} {L : Set α} {hinj : Set.InjOn f L} {v : β →₀ ℤ} {x : α} (hx : x ∉ L) :
    pull f L hinj v x = 0 := by
  simp [pull, Finsupp.ofSupportFinite_coe, hx]

theorem mapDomain_mem {f : α → β} {L : Set α} (hinj : Set.InjOn f L) {u : α →₀ ℤ} (hu : ∀ x, u x ≠ 0 → x ∈ L)
    {x : α} (hx : x ∈ L) : u.mapDomain f (f x) = u x :=
  Finsupp.mapDomain_apply' L u (fun z hz => hu z (by simpa using hz)) hinj hx

theorem mapDomain_eq_zero_of_forall_ne {f : α → β} {L : Set α} {u : α →₀ ℤ} (hu : ∀ x, u x ≠ 0 → x ∈ L) {y : β}
    (hy : ∀ x ∈ L, f x ≠ y) : u.mapDomain f y = 0 := by
  classical
  by_contra hne
  have := Finsupp.mapDomain_support (f := f) (s := u) (Finsupp.mem_support_iff.mpr hne)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp this
  exact hy x (hu x (Finsupp.mem_support_iff.mp hx)) rfl

theorem map_pull {f : α → β} {L : Set α} (hinj : Set.InjOn f L) {v : β →₀ ℤ}
    (hv : ∀ y, v y ≠ 0 → ∃ x ∈ L, f x = y) : (pull f L hinj v).mapDomain f = v := by
  ext y
  by_cases hy : ∃ x ∈ L, f x = y
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [mapDomain_mem hinj (fun z hz => by by_contra h; exact hz (pull_eq_zero_of_notMem h)) hx, pull_mem hx]
  · simp only [not_exists, not_and] at hy
    rw [mapDomain_eq_zero_of_forall_ne (fun z hz => by by_contra h; exact hz (pull_eq_zero_of_notMem h)) hy]
    by_contra hne
    obtain ⟨x, hx, rfl⟩ := hv y (Ne.symm hne)
    exact hy x hx rfl

theorem lin_pull {f : α → β} {L : Set α} (ρα : α → α →₀ ℤ) (ρβ : β → β →₀ ℤ) (u : α →₀ ℤ) (hu : ∀ x, u x ≠ 0 → x ∈ L)
    {x'' : α} (hx'' : x'' ∈ L) (hρ : ∀ x ∈ L, ρα x x'' = ρβ (f x) (f x'')) :
    lin ρα u x'' = lin ρβ (u.mapDomain f) (f x'') := by
  rw [lin, lin, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.sum, Finsupp.finset_sum_apply, Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [Finsupp.smul_apply, Function.comp_apply]
  rw [hρ x (hu x (Finsupp.mem_support_iff.mp hx))]

end FinsuppPullbackInjOn
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def CoverInverseSwapRelation : Prop := ForallSwaps l fun _ _ _ _ _ _ _ _ q _ _ S d i w => ∀ (b : ℤ) (c : ParahoricModificationData.CornerTransportData Λ w b), Nonempty c.μ.B.SpecialFibrePoints₂ →
  ∃ T : HS Λ c.μ.B c.s b →ₗ[Λ] HS Λ c.μP.B c.sP b, T ∘ₗ c.γ.op Λ c.sP c.s b = LinearMap.id ∧
    c.γ.op Λ c.sP c.s b ∘ₗ T = LinearMap.id ∧
    (∀ z, T (c.ρ (X (S.st i)) (c.γ.op Λ c.sP c.s b (c.ρ' (X none) z))) =
      c.ρ' (X none) (T (c.ρ (X (S.st i)) (c.γ.op Λ c.sP c.s b z)))) ∧
    ∀ z, T (c.ρ (X (S.st i)) (c.γ.op Λ c.sP c.s b (c.ρ' (X none) z))) =
      w.a true • T (c.ρ (X (S.st i)) (c.ρ (X (S.st i)) (c.γ.op Λ c.sP c.s b z))) +
        ((q : ℤ) ^ w.b true) • c.ρ' (X (some w.g₁)) (c.ρ' (X (some w.g₂)) z)
namespace GeometricSwapCriterion
theorem targetCellGeometricInput_of_coverInverse (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hinv : CoverInverseSwapRelation Λ l) : TargetCellGeometricInput Λ l := by
  intro O K _ _ _ _ _ hl hL ν n q B r S hs hq d i hd hd' w b
  obtain ⟨c⟩ := ParahoricDataExistence.nonempty_parahoricModificationData h hl hL h1 hd' w b
  refine ⟨c.μ, c.s, c.ρ, c.reps, c.act, ?_⟩
  rcases isEmpty_or_nonempty c.μ.B.SpecialFibrePoints₂ with hE | hN
  · exact Or.inl (DegreeLocusLimit.deg_sub h h1 hl hL hd' c hE)
  obtain ⟨T, hT1, hT2, hc, hr⟩ := hinv O K hl hL ν n q B r S hs hq d i hd hd' w b c hN
  let Φ : HS Λ c.μP.B c.sP b ≃ₗ[Λ] HS Λ c.μ.B c.s b := LinearEquiv.ofLinear (c.γ.op Λ c.sP c.s b) T hT2 hT1
  refine Or.inr ⟨c.μP, c.sP, c.ρ', Φ, c.repsP, c.actP, fun g z => ParahoricModificationData.hU h h1 hl hL c g z, fun z => hc z, fun z => hr z⟩
end GeometricSwapCriterion
theorem stB4_of_inv {k : ℕ} [Coef Λ l k] (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (h7 : SwapAlgebra Λ) (hinv : CoverInverseSwapRelation Λ l) : SwapAnnihilationReturn Λ l :=
  stB4_of_geo Λ l h1 h7 h.md (GeometricSwapCriterion.targetCellGeometricInput_of_coverInverse Λ l h h1 hinv)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CornerStability
open IntegralModel₂
section
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q : ℕ} {J Gn : Type} [DecidableEq J]
  {X : IntegralModel₂ O K} {Δ : DegreeFunctions ν X J} {U : Gn → ModelCorrespondence X X} {st : J → Gn} {Y : (J → ℕ) → X.M.Opens} {Q : MvPolynomial Gn ℤ}
  {d : J → ℕ} {i : J} (w : DegreeSwap ν n q X Δ U st Y Q d i)
include w

theorem pm_stable₂ : w.pm.IsStablePiece w.UP := by
  intro g y' y hr
  refine ⟨fun ⟨j, hj⟩ => ⟨j, lt_of_lt_of_le hj (w.mono g j y' y hr)⟩, fun hN hF' => ?_⟩
  have hy : ∀ j, w.ΔP.deg j y = d j.1 := fun j => by_contra fun h => hN ⟨j, h⟩
  have hy' : ∀ j, w.ΔP.deg j y' = d j.1 := fun j =>
    le_antisymm (not_lt.mp fun h => hF' ⟨j, h⟩) ((hy j).symm.le.trans (w.mono g j y' y hr))
  refine ⟨fun ⟨j, hj⟩ => hj (hy' j), fun _ => trivial, fun hz => ?_⟩
  exact (w.Z_st g y' y hr ((w.lim.mem y').mpr hy') ((w.lim.mem y).mpr hy)).mpr hz

theorem deg_ge (y : X.Pt) (h : ∀ j, j ≠ i → Δ.deg j y = d j) : (d i : ℝ) ≤ Δ.deg i y := by
  refine le_of_forall_pos_lt_add fun c hc => ?_
  have := w.lo y c hc fun j hj => by rw [h j hj]; linarith
  linarith

theorem deg_le (y : X.Pt) (h : ∀ j, j ≠ i → Δ.deg j y = d j) : Δ.deg i y ≤ d i + 1 :=
  w.hi y fun j hj => (h j hj).le

theorem red_map_mem_parahoricOpen_iff (y : X.Pt) : (y.map w.p.π w.p.ov).red.pt ∈ w.YP ↔ ∀ j, j ≠ i → Δ.deg j y = d j := by
  rw [w.lim.mem]
  exact ⟨fun h j hj => (w.deg_p ⟨j, hj⟩ y).symm.trans (h ⟨j, hj⟩), fun h j => (w.deg_p j y).trans (h j.1 j.2)⟩

theorem mem_Z (y : X.Pt) (h : ∀ j, j ≠ i → Δ.deg j y = d j) :
    (y.map w.p.π w.p.ov).red.pt ∈ w.Z ↔ (d i : ℝ) < Δ.deg i y ∧ Δ.deg i y < d i + 1 := by
  have e := w.Z_iff y ((red_map_mem_parahoricOpen_iff w y).mpr h)
  have h1 := deg_ge w y h
  have h2 := deg_le w y h
  constructor
  · intro hz
    have := mt e.mpr (not_not.mpr hz)
    push_neg at this
    exact ⟨lt_of_le_of_ne h1 (Ne.symm this.1), lt_of_le_of_ne h2 (by exact_mod_cast this.2)⟩
  · rintro ⟨a, b⟩
    by_contra hz
    rcases e.mp hz with c | c
    · rw [c] at a; exact lt_irrefl _ a
    · rw [c] at b; push_cast at b; exact lt_irrefl _ b

end
theorem corner_stable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
    (S : Sys (K := K) ν n q B r) (d : S.J → ℕ) (i : S.J) : (S.starShriekPiece d i).IsStablePiece S.U := by
  intro g y' y hr
  refine ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, lt_of_lt_of_le h (S.mono g j y' y hr)⟩, fun hN hF' => ?_⟩
  have hy : ∀ j, j ≠ i → S.Δ.deg j y = d j := fun j hj => by_contra fun h => hN ⟨j, hj, h⟩
  have hy' : ∀ j, j ≠ i → S.Δ.deg j y' = d j := fun j hj =>
    le_antisymm (not_lt.mp fun h => hF' ⟨j, hj, h⟩) ((hy j hj).symm.le.trans (S.mono g j y' y hr))
  exact ⟨fun ⟨j, hj, h⟩ => h (hy' j hj), fun _ => trivial, fun h => lt_of_lt_of_le h (S.mono g i y' y hr)⟩

end CornerStability
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace CornerBoundaryAdmissibility
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
  (S : Sys (K := K) ν n q B r) {d : S.J → ℕ} {i : S.J} (w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i)

def cornerTubePiece : AbstractPiece S.X.Pt := ⟨(S.starShriekPiece d i).F, (S.starShriekPiece d i).N,
  {y | ¬ ∀ j, S.Δ.deg j y = ((d j + if j = i then 1 else 0 : ℕ) : ℝ)}, {y | y.map w.p.π w.p.ov ∈ w.pointsReducingIntoZ}, (S.starShriekPiece d i).le⟩

variable {S}

theorem not_N (y : S.X.Pt) : y ∉ (S.starShriekPiece d i).N ↔ ∀ j, j ≠ i → S.Δ.deg j y = d j :=
  ⟨fun h j hj => by_contra fun h' => h ⟨j, hj, h'⟩, fun h ⟨j, hj, h'⟩ => h' (h j hj)⟩

theorem all_iff (y : S.X.Pt) (h : ∀ j, j ≠ i → S.Δ.deg j y = d j) :
    (∀ j, S.Δ.deg j y = ((d j + if j = i then 1 else 0 : ℕ) : ℝ)) ↔ S.Δ.deg i y = d i + 1 := by
  constructor
  · intro h'; have := h' i; simp only [if_pos rfl] at this; rw [this]; push_cast; ring
  · intro h' j
    by_cases hj : j = i
    · subst hj; simp only [if_pos rfl]; rw [h']; push_cast; ring
    · simp only [if_neg hj, add_zero]; exact h j hj

include w

theorem mem_cornerTubePiece_iff_deg_between (y : S.X.Pt) (h : ∀ j, j ≠ i → S.Δ.deg j y = d j) :
    y ∈ (cornerTubePiece S w).T' ↔ (d i : ℝ) < S.Δ.deg i y ∧ S.Δ.deg i y < d i + 1 :=
  CornerStability.mem_Z w y h

theorem corner_to_cornerTubePiece : (S.starShriekPiece d i).HasPieceMap (cornerTubePiece S w) := by
  intro y' y e
  subst e
  refine ⟨id, fun hN _ => ⟨hN, fun _ => trivial, fun hZ => ?_⟩⟩
  exact ((mem_cornerTubePiece_iff_deg_between w _ ((not_N _).mp hN)).mp hZ).1

theorem sr_L : (cornerTubePiece S w).L = (S.starShriekPiece d i).L := by
  ext y
  simp only [AbstractPiece.L, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
  constructor
  · rintro ⟨hN, hT, hT'⟩
    have h := (not_N y).mp hN
    refine ⟨hN, trivial, fun hi => ?_⟩
    have h2 := CornerStability.deg_le w y h
    rcases h2.lt_or_eq with h2 | h2
    · exact hT' ((mem_cornerTubePiece_iff_deg_between w y h).mpr ⟨hi, h2⟩)
    · exact hT ((all_iff y h).mpr h2)
  · rintro ⟨hN, -, hi⟩
    have h := (not_N y).mp hN
    have h1 := CornerStability.deg_ge w y h
    have e : S.Δ.deg i y = d i := le_antisymm (not_lt.mp hi) h1
    refine ⟨hN, fun ha => ?_, fun hZ => hi ((mem_cornerTubePiece_iff_deg_between w y h).mp hZ).1⟩
    have := (all_iff y h).mp ha
    rw [e] at this; linarith

theorem cornerTubePiece_adm (g : {g // g ≠ S.st i}) : AbstractPiece.Adm (S.U g.1).Rel (cornerTubePiece S w) (cornerTubePiece S w) := by
  intro y' y hr
  refine ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, lt_of_lt_of_le h (S.mono g.1 j y' y hr)⟩, fun hN hF' => ?_⟩
  have hy := (not_N y).mp hN
  have hy' : ∀ j, j ≠ i → S.Δ.deg j y' = d j := fun j hj =>
    le_antisymm (not_lt.mp fun h => hF' ⟨j, hj, h⟩) ((hy j hj).symm.le.trans (S.mono g.1 j y' y hr))
  have hkeep : S.Δ.deg i y' = d i + 1 → S.Δ.deg i y = d i + 1 := by
    intro h
    have := w.keep g y' y hr ((CornerStability.red_map_mem_parahoricOpen_iff w y').mpr hy') ((CornerStability.red_map_mem_parahoricOpen_iff w y).mpr hy) h
    exact this
  refine ⟨(not_N y').mpr hy', fun hT hT' => hT ((all_iff y hy).mpr (hkeep ((all_iff y' hy').mp hT'))), fun hZ => ?_⟩
  have hz := (mem_cornerTubePiece_iff_deg_between w y hy).mp hZ
  have m := S.mono g.1 i y' y hr
  refine (mem_cornerTubePiece_iff_deg_between w y' hy').mpr ⟨lt_of_lt_of_le hz.1 m, lt_of_le_of_ne (CornerStability.deg_le w y' hy') fun h => ?_⟩
  have := hkeep h
  linarith [hz.2]

theorem cornerClosed_eq : (S.starShriekPiece d i).F = {y | y.map w.p.π w.p.ov ∈ w.tF} := by
  ext y
  simp only [Sys.starShriekPiece, DegreeSwap.tF, Set.mem_ofPred_eq]
  exact ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, by rw [w.deg_p]; exact h⟩, fun ⟨j, h⟩ => ⟨j.1, j.2, by rw [w.deg_p] at h; exact h⟩⟩

theorem corner_offSet_eq_preimage : (S.starShriekPiece d i).N = {y | y.map w.p.π w.p.ov ∈ w.tN} := by
  ext y
  simp only [Sys.starShriekPiece, DegreeSwap.tN, Set.mem_ofPred_eq]
  exact ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, by rw [w.deg_p]; exact h⟩, fun ⟨j, h⟩ => ⟨j.1, j.2, by rw [w.deg_p] at h; exact h⟩⟩

theorem cover_admissible_cornerTubePiece : AbstractPiece.Adm (fun (yP : w.XP.Pt) (y : S.X.Pt) => yP = y.map w.p.π w.p.ov) w.pm (cornerTubePiece S w) := by
  rintro _ y rfl
  refine ⟨fun h => ?_, fun hN _ => ⟨?_, fun _ => trivial, id⟩⟩
  · have := (cornerClosed_eq w).subset h; exact this
  · intro h; exact hN ((corner_offSet_eq_preimage w).superset h)

end CornerBoundaryAdmissibility
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace CornerCuttability
variable {Λ : Type} [CommRing Λ] {l : ℕ}
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J}

theorem cornerClosed_isCuttable : IsCuttable S.Δ (S.starShriekPiece d i).F := by
  have := CuttableCoverAdmissibility.isCuttable_iUnion S.Δ (fun j : {j // j ≠ i} => {y | ((d j.1 : ℕ) : ℝ) < S.Δ.deg j.1 y})
    fun j => CuttableCoverAdmissibility.isCuttable_gt _ _ _
  convert this using 1
  ext y; simp [Sys.starShriekPiece]

theorem isCuttable_corner_offSet : IsCuttable S.Δ (S.starShriekPiece d i).N := by
  have := CuttableCoverAdmissibility.isCuttable_iUnion S.Δ (fun j : {j // j ≠ i} => {y | S.Δ.deg j.1 y ≠ d j.1}) fun j => CuttableCoverAdmissibility.isCuttable_ne _ _ _
  convert this using 1
  ext y; simp [Sys.starShriekPiece]

theorem srT_isCuttable (w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i) : IsCuttable S.Δ (CornerBoundaryAdmissibility.cornerTubePiece S w).T := by
  have := CuttableCoverAdmissibility.isCuttable_iUnion S.Δ (fun j : S.J => {y | S.Δ.deg j y ≠ ((d j + if j = i then 1 else 0 : ℕ) : ℝ)})
    fun j => CuttableCoverAdmissibility.isCuttable_ne _ _ _
  convert this using 1
  ext y; simp [CornerBoundaryAdmissibility.cornerTubePiece]

theorem cellOpen_le_preimage_parahoricOpen (hmd : ModelProperties Λ l) [CharZero K] (hl : IsUnit (l : O)) (hL : LiftP O K)
    (w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i) (hd : d ∈ S.Cl) : S.Y d ≤ w.p.π ⁻¹ᵁ w.YP := by
  have hdens := ((hmd O K hl hL).1 S.X).2.2.2.2.2.2.2.2
  have hlim := S.lim d hd
  intro x hx
  by_cases hg : x ∈ Set.range S.X.g
  · obtain ⟨z, rfl⟩ := hg
    show w.p.π (S.X.g z) ∈ w.YP
    rw [← Scheme.Hom.comp_apply, ← w.p.w, Scheme.Hom.comp_apply]
    exact w.lim.gen ⟨_, rfl⟩
  · have := CuttableUnionRepresentatives.sub_of_pts hdens (T := (S.Y d : Set S.X.M) ∩ S.X.sp) (U := w.p.π ⁻¹' (w.YP : Set w.XP.M))
      ((S.Y d).2.isLocallyClosed.inter (IntegralModel₂.isClosed_sp₂ _).isLocallyClosed) Set.inter_subset_right
      (w.YP.2.preimage w.p.π.continuous) (fun y hy => ?_) ⟨hx, hg⟩
    · exact this
    · show w.p.π y.red.pt ∈ w.YP
      rw [← PointMapFunctoriality.red_map_pt y w.p.π w.p.ov]
      exact (CornerStability.red_map_mem_parahoricOpen_iff w y).mpr fun j _ => (hlim.mem y).mp hy.1 j

end CornerCuttability
end NearbyCycles
end
end
