import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.MatchedTerms
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.GL4Generation
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
namespace ParahoricSubspaceMoving
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

theorem moveSubspace_mul (g h : LocalGL₃ u) (W : Subs u) : mvW (g * h) W = mvW h (mvW g W) := by
  ext x; simp [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]

theorem moveSubspace_one (W : Subs u) : mvW (1 : LocalGL₃ u) W = W := by
  ext x; simp [Matrix.mulVecLin_apply]

theorem mem_moveSubspace (g : LocalGL₃ u) (W : Subs u) (x : VLf u) : x ∈ mvW g W ↔ g.val *ᵥ x ∈ W := Iff.rfl

theorem moveSubspace_inv_self (g : LocalGL₃ u) (W : Subs u) : mvW g⁻¹ (mvW g W) = W := by
  rw [← moveSubspace_mul, mul_inv_cancel, moveSubspace_one]

theorem moveSubspace_self_inv (g : LocalGL₃ u) (W : Subs u) : mvW g (mvW g⁻¹ W) = W := by
  rw [← moveSubspace_mul, inv_mul_cancel, moveSubspace_one]

theorem inv_mulVec (k : LocalGL₃ u) (y : VLf u) : (k⁻¹).val *ᵥ (k.val *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

theorem mulVec_inv (k : LocalGL₃ u) (y : VLf u) : k.val *ᵥ ((k⁻¹).val *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

theorem mem_lat_mul (g h : LocalGL₃ u) (y : VLf u) :
    y ∈ UnitarySimilitudeShimura.lat u _ (g * h) ↔ (g⁻¹).val *ᵥ y ∈ UnitarySimilitudeShimura.lat u _ h := by
  rw [UnitarySimilitudeShimura.CC.lat_mul]
  constructor
  · rintro ⟨x, hx, rfl⟩; rwa [inv_mulVec]
  · intro hy; exact ⟨_, hy, mulVec_inv g y⟩

variable {l : ℕ} {hl : l ≠ 0}

theorem mul_delta_comm_of_endpoint (b : ℕ) (hb : b = 0 ∨ b = 2 * Rank.r) (g : LocalGL₃ u) : g * dlt u l hl b = dlt u l hl b * g := by
  refine Units.ext (Matrix.ext fun x y => ?_)
  rcases hb with rfl | rfl
  · simp [dlt, diagonalPrimePowers, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  · simp [dlt, diagonalPrimePowers, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm, x.isLt, y.isLt]

theorem lat_stab {S : Set ℕ} {b : ℕ} (hb : IsLevelVertex S b) {k : LocalGL₃ u} (hk : k ∈ ParahoricSubgroup u l hl S) :
    UnitarySimilitudeShimura.lat u _ (k * dlt u l hl b) = UnitarySimilitudeShimura.lat u _ (dlt u l hl b) := by
  have hK : k ∈ KLf u := (Subgroup.mem_inf.1 hk).1
  rcases hb with h | h | ⟨hS, -⟩
  · rw [mul_delta_comm_of_endpoint b (Or.inl h), UnitarySimilitudeShimura.CC.lat_mul_K _ hK]
  · rw [mul_delta_comm_of_endpoint b (Or.inr h), UnitarySimilitudeShimura.CC.lat_mul_K _ hK]
  · have h2 := (Subgroup.mem_inf.1 hk).2
    rw [Subgroup.mem_iInf] at h2
    have h3 := h2 b
    rw [Subgroup.mem_iInf] at h3
    obtain ⟨k', hk', e⟩ := Subgroup.mem_map.1 (h3 hS)
    have : k * dlt u l hl b = dlt u l hl b * k' := by
      rw [← e]; simp [MulAut.conj_apply]
    rw [this, UnitarySimilitudeShimura.CC.lat_mul_K _ hk']

theorem mem_stab {S : Set ℕ} {b : ℕ} (hb : IsLevelVertex S b) {k : LocalGL₃ u} (hk : k ∈ ParahoricSubgroup u l hl S) (y : VLf u) :
    k.val *ᵥ y ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl b) ↔ y ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl b) := by
  have h1 := lat_stab hb hk
  have h2 := lat_stab hb ((ParahoricSubgroup u l hl S).inv_mem hk)
  constructor
  · intro hy
    rw [← h2, mem_lat_mul, inv_inv]; exact hy
  · intro hy
    rw [← h1, mem_lat_mul, inv_mulVec]; exact hy

theorem mkQ_sub {V : Subs u} {y z : VLf u} (hz : z ∈ V) : V.mkQ (y - z) = V.mkQ y := by
  have h0 : V.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero V).2 hz
  rw [map_sub, h0, sub_zero]

theorem same_of (V : Subs u) (δ δ' : LocalGL₃ u) (hv : Valued.v δ.val.det = Valued.v δ'.val.det)
    (caps : ∀ y ∈ V, (y ∈ UnitarySimilitudeShimura.lat u _ δ ↔ y ∈ UnitarySimilitudeShimura.lat u _ δ'))
    (i1 : ∀ y ∈ UnitarySimilitudeShimura.lat u _ δ, ∃ z ∈ V, y - z ∈ UnitarySimilitudeShimura.lat u _ δ')
    (i2 : ∀ y ∈ UnitarySimilitudeShimura.lat u _ δ', ∃ z ∈ V, y - z ∈ UnitarySimilitudeShimura.lat u _ δ) : SameInv V V δ δ' := by
  refine ⟨Set.ext fun y => ⟨fun h => ⟨(caps y h.2).1 h.1, h.2⟩, fun h => ⟨(caps y h.2).2 h.1, h.2⟩⟩, ?_, hv⟩
  ext q; constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, h⟩ := i1 y hy
    exact ⟨y - z, h, mkQ_sub hz⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, h⟩ := i2 y hy
    exact ⟨y - z, h, mkQ_sub hz⟩

theorem det_inv_mul {k : LocalGL₃ u} (hk : k ∈ KLf u) (δ : LocalGL₃ u) : Valued.v (k⁻¹ * δ).val.det = Valued.v δ.val.det := by
  rw [Units.val_mul, Matrix.det_mul, map_mul, UnitarySimilitudeShimura.CC.v_det_K ((KLf u).inv_mem hk), one_mul]

theorem same_off {S : Set ℕ} {b : ℕ} (hb : IsLevelVertex S b) {k : LocalGL₃ u} (hk : k ∈ ParahoricSubgroup u l hl S) (W₁ W₂ : Subs u) :
    SameInv W₁ W₂ (k⁻¹ * dlt u l hl b) (dlt u l hl b) := by
  have e := lat_stab hb ((ParahoricSubgroup u l hl S).inv_mem hk)
  exact ⟨by rw [e], by rw [e], det_inv_mul (Subgroup.mem_inf.1 hk).1 _⟩
end ParahoricSubspaceMoving
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
namespace SameInvariantsBlock
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open ParahoricSubspaceMoving
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem same_blk (hd : DegOne u l) (jF : JumpNormalFormRotation) {S : Set ℕ} (i : ℕ) (hi : 1 ≤ i) (hm : IsLevelVertex S (i - 1)) (hp : IsLevelVertex S (i + 1))
    {k : LocalGL₃ u} (hk : k ∈ ParahoricSubgroup u l hl S) (W : Subs u) (bm bp : Ixh) (hbm : bm.val + 1 = i) (hbp : bp.val = i)
    (hJm : Jmp W bm ↔ Jmp (mvW k W) bm) (hJp : Jmp W bp ↔ Jmp (mvW k W) bp) (hx : Jmp W bm ↔ ¬ Jmp W bp) :
    SameInv (mvW k W) (mvW k W) (k⁻¹ * dlt u l hl i) (dlt u l hl i) := by
  have J := (jF E u l hl hd).2.1
  have e1 : bm.val = i - 1 := by omega
  have e2 : i - 1 + 1 = i := by omega
  have capm : ∀ V : Subs u, ¬ Jmp V bm → ∀ y ∈ V,
      (y ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl i) ↔ y ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl (i - 1))) := by
    intro V hV y hy
    have e := not_not.1 (mt (J V bm).1.2 hV)
    rw [hbm, e1] at e
    exact ⟨fun h => ((Set.ext_iff.1 e y).1 ⟨h, hy⟩).1, fun h => ((Set.ext_iff.1 e y).2 ⟨h, hy⟩).1⟩
  have capp : ∀ V : Subs u, ¬ Jmp V bp → ∀ y ∈ V,
      (y ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl (i + 1)) ↔ y ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl i)) := by
    intro V hV y hy
    have e := not_not.1 (mt (J V bp).1.2 hV)
    rw [hbp] at e
    exact ⟨fun h => ((Set.ext_iff.1 e y).1 ⟨h, hy⟩).1, fun h => ((Set.ext_iff.1 e y).2 ⟨h, hy⟩).1⟩
  have imgm : ∀ V : Subs u, Jmp V bm → ∀ y ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl i), ∃ z ∈ V,
      y - z ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl (i - 1)) := by
    intro V hV
    have e := (J V bm).2.1 hV
    rw [hbm, e1] at e; exact e
  have imgp : ∀ V : Subs u, Jmp V bp → ∀ y ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl (i + 1)), ∃ z ∈ V,
      y - z ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl i) := by
    intro V hV
    have e := (J V bp).2.1 hV
    rw [hbp] at e; exact e
  have hM : ∀ y, y ∈ UnitarySimilitudeShimura.lat u _ (k⁻¹ * dlt u l hl i) ↔ k.val *ᵥ y ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl i) := by
    intro y; rw [mem_lat_mul, inv_inv]
  have hA := mem_stab hm hk
  have hC := mem_stab hp hk
  have AB : UnitarySimilitudeShimura.lat u _ (dlt u l hl (i - 1)) ⊆ UnitarySimilitudeShimura.lat u _ (dlt u l hl i) := by
    have := JumpCoordinateCovering.lat_mono (hl := hl) hd (i - 1); rwa [e2] at this
  have BC := JumpCoordinateCovering.lat_mono (hl := hl) hd i
  have ksub : ∀ y z : VLf u, k.val *ᵥ (y - (k⁻¹).val *ᵥ z) = k.val *ᵥ y - z := by
    intro y z; rw [Matrix.mulVec_sub, mulVec_inv]
  have kW : ∀ z ∈ W, (k⁻¹).val *ᵥ z ∈ mvW k W := by
    intro z hz; rw [mem_moveSubspace, mulVec_inv]; exact hz
  refine same_of _ _ _ (det_inv_mul (Subgroup.mem_inf.1 hk).1 _) ?_ ?_ ?_
  · intro y hy
    rw [hM]
    rw [mem_moveSubspace] at hy
    by_cases h : Jmp W bm
    · rw [capp W (hx.1 h) _ hy |>.symm, hC, capp _ (fun h' => hx.1 h (hJp.2 h')) y (by rw [mem_moveSubspace]; exact hy)]
    · rw [capm W h _ hy, hA, capm _ (fun h' => h (hJm.2 h')) y (by rw [mem_moveSubspace]; exact hy)]
  · intro y hy
    rw [hM] at hy
    by_cases h : Jmp W bm
    · obtain ⟨z, hz, h2⟩ := imgm W h _ hy
      refine ⟨_, kW z hz, AB ?_⟩
      rw [← hA, ksub]; exact h2
    · have hyC : y ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl (i + 1)) := (hC y).1 (BC hy)
      obtain ⟨z, hz, h2⟩ := imgp _ (hJp.1 (not_not.1 (mt hx.2 h))) y hyC
      exact ⟨z, hz, h2⟩
  · intro y hy
    by_cases h : Jmp W bm
    · obtain ⟨z, hz, h2⟩ := imgm _ (hJm.1 h) y hy
      refine ⟨z, hz, ?_⟩
      rw [hM]; exact AB ((hA _).2 h2)
    · have hyC : k.val *ᵥ y ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl (i + 1)) := (hC y).2 (BC hy)
      obtain ⟨z, hz, h2⟩ := imgp W (not_not.1 (mt hx.2 h)) _ hyC
      refine ⟨_, kW z hz, ?_⟩
      rw [hM, ksub]; exact h2
end SameInvariantsBlock
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace IwahoriJumpCosets
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open ParahoricSubspaceMoving
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem isLevelVertex_all (j : ℕ) (hj : j ≤ 2 * Rank.r) : IsLevelVertex sAll j := by
  rcases Nat.eq_zero_or_pos j with h | h
  · exact Or.inl h
  · rcases Nat.lt_or_ge j (2 * Rank.r) with h' | h'
    · exact Or.inr (Or.inr ⟨⟨h, h'⟩, h'⟩)
    · exact Or.inr (Or.inl (by omega))

theorem jmp_mvW_iff_of_mem_parahoric (hd : DegOne u l) (jF : JumpNormalFormRotation) {k : LocalGL₃ u} (hk : k ∈ ParahoricSubgroup u l hl sAll) (W : Subs u) (b : Ixh) :
    Jmp (mvW k W) b ↔ Jmp W b :=
  (jF E u l hl hd).2.2.1 W sAll b (isLevelVertex_all _ (by omega)) (isLevelVertex_all _ (by omega)) k hk

theorem hasJumpPatternOn_move_iwahori (hd : DegOne u l) (jF : JumpNormalFormRotation) {k : LocalGL₃ u} (hk : k ∈ ParahoricSubgroup u l hl sAll) (K : Ixh → Prop)
    (τ : Ixh → Fin 3) (W₁ W₂ : Subs u) : HasJumpPatternOn K τ (mvW k W₁) (mvW k W₂) ↔ HasJumpPatternOn K τ W₁ W₂ := by
  unfold HasJumpPatternOn; simp only [jmp_mvW_iff_of_mem_parahoric hd jF hk]

theorem hasJumpPatternOn_crd (hl : l ≠ 0) (hd : DegOne u l) (jF : JumpNormalFormRotation) (K : Ixh → Prop) (τ : Ixh → Fin 3) :
    HasJumpPatternOn K τ (coordinateSubspace₃ u τ 0) (coordinateSubspace₃ u τ 1) := by
  intro b _
  rw [(jF E u l hl hd).2.2.2.1 τ 0 b, (jF E u l hl hd).2.2.2.1 τ 1 b]
  generalize τ b = x
  fin_cases x <;> decide

theorem iwahori_le_parahoricSubgroup (i : ℕ) : ParahoricSubgroup u l hl sAll ≤ ParahoricSubgroup u l hl (indicesExcept i) :=
  inf_le_inf_left _ (biInf_mono fun _ hb => ⟨hb.1, hb.2.1⟩)

theorem coset (hd : DegOne u l) (cU : LevelDoubleCosetDecomposition) (j : ℕ) (hj : j ≤ 2 * Rank.r) {k : LocalGL₃ u} (hk : k ∈ ParahoricSubgroup u l hl sAll) :
    ∃ N : PairAcrossCut j → Fin l, (upR u l hl j N)⁻¹ * (k * lam u l hl j) ∈ ParahoricSubgroup u l hl sAll := by
  set H := ParahoricSubgroup u l hl sAll
  have hC := cU E u l hl hd sAll
  let f : LocalGL₃ u → (LocalGL₃ u ⧸ H →₀ ℤ) := fun x => Finsupp.single (x : LocalGL₃ u ⧸ H) 1
  have hR : IsRightInvariantUnder H f := fun x k hk => by
    simp only [f]; congr 1
    exact QuotientGroup.eq.2 (by rw [mul_inv_rev, inv_mul_cancel_right]; exact H.inv_mem hk)
  have e := (hC.2.2 _ f j (isLevelVertex_all j hj) hR 1).1
  set c0 : LocalGL₃ u ⧸ H := ((k * lam u l hl j : LocalGL₃ u) : LocalGL₃ u ⧸ H)
  have hmem : c0 ∈ MulAction.orbit H ((lam u l hl j : LocalGL₃ u) : LocalGL₃ u ⧸ H) := ⟨⟨k, hk⟩, rfl⟩
  have h1 : (doubleCosetOperator₄ H H (lam u l hl j) f 1) c0 = 1 := by
    unfold doubleCosetOperator₄
    rw [finsum_mem_eq_finite_toFinset_sum _ (hC.2.1 sAll (lam u l hl j)), Finsupp.finsetSum_apply]
    simp only [one_mul, f, QuotientGroup.out_eq', Finsupp.single_apply]
    simp
    exact hmem
  by_contra hno
  push_neg at hno
  have h2 : (∑ N : PairAcrossCut j → Fin l, f (1 * upR u l hl j N)) c0 = 0 := by
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun N _ => ?_
    simp only [f, one_mul, Finsupp.single_apply]
    rw [if_neg]
    intro e'; exact hno N (QuotientGroup.eq.1 e')
  rw [← e, h1] at h2
  exact one_ne_zero h2
end IwahoriJumpCosets
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace JumpPatternSwap
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open ParahoricSubspaceMoving IwahoriJumpCosets
variable [Rank] {E : Type} [Field E] [NumberField E]

section place
variable {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem hasJumpPatternOn_univ_mvW_mul_lam (hd : DegOne u l) (cU : LevelDoubleCosetDecomposition) (jF : JumpNormalFormRotation) (oU : CellRepresentativeInParabolic) (τ : Ixh → Fin 3) (ib : ℕ) (hib1 : 1 ≤ ib)
    (hib2 : ib < 2 * Rank.r) (j : ℕ) (hj : j ≤ 2 * Rank.r) (hne : j ≠ ib) (W₁ W₂ : Subs u) (hle : W₁ ≤ W₂)
    (hP : HasJumpPatternOn (fun _ => True) τ W₁ W₂) {k : LocalGL₃ u} (hk : k ∈ ParahoricSubgroup u l hl sAll)
    (hOff : HasJumpPatternOn (IsOffBlock ib) τ (mvW (k * lam u l hl j) W₁) (mvW (k * lam u l hl j) W₂)) :
    HasJumpPatternOn (fun _ => True) τ (mvW (k * lam u l hl j) W₁) (mvW (k * lam u l hl j) W₂) := by
  obtain ⟨k0, hk0, e1, e2⟩ := (jF E u l hl hd).2.2.2.2.2.2.1 τ W₁ W₂ hle hP
  obtain ⟨N, hN⟩ := coset hd cU j hj ((ParahoricSubgroup u l hl sAll).mul_mem ((ParahoricSubgroup u l hl sAll).inv_mem hk0) hk)
  obtain ⟨k1, hk1, e⟩ : ∃ k1 ∈ ParahoricSubgroup u l hl sAll, k * lam u l hl j = k0 * upR u l hl j N * k1 :=
    ⟨_, hN, by group⟩
  rw [e] at hOff ⊢
  simp only [moveSubspace_mul] at hOff ⊢
  rw [e1, e2] at hOff ⊢
  rw [hasJumpPatternOn_move_iwahori hd jF hk1] at hOff ⊢
  have hA := ((oU E u l hl hd τ j N).2.2.2 ib hib1 hib2).1 (Or.inl hne) hOff
  have hIn := (oU E u l hl hd τ j N).1 hA
  rw [((jF E u l hl hd).2.2.2.2.1 τ 0 _ hIn).1, ((jF E u l hl hd).2.2.2.2.1 τ 1 _ hIn).1]
  exact hasJumpPatternOn_crd hl hd jF _ τ

theorem exists_parahoric_hasJumpPatternOn_swap (hd : DegOne u l) (jF : JumpNormalFormRotation) (τ : Ixh → Fin 3) (ib : ℕ) (W₁ W₂ : Subs u) (hle : W₁ ≤ W₂)
    (hP : HasJumpPatternOn (fun _ => True) τ W₁ W₂) :
    ∃ h ∈ ParahoricSubgroup u l hl (indicesExcept ib), HasJumpPatternOn (fun _ => True) (τ ∘ adjacentTransposition ib) (mvW h W₁) (mvW h W₂) := by
  obtain ⟨k0, hk0, e1, e2⟩ := (jF E u l hl hd).2.2.2.2.2.2.1 τ W₁ W₂ hle hP
  refine ⟨k0 * localPermutationMatrix₂ u (adjacentTransposition ib) * k0⁻¹, ?_, ?_⟩
  · exact (ParahoricSubgroup u l hl _).mul_mem ((ParahoricSubgroup u l hl _).mul_mem (iwahori_le_parahoricSubgroup ib hk0) ((jF E u l hl hd).2.2.2.2.2.2.2.1 ib))
      ((ParahoricSubgroup u l hl _).inv_mem (iwahori_le_parahoricSubgroup ib hk0))
  · simp only [moveSubspace_mul]
    rw [e1, e2, (jF E u l hl hd).2.2.2.2.2.1 τ 0 _, (jF E u l hl hd).2.2.2.2.2.1 τ 1 _,
      hasJumpPatternOn_move_iwahori hd jF ((ParahoricSubgroup u l hl sAll).inv_mem hk0)]
    exact hasJumpPatternOn_crd hl hd jF _ _
end place

section tow
variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ} (T : Tow v l)

theorem W₁_self (p : T.P) (a : ι) (g : LocalGL₃ (v a)) : T.W₁ (T.mv p a g) a = mvW g (T.W₁ p a) := by
  rw [Tow.mv, T.W₁_act, Pi.mulSingle_eq_same]
theorem W₂_self (p : T.P) (a : ι) (g : LocalGL₃ (v a)) : T.W₂ (T.mv p a g) a = mvW g (T.W₂ p a) := by
  rw [Tow.mv, T.W₂_act, Pi.mulSingle_eq_same]
theorem W₁_ne (p : T.P) {a a' : ι} (h : a' ≠ a) (g : LocalGL₃ (v a)) : T.W₁ (T.mv p a g) a' = T.W₁ p a' := by
  rw [Tow.mv, T.W₁_act, Pi.mulSingle_eq_of_ne h, moveSubspace_one]
theorem W₂_ne (p : T.P) {a a' : ι} (h : a' ≠ a) (g : LocalGL₃ (v a)) : T.W₂ (T.mv p a g) a' = T.W₂ p a' := by
  rw [Tow.mv, T.W₂_act, Pi.mulSingle_eq_of_ne h, moveSubspace_one]
theorem mv_mul (p : T.P) (a : ι) (g h : LocalGL₃ (v a)) : T.mv (T.mv p a g) a h = T.mv p a (g * h) := by
  simp only [Tow.mv, ← T.act_mul, Pi.mulSingle_mul]
theorem mv_one (p : T.P) (a : ι) : T.mv p a 1 = p := by
  rw [Tow.mv, Pi.mulSingle_one, T.act_one]

theorem eq_mv (p : T.P) (a b : ι) (h : LocalGL₃ (v b)) :
    T.W₁ (T.mv p b h) a = T.W₂ (T.mv p b h) a ↔ T.W₁ p a = T.W₂ p a := by
  by_cases hb : a = b
  · subst hb
    rw [W₁_self, W₂_self]
    constructor
    · intro e
      have := congrArg (mvW h⁻¹) e
      rwa [moveSubspace_inv_self, moveSubspace_inv_self] at this
    · intro e; rw [e]
  · rw [W₁_ne T p hb, W₂_ne T p hb]

theorem W_le (p : T.P) (a : ι) : T.W₁ p a ≤ T.W₂ p a := by
  rcases T.W_alt p a with h | h
  · exact h.1.le
  · exact h.1
end tow
end JumpPatternSwap
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace ParahoricCellMembership
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open ParahoricSubspaceMoving IwahoriJumpCosets JumpPatternSwap
variable [Rank] {E : Type} [Field E] [NumberField E]

theorem adjacentTransposition_involutive (i : ℕ) (b : Ixh) : adjacentTransposition i (adjacentTransposition i b) = b := by
  unfold adjacentTransposition; split_ifs <;> simp [Equiv.swap_apply_self]

theorem adjacentTransposition_succ_apply (i : ℕ) (h : i + 1 < 2 * Rank.r) :
    adjacentTransposition (i + 1) (⟨i, by omega⟩ : Ixh) = ⟨i + 1, h⟩ := by
  have h1 : 1 ≤ i + 1 ∧ i + 1 < 2 * Rank.r := ⟨by omega, h⟩
  unfold adjacentTransposition; rw [dif_pos h1]
  have : (⟨i, by omega⟩ : Ixh) = ⟨i + 1 - 1, by omega⟩ := Fin.ext (by simp)
  rw [this, Equiv.swap_apply_left]

theorem mem_map_adjacentTransposition (i : ℕ) (S : Finset Ixh) (b : Ixh) : b ∈ S.map (adjacentTransposition i).toEmbedding ↔ adjacentTransposition i b ∈ S := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa [adjacentTransposition_involutive] using ha
  · intro h; exact ⟨adjacentTransposition i b, h, by simp [adjacentTransposition_involutive]⟩

theorem subsetType_map_adjacentTransposition (i : ℕ) (S : Finset Ixh) : tyW (S.map (adjacentTransposition i).toEmbedding) = tyW S ∘ adjacentTransposition i := by
  funext b; simp only [tyW, Function.comp, mem_map_adjacentTransposition]

theorem map_map_adjacentTransposition (i : ℕ) (S : Finset Ixh) : (S.map (adjacentTransposition i).toEmbedding).map (adjacentTransposition i).toEmbedding = S := by
  ext b; rw [mem_map_adjacentTransposition, mem_map_adjacentTransposition, adjacentTransposition_involutive]

theorem card_map_adjacentTransposition (i : ℕ) (S : Finset Ixh) : (S.map (adjacentTransposition i).toEmbedding).card = S.card := Finset.card_map _

section sys
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem update_update_map_swap_self (I : ι → Finset Ixh) (a : ι) (i : ℕ) :
    Function.update (Function.update I a ((I a).map (adjacentTransposition i).toEmbedding)) a
      (((Function.update I a ((I a).map (adjacentTransposition i).toEmbedding)) a).map (adjacentTransposition i).toEmbedding) = I := by
  funext a'
  by_cases h : a' = a
  · subst h; simp [map_map_adjacentTransposition]
  · simp [Function.update_of_ne h]

theorem card_update (I : ι → Finset Ixh) (hI : ∀ a, (I a).card = Rank.r) (a : ι) (i : ℕ) :
    ∀ a', (Function.update I a ((I a).map (adjacentTransposition i).toEmbedding) a').card = Rank.r := by
  intro a'
  by_cases h : a' = a
  · subst h; simp [hI]
  · simp [Function.update_of_ne h, hI]

theorem side_false (d : InnerVertexIndex ι → ℕ) (i : InnerVertexIndex ι) : side d i false = d := by funext j; simp [side]
theorem side_true (d : InnerVertexIndex ι → ℕ) (i : InnerVertexIndex ι) : side d i true = bump d i := by funext j; simp [side, bump]

variable {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ} {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K]
  {ν : NearbyCycles.TraitValuation O} {n : ℕ} (G : GeometricHeckeSystem v l K ν n)

theorem red_map {A B : NearbyCycles.IntegralModel₂ O K} (y : A.Pt) (a : A.M ⟶ B.M) (h : a ≫ B.f = A.f) :
    (y.map a h).red = y.red.map a h := Subtype.ext (Category.assoc _ _ _).symm

theorem parahoric_deg_pt (i : InnerVertexIndex ι) (j : {j // j ≠ i}) (p : G.T.P) :
    (G.ParahoricLevels i).ΔP.deg j ((G.ParahoricLevels i).LP.pt p) = G.T.dg p j.1.1 (j.1.2.val + 1) := by
  rw [(G.ParahoricLevels i).pt_p, (G.ParahoricLevels i).deg_p, G.deg_eq]

theorem mem_parahoric_cell_iff (i : InnerVertexIndex ι) {d : InnerVertexIndex ι → ℕ} (hsw : Swb d i) (p : G.T.P) :
    ((G.ParahoricLevels i).LP.pt p).red.pt ∈ (G.ParahoricLevels i).YP d ↔ ∀ j : InnerVertexIndex ι, j ≠ i → G.T.dg p j.1 (j.2.val + 1) = d j := by
  rw [((G.ParahoricLevels i).lim d hsw).mem]
  constructor
  · intro h j hj; have := h ⟨j, hj⟩; rwa [parahoric_deg_pt] at this
  · intro h j; rw [parahoric_deg_pt]; exact h j.1 j.2

theorem red_pt_mem_cell_iff {d : InnerVertexIndex ι → ℕ} (hd : d ∈ cells ι) (p : G.T.P) :
    (G.L.pt p).red.pt ∈ G.Y d ↔ ∀ j : InnerVertexIndex ι, G.T.dg p j.1 (j.2.val + 1) = d j := by
  rw [(G.lim d hd).mem]; simp only [G.deg_eq]

theorem parahoric_pt_red (i : InnerVertexIndex ι) (p : G.T.P) : ((G.ParahoricLevels i).LP.pt p).red = (G.L.pt p).red.map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov := by
  rw [(G.ParahoricLevels i).pt_p, red_map]
end sys
end ParahoricCellMembership
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace SwapPermutationUniqueness
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open ParahoricSubspaceMoving IwahoriJumpCosets JumpPatternSwap ParahoricCellMembership
variable [Rank] {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ} {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K]
  {ν : NearbyCycles.TraitValuation O} {n : ℕ} (G : GeometricHeckeSystem v l K ν n)

theorem sigP_self (i : InnerVertexIndex ι) : levelForgettingVertex i i.1 = indicesExcept (i.2.val + 1) := if_pos rfl

theorem swap_full (hK : LocalHeckeResults) (hw : WordsAndTubes) (i : InnerVertexIndex ι) (J : ι → Finset Ixh) (hJ : ∀ a, (J a).card = Rank.r)
    (q : G.T.P) (hq : ∀ j : InnerVertexIndex ι, G.T.dg q j.1 (j.2.val + 1) = cellDegreeVector J j) :
    ∃ q', (G.ParahoricLevels i).LP.pt q' = (G.ParahoricLevels i).LP.pt q ∧ ∀ j : InnerVertexIndex ι, G.T.dg q' j.1 (j.2.val + 1) =
      cellDegreeVector (Function.update J i.1 ((J i.1).map (adjacentTransposition (i.2.val + 1)).toEmbedding)) j := by
  have WC := fun p I hI => (hw E ι v l G.T).2.2.2.2.2.2.2.2.2.2 p I hI
  have hP := (WC q J hJ).1.1 hq
  obtain ⟨h, hh, hPh⟩ := exists_parahoric_hasJumpPatternOn_swap (hl := G.T.hl) (G.T.one i.1) hK.jumpNormalForm (tyW (J i.1)) (i.2.val + 1) _ _
    (W_le G.T q i.1) (hP i.1)
  refine ⟨G.T.mv q i.1 h, (G.ParahoricLevels i).LP.inv q i.1 h (by rw [sigP_self]; exact hh), ?_⟩
  refine (WC _ _ (card_update J hJ i.1 _)).1.2 fun a => ?_
  by_cases ha : a = i.1
  · subst ha
    rw [Function.update_self, subsetType_map_adjacentTransposition, W₁_self, W₂_self]; exact hPh
  · rw [Function.update_of_ne ha, W₁_ne _ _ ha, W₂_ne _ _ ha]; exact hP a

theorem uniq (hK : LocalHeckeResults) (hw : WordsAndTubes) (i : InnerVertexIndex ι) (J : ι → Finset Ixh) (hJ : ∀ a, (J a).card = Rank.r)
    (hc : cellDegreeVector J ∈ cells ι)
    (hblk : (tyW (J i.1) ⟨i.2.val, by have := i.2.isLt; omega⟩ = 2 ∧
        tyW (J i.1) ⟨i.2.val + 1, by have := i.2.isLt; omega⟩ = 0) ∨
      (tyW (J i.1) ⟨i.2.val, by have := i.2.isLt; omega⟩ = 0 ∧
        tyW (J i.1) ⟨i.2.val + 1, by have := i.2.isLt; omega⟩ = 2))
    (x₁ x₂ : G.X.SpecialFibrePoints₂) (h₁ : x₁.pt ∈ G.Y (cellDegreeVector J)) (h₂ : x₂.pt ∈ G.Y (cellDegreeVector J))
    (e : x₁.map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov = x₂.map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov) : x₁ = x₂ := by
  have WC := fun p I hI => (hw E ι v l G.T).2.2.2.2.2.2.2.2.2.2 p I hI
  have hi2 := i.2.isLt
  obtain ⟨y₁, rfl⟩ := G.L.lift x₁
  obtain ⟨y₂, rfl⟩ := G.L.lift x₂
  obtain ⟨p₁, rfl⟩ := G.L.surj y₁
  obtain ⟨p₂, rfl⟩ := G.L.surj y₂
  rw [red_pt_mem_cell_iff G hc] at h₁ h₂
  have A₁ := (WC p₁ J hJ).2.1 h₁ i.1
  have A₂ := (WC p₂ J hJ).2.1 h₂ i.1
  have P₁ := (WC p₁ J hJ).1.1 h₁ i.1
  have P₂ := (WC p₂ J hJ).1.1 h₂ i.1
  rw [← parahoric_pt_red, ← parahoric_pt_red] at e
  obtain ⟨k, hk, hS⟩ := (G.ParahoricLevels i).rd.s₂ p₁ p₂ A₁.2 e
  have hk' : k ∈ ParahoricSubgroup (v i.1) l G.T.hl (indicesExcept (i.2.val + 1)) := by
    have := hk; rw [sigP_self] at this; exact this
  have hW := G.T.Sim_W i.1 _ _ hS
  rw [W₁_self, W₂_self] at hW
  have hB : G.T.Blk (G.T.mv p₁ i.1 k) i.1 := by
    unfold Tow.Blk; rw [W₁_self, W₂_self, hW.1, hW.2]; exact A₂.2
  have hSm : ∀ b, b = 0 ∨ b ∈ sAll → SameInv (G.T.W₁ (G.T.mv p₁ i.1 k) i.1) (G.T.W₂ (G.T.mv p₁ i.1 k) i.1)
      (k⁻¹ * dlt (v i.1) l G.T.hl b) (1 * dlt (v i.1) l G.T.hl b) := by
    intro b hb
    rw [one_mul, W₁_self, W₂_self, ← A₁.1]
    by_cases hbi : b = i.2.val + 1
    · subst hbi
      refine SameInvariantsBlock.same_blk (G.T.one i.1) hK.jumpNormalForm _ (by omega) ?_ ?_ hk' _ ⟨i.2.val, by omega⟩
        ⟨i.2.val + 1, by omega⟩ rfl rfl ?_ ?_ ?_
      · rcases Nat.eq_zero_or_pos i.2.val with h0 | h0
        · left; omega
        · right; right; exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
      · by_cases h2 : i.2.val + 1 + 1 = 2 * Rank.r
        · right; left; exact h2
        · right; right; exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
      · rw [hW.1, (P₁ _ trivial).1, (P₂ _ trivial).1]
      · rw [hW.1, (P₁ _ trivial).1, (P₂ _ trivial).1]
      · rw [(P₁ _ trivial).1, (P₁ _ trivial).1]
        rcases hblk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    · refine same_off (S := indicesExcept (i.2.val + 1)) ?_ hk' _ _
      rcases hb with h0 | ⟨h1, h2⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inr ⟨⟨h1, h2, hbi⟩, h2⟩)
  have hr := (G.rd i.1).s₁ (G.T.mv p₁ i.1 k) p₂ k⁻¹ 1 hS hB hSm
  rwa [mv_mul, mul_inv_cancel, mv_one, mv_one] at hr
end SwapPermutationUniqueness
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open ParahoricSubspaceMoving IwahoriJumpCosets JumpPatternSwap ParahoricCellMembership SwapPermutationUniqueness
variable [Rank]

theorem cellG (h : LocalHeckeResults) (hw : WordsAndTubes) : NonOrdinaryLocusTwoCells := by
  intro E _ _ ι _ _ v l O K _ _ _ _ ν n G d i hsw
  have WC := fun p I hI => (hw E ι v l G.T).2.2.2.2.2.2.2.2.2.2 p I hI
  obtain ⟨I, hcard, rfl, hAtB, hbump, htyW⟩ := (hw E ι v l G.T).2.2.2.2.2.2.1 d i hsw
  have hi2 := i.2.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨p, rfl⟩ := G.L.surj y
    rw [← (G.ParahoricLevels i).pt_p] at hy ⊢
    rw [mem_parahoric_cell_iff G i hsw] at hy
    rw [(G.ParahoricLevels i).Z_mem, not_not, G.deg_eq]
    exact (((WC p I hcard).2.2 i hAtB).2 hy).2.1
  · intro g y' y hR
    obtain ⟨p, rfl⟩ := (G.ParahoricLevels i).LP.surj y
    have : ∃ (b : ι) (hh : LocalGL₃ (v b)), y' = (G.ParahoricLevels i).LP.pt (G.T.mv p b hh) := by
      cases g with
      | none => obtain ⟨k, -, e⟩ := (G.ParahoricLevels i).cntT.rel p y' hR; exact ⟨_, _, e⟩
      | some g => obtain ⟨k, -, e⟩ := ((G.ParahoricLevels i).cntU g).rel p y' hR; exact ⟨_, _, e⟩
    obtain ⟨b, hh, rfl⟩ := this
    rw [(G.ParahoricLevels i).Z_mem, (G.ParahoricLevels i).Z_mem, ne_eq, ne_eq, eq_mv]
  · rintro ⟨⟨b, jj⟩, hg⟩ y' y hR hy' hy hdeg
    obtain ⟨p, rfl⟩ := G.L.surj y
    obtain ⟨k, hk, rfl⟩ := (G.cnt (b, jj)).rel p y' hR
    rw [← (G.ParahoricLevels i).pt_p, mem_parahoric_cell_iff G i hsw] at hy hy'
    rw [G.deg_eq] at hdeg ⊢
    have A3' := (WC (G.T.mv p b (k * G.T.lm b jj.val)) I hcard).2.2 i hAtB
    have hWp' := ((A3'.2 hy').2.1).2 (Or.inr hdeg)
    have hWp := (eq_mv G.T p i.1 b _).1 hWp'
    rcases (((WC p I hcard).2.2 i hAtB).2 hy).2.1.1 hWp with h0 | h1
    · exfalso
      have hfull : ∀ j : InnerVertexIndex ι, G.T.dg p j.1 (j.2.val + 1) = cellDegreeVector I j := by
        intro j
        by_cases hj : j = i
        · subst hj; exact h0
        · exact hy j hj
      have hPp := (WC p I hcard).1.1 hfull
      have hoff := A3'.1.1 hy'
      have hPp' : ∀ a, HasJumpPatternOn (fun _ => True) (tyW (I a)) (G.T.W₁ (G.T.mv p b (k * G.T.lm b jj.val)) a)
          (G.T.W₂ (G.T.mv p b (k * G.T.lm b jj.val)) a) := by
        intro a
        by_cases ha : a = i.1
        · subst ha
          by_cases hb : b = i.1
          · subst hb
            have hne : jj.val ≠ i.2.val + 1 := by
              intro e; apply hg; exact Prod.ext rfl (Fin.ext e)
            have h2 := hoff.2
            rw [W₁_self, W₂_self] at h2 ⊢
            exact hasJumpPatternOn_univ_mvW_mul_lam (G.T.one i.1) h.cosU h.jumpNormalForm h.outU _ (i.2.val + 1) (by omega) (by omega) jj.val
              (by have := jj.isLt; omega) hne _ _ (W_le G.T p i.1) (hPp i.1) hk h2
          · rw [W₁_ne _ _ (Ne.symm hb), W₂_ne _ _ (Ne.symm hb)]; exact hPp i.1
        · exact hoff.1 a ha
      have := (WC _ I hcard).1.2 hPp' i
      rw [this] at hdeg
      linarith
    · exact h1
  · intro ε x hx hZ
    obtain ⟨y0, hy0⟩ := (G.ParahoricLevels i).LP.lift x
    obtain ⟨q, rfl⟩ := (G.ParahoricLevels i).LP.surj y0
    subst hy0
    rw [mem_parahoric_cell_iff G i hsw] at hx
    rw [(G.ParahoricLevels i).Z_mem, not_not] at hZ
    have hdq := (((WC q I hcard).2.2 i hAtB).2 hx).2.1.1 hZ
    obtain ⟨I'', hI''⟩ : ∃ I'', I'' = Function.update I i.1 ((I i.1).map (adjacentTransposition (i.2.val + 1)).toEmbedding) :=
      ⟨_, rfl⟩
    have hc'' : ∀ a, (I'' a).card = Rank.r := by rw [hI'']; exact card_update I hcard i.1 (i.2.val + 1)
    rw [← hI''] at hbump
    have bm : adjacentTransposition (i.2.val + 1) ⟨i.2.val, by omega⟩ = ⟨i.2.val + 1, by omega⟩ := adjacentTransposition_succ_apply _ (by omega)
    have bp : adjacentTransposition (i.2.val + 1) ⟨i.2.val + 1, by omega⟩ = ⟨i.2.val, by omega⟩ := by
      rw [← bm, adjacentTransposition_involutive]
    have blkI : (tyW (I i.1) ⟨i.2.val, by omega⟩ = 2 ∧ tyW (I i.1) ⟨i.2.val + 1, by omega⟩ = 0) ∨
        (tyW (I i.1) ⟨i.2.val, by omega⟩ = 0 ∧ tyW (I i.1) ⟨i.2.val + 1, by omega⟩ = 2) :=
      Or.inl ⟨(hAtB _).1 rfl, (hAtB _).2 rfl⟩
    have blkI'' : (tyW (I'' i.1) ⟨i.2.val, by omega⟩ = 2 ∧ tyW (I'' i.1) ⟨i.2.val + 1, by omega⟩ = 0) ∨
        (tyW (I'' i.1) ⟨i.2.val, by omega⟩ = 0 ∧ tyW (I'' i.1) ⟨i.2.val + 1, by omega⟩ = 2) := by
      have e : tyW (I'' i.1) = tyW (I i.1) ∘ adjacentTransposition (i.2.val + 1) := by
        rw [hI'', Function.update_self, subsetType_map_adjacentTransposition]
      rw [e]; simp only [Function.comp, bm, bp]
      exact Or.inr ⟨(hAtB _).2 rfl, (hAtB _).1 rfl⟩
    have fin : ∀ J : ι → Finset Ixh, (∀ a, (J a).card = Rank.r) → cellDegreeVector J = side (cellDegreeVector I) i ε →
        ((tyW (J i.1) ⟨i.2.val, by omega⟩ = 2 ∧ tyW (J i.1) ⟨i.2.val + 1, by omega⟩ = 0) ∨
          (tyW (J i.1) ⟨i.2.val, by omega⟩ = 0 ∧ tyW (J i.1) ⟨i.2.val + 1, by omega⟩ = 2)) →
        ∀ q', (G.ParahoricLevels i).LP.pt q' = (G.ParahoricLevels i).LP.pt q → (∀ j : InnerVertexIndex ι, G.T.dg q' j.1 (j.2.val + 1) = cellDegreeVector J j) →
        ∃! x' : G.X.SpecialFibrePoints₂, x'.pt ∈ G.Y (side (cellDegreeVector I) i ε) ∧
          x'.map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov = ((G.ParahoricLevels i).LP.pt q).red := by
      intro J hJ hD hb q' hq' hf
      have hcJ : cellDegreeVector J ∈ cells ι := by
        rw [hD]; cases ε
        · rw [side_false]; exact hsw.1
        · rw [side_true]; exact hsw.2
      rw [← hD]
      refine ⟨(G.L.pt q').red, ⟨(red_pt_mem_cell_iff G hcJ q').2 hf, ?_⟩, ?_⟩
      · rw [← parahoric_pt_red, hq']
      · rintro x2 ⟨h2, e2⟩
        exact uniq G h hw i J hJ hcJ hb x2 _ h2 ((red_pt_mem_cell_iff G hcJ q').2 hf) (by rw [e2, ← parahoric_pt_red, hq'])
    have hfull : G.T.dg q i.1 (i.2.val + 1) = cellDegreeVector I i → ∀ j : InnerVertexIndex ι, G.T.dg q j.1 (j.2.val + 1) = cellDegreeVector I j := by
      intro h0 j
      by_cases hj : j = i
      · rw [hj]; exact h0
      · exact hx j hj
    have hfull'' : G.T.dg q i.1 (i.2.val + 1) = cellDegreeVector I i + 1 →
        ∀ j : InnerVertexIndex ι, G.T.dg q j.1 (j.2.val + 1) = cellDegreeVector I'' j := by
      intro h1 j
      rw [← hbump]
      by_cases hj : j = i
      · rw [hj]; simpa [bump] using h1
      · simpa [bump, hj] using hx j hj
    cases ε
    · rcases hdq with h0 | h1
      · exact fin I hcard (side_false _ _).symm blkI q rfl (hfull h0)
      · obtain ⟨q', hq', hf⟩ := swap_full G h hw i I'' hc'' q (hfull'' h1)
        rw [hI'', update_update_map_swap_self] at hf
        exact fin I hcard (side_false _ _).symm blkI q' hq' hf
    · rcases hdq with h0 | h1
      · obtain ⟨q', hq', hf⟩ := swap_full G h hw i I hcard q (hfull h0)
        rw [← hI''] at hf
        exact fin I'' hc'' (by rw [side_true, hbump]) blkI'' q' hq' hf
      · exact fin I'' hc'' (by rw [side_true, hbump]) blkI'' q rfl (hfull'' h1)
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
variable [Rank]
namespace MiddleJumpIndex
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

theorem mid_jump {l : ℕ} (hl : l ≠ 0) (hd : DegOne u l) {τ : Ixh → Fin 3} {i : ℕ} (hi : 1 ≤ i ∧ i < 2 * Rank.r)
    (h0 : τ ⟨i, hi.2⟩ = 0) (N : PairAcrossCut i → Fin l) (hN : ¬ NoMid N) :
    Jmp (mvW (upR u l hl i N) (coordinateSubspace₃ u τ 0)) ⟨i - 1, by omega⟩ := by
  set bi : Ixh := ⟨i, hi.2⟩ with hbi
  set m : Ixh → DefiniteUnitaryGroup.Ew E u := fun c => if h : c.val < i then ((N ⟨(c, bi), h, le_rfl⟩).val : DefiniteUnitaryGroup.Ew E u) else 0 with hm
  set y : VLf u := fun c => if c = bi then (l : DefiniteUnitaryGroup.Ew E u) else -m c with hy
  have hv : (upR u l hl i N).val = (1 + cutMatrix i (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u))) *
      Matrix.diagonal (fun c : Ixh => (l : DefiniteUnitaryGroup.Ew E u) ^ (if c.val < i then (1 : ℤ) else 0)) := rfl
  have hw : Matrix.diagonal (fun c : Ixh => (l : DefiniteUnitaryGroup.Ew E u) ^ (if c.val < i then (1 : ℤ) else 0)) *ᵥ y =
      fun c => if c = bi then (l : DefiniteUnitaryGroup.Ew E u) else -((l : DefiniteUnitaryGroup.Ew E u) * m c) := by
    funext c
    rw [Matrix.mulVec_diagonal]
    by_cases e : c = bi
    · rw [e]; simp [hy, hbi]
    · by_cases hc : c.val < i
      · simp [hy, e, hc]
      · have : m c = 0 := by simp [hm, hc]
        simp [hy, e, this]
  have hmul : ∀ b : Ixh, b ≠ bi → ((upR u l hl i N).val *ᵥ y) b = 0 := by
    intro b hb
    rw [hv, ← Matrix.mulVec_mulVec, hw, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, if_neg hb]
    have hs : (cutMatrix i (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u)) *ᵥ
        fun c => if c = bi then (l : DefiniteUnitaryGroup.Ew E u) else -((l : DefiniteUnitaryGroup.Ew E u) * m c)) b = (l : DefiniteUnitaryGroup.Ew E u) * m b := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single bi]
      · by_cases hb' : b.val < i
        · simp [cutMatrix, hb', hm, hbi, mul_comm]
        · simp [cutMatrix, hb', hm]
      · intro c _ hc
        by_cases hci : c.val < i
        · have : ¬ (b.val < i ∧ i ≤ c.val) := fun h => by omega
          simp [cutMatrix, this]
        · have hci' : i < c.val := by
            rcases Nat.lt_or_ge i c.val with h | h
            · exact h
            · exact absurd (Fin.ext (by simp [hbi]; omega)) hc
          have : m c = 0 := by simp [hm, show ¬ c.val < i by omega]
          simp [hc, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hs]; ring
  obtain ⟨x, hx, hxN⟩ : ∃ x, Mid x ∧ (N x).val ≠ 0 := by
    by_contra h; push Not at h; exact hN h
  have hxe : x = ⟨(⟨i - 1, by omega⟩, bi), by show i - 1 < i; omega, le_rfl⟩ := by
    obtain ⟨⟨a, b⟩, hab⟩ := x
    simp only [Mid] at hx
    congr 2 <;> exact Fin.ext (by simp [hbi]; omega)
  have hp := OrdinaryLimitValuation.l_prime hd
  have hl1 : WithZero.exp (-1 : ℤ) < 1 := by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  refine ⟨y, ?_, fun c => ?_, ?_, fun c hc => ?_⟩
  · show (upR u l hl i N).val *ᵥ y ∈ coordinateSubspace₃ u τ 0
    intro b hb
    refine hmul b fun e => ?_
    rw [e, h0] at hb; exact lt_irrefl _ hb
  · simp only [hy, hm]
    split_ifs
    · exact IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat l
    · rw [Valuation.map_neg]; exact IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat _
    · simp
  · have hne : (⟨i - 1, by omega⟩ : Ixh) ≠ bi := fun e => by have := congrArg Fin.val e; simp [hbi] at this; omega
    simp only [hy, if_neg hne, hm, Valuation.map_neg, show i - 1 < i by omega, dif_pos]
    rw [← hxe]
    refine IwahoriModel.AdelicLattices.LevelSubgroupIntegrality.v_unit hp hd.2 fun hdv => hxN ?_
    exact Nat.eq_zero_of_dvd_of_lt hdv (N x).isLt
  · by_cases e : c = bi
    · simp only [hy, if_pos e]; rw [hd.2]; exact hl1
    · have hci : ¬ c.val < i := by
        intro h; have := Fin.lt_def.1 hc; simp at this; exact e (by omega)
      simp [hy, e, hm, hci]

end MiddleJumpIndex
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
variable [Rank]
namespace CoordinateSubspacePattern
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

theorem moveSubspace_mul_eq (g h : LocalGL₃ u) (W : Subs u) : mvW (g * h) W = mvW h (mvW g W) := by
  ext y; simp [mvW, Matrix.mulVec_mulVec]

theorem moveSubspace_one_eq (W : Subs u) : mvW (1 : LocalGL₃ u) W = W := by
  ext y; simp [mvW]

theorem coordinateSubspace_one_eq_zero {τ : Ixh → Fin 3} (hτ : ∀ b, τ b ≠ 1) : coordinateSubspace₃ u τ 1 = coordinateSubspace₃ u τ 0 := by
  ext y
  simp only [coordinateSubspace₃, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  have key : ∀ b, (1 : Fin 3) < τ b ↔ (0 : Fin 3) < τ b := fun b => by
    have := hτ b; revert this; generalize τ b = c; revert c; decide
  exact ⟨fun h b hb => h b ((key b).2 hb), fun h b hb => h b ((key b).1 hb)⟩

theorem subsetType_ne_one (I : Finset Ixh) (b : Ixh) : tyW I b ≠ 1 := by
  unfold tyW; split_ifs <;> decide

theorem adjacentTransposition_apply_apply (i : ℕ) (b : Ixh) : adjacentTransposition i (adjacentTransposition i b) = b := by
  unfold adjacentTransposition; split_ifs <;> simp

theorem comp_adjacentTransposition_twice (τ : Ixh → Fin 3) (i : ℕ) : (τ ∘ adjacentTransposition i) ∘ adjacentTransposition i = τ := by
  funext b; simp [adjacentTransposition_apply_apply]

theorem adjacentTransposition_apply_of_off {i : ℕ} (hi : 1 ≤ i ∧ i < 2 * Rank.r) {b : Ixh} (hb : IsOffBlock i b) : adjacentTransposition i b = b := by
  unfold adjacentTransposition; rw [dif_pos hi]
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
  · intro h; have := congrArg Fin.val h; simp at this; exact hb.1 (by omega)
  · intro h; have := congrArg Fin.val h; simp at this; exact hb.2 this

theorem atB_swap {τ : Ixh → Fin 3} {i : ℕ} (hi : 1 ≤ i ∧ i < 2 * Rank.r) (h : AtB τ i 2 0) : AtB (τ ∘ adjacentTransposition i) i 0 2 := by
  intro b
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · have e : b = ⟨i - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [e]
    simp only [Function.comp, adjacentTransposition, dif_pos hi, Equiv.swap_apply_left]
    exact (h ⟨i, hi.2⟩).2 rfl
  · have e : b = ⟨i, hi.2⟩ := Fin.ext hb
    rw [e]
    simp only [Function.comp, adjacentTransposition, dif_pos hi, Equiv.swap_apply_right]
    exact (h ⟨i - 1, by omega⟩).1 (by simp; omega)

theorem ne_one_comp {τ : Ixh → Fin 3} (hτ : ∀ b, τ b ≠ 1) (σ : Equiv.Perm Ixh) (b : Ixh) : (τ ∘ σ) b ≠ 1 := hτ _

theorem hasJumpPatternOn_congr {K : Ixh → Prop} {τ τ' : Ixh → Fin 3} {W₁ W₂ : Subs u} (h : HasJumpPatternOn K τ W₁ W₂)
    (e : ∀ b, K b → τ b = τ' b) : HasJumpPatternOn K τ' W₁ W₂ := fun b hb => by rw [← e b hb]; exact h b hb

theorem hasJumpPatternOn_crd_zero_of_ne_one {τ : Ixh → Fin 3} (hτ : ∀ b, τ b ≠ 1) (hJ : ∀ (t : Fin 3) (b : Ixh), Jmp (coordinateSubspace₃ u τ t) b ↔ τ b ≤ t)
    (K : Ixh → Prop) : HasJumpPatternOn K τ (coordinateSubspace₃ u τ 0) (coordinateSubspace₃ u τ 0) := fun b _ => by
  rw [hJ]
  have := hτ b
  constructor
  · revert this; generalize τ b = c; revert c; decide
  · revert this; generalize τ b = c; revert c; decide

theorem mid_jump {l : ℕ} (hl : l ≠ 0) (hd : DegOne u l) {τ : Ixh → Fin 3} {i : ℕ} (hi : 1 ≤ i ∧ i < 2 * Rank.r)
    (h0 : τ ⟨i, hi.2⟩ = 0) (N : PairAcrossCut i → Fin l) (hN : ¬ NoMid N) :
    Jmp (mvW (upR u l hl i N) (coordinateSubspace₃ u τ 0)) ⟨i - 1, by omega⟩ :=
  MiddleJumpIndex.mid_jump hl hd hi h0 N hN

end CoordinateSubspacePattern
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField CategoryTheory
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open NearbyCycles (IntegralModel₂ ModelCorrespondence)
variable [Rank]
namespace MovedPointCellMembership
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ}

theorem mv_mv (T : Tow v l) (p : T.P) (a : ι) (g h : LocalGL₃ (v a)) : T.mv (T.mv p a g) a h = T.mv p a (g * h) := by
  unfold Tow.mv; rw [← T.act_mul, Pi.mulSingle_mul]

theorem W₁_self (T : Tow v l) (p : T.P) (a : ι) (g : LocalGL₃ (v a)) : T.W₁ (T.mv p a g) a = mvW g (T.W₁ p a) := by
  unfold Tow.mv; rw [T.W₁_act, Pi.mulSingle_eq_same]

theorem W₂_self (T : Tow v l) (p : T.P) (a : ι) (g : LocalGL₃ (v a)) : T.W₂ (T.mv p a g) a = mvW g (T.W₂ p a) := by
  unfold Tow.mv; rw [T.W₂_act, Pi.mulSingle_eq_same]

theorem w1_mv_of_ne (T : Tow v l) (p : T.P) {a a' : ι} (h : a' ≠ a) (g : LocalGL₃ (v a)) : T.W₁ (T.mv p a g) a' = T.W₁ p a' := by
  unfold Tow.mv; rw [T.W₁_act, Pi.mulSingle_eq_of_ne h, CoordinateSubspacePattern.moveSubspace_one_eq]

theorem w2_mv_of_ne (T : Tow v l) (p : T.P) {a a' : ι} (h : a' ≠ a) (g : LocalGL₃ (v a)) : T.W₂ (T.mv p a g) a' = T.W₂ p a' := by
  unfold Tow.mv; rw [T.W₂_act, Pi.mulSingle_eq_of_ne h, CoordinateSubspacePattern.moveSubspace_one_eq]

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K]

theorem red_map {A B : IntegralModel₂ O K} (y : A.Pt) (f : A.M ⟶ B.M) (h : f ≫ B.f = A.f) :
    (y.map f h).red = y.red.map f h := Subtype.ext (CategoryTheory.Category.assoc _ _ _).symm

theorem parahoricSubgroup_mono₂ (u : AutomorphyLiftingStatement.Pl E) (hl : l ≠ 0) {S S' : Set ℕ} (h : S ⊆ S') : ParahoricSubgroup u l hl S' ≤ ParahoricSubgroup u l hl S := by
  unfold ParahoricSubgroup
  refine inf_le_inf_left _ ?_
  exact le_iInf₂ fun b hb => iInf₂_le b (h hb)

theorem sAll_sub (i : ℕ) : indicesExcept i ⊆ sAll := fun _ hb => ⟨hb.1, hb.2.1⟩

theorem lev_P (T : Tow v l) (i : InnerVertexIndex ι) : T.lev i.1 (levelForgettingVertex i i.1) = ParahoricSubgroup (v i.1) l T.hl (indicesExcept (i.2.val + 1)) := by
  simp [Tow.lev, levelForgettingVertex]

variable {ν : NearbyCycles.TraitValuation O} {n : ℕ}

theorem red_pt_mem_parahoric_cell_iff (G : GeometricHeckeSystem v l K ν n) {d : InnerVertexIndex ι → ℕ} {i : InnerVertexIndex ι} (hs : Swb d i) (q : G.T.P) :
    ((G.ParahoricLevels i).LP.pt q).red.pt ∈ (G.ParahoricLevels i).YP d ↔ ∀ j : InnerVertexIndex ι, j ≠ i → G.T.dg q j.1 (j.2.val + 1) = d j := by
  rw [((G.ParahoricLevels i).lim d hs).mem]
  constructor
  · intro h j hj
    have := h ⟨j, hj⟩
    rw [(G.ParahoricLevels i).pt_p, (G.ParahoricLevels i).deg_p, G.deg_eq] at this
    exact_mod_cast this
  · intro h j
    rw [(G.ParahoricLevels i).pt_p, (G.ParahoricLevels i).deg_p, G.deg_eq, h j.1 j.2]

theorem mem_Y (G : GeometricHeckeSystem v l K ν n) {d : InnerVertexIndex ι → ℕ} (hd : d ∈ cells ι) (q : G.T.P) :
    (G.L.pt q).red.pt ∈ G.Y d ↔ ∀ j : InnerVertexIndex ι, G.T.dg q j.1 (j.2.val + 1) = d j := by
  rw [(G.lim d hd).mem]
  simp only [G.deg_eq]

end MovedPointCellMembership
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField CategoryTheory
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open NearbyCycles (IntegralModel₂ ModelCorrespondence)
variable [Rank]
namespace SwappableCellType
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ}

theorem w_cell (hw : WordsAndTubes) (T : Tow v l) (p : T.P) (I : ι → Finset Ixh) (hI : ∀ a, (I a).card = Rank.r) :
    (∀ j : InnerVertexIndex ι, T.dg p j.1 (j.2.val + 1) = cellDegreeVector I j) ↔
      ∀ a, HasJumpPatternOn (fun _ => True) (tyW (I a)) (T.W₁ p a) (T.W₂ p a) :=
  ((hw E ι v l T).2.2.2.2.2.2.2.2.2.2 p I hI).1

theorem w_blk (hw : WordsAndTubes) (T : Tow v l) (p : T.P) (I : ι → Finset Ixh) (hI : ∀ a, (I a).card = Rank.r) (i : InnerVertexIndex ι)
    (hA : AtB (tyW (I i.1)) (i.2.val + 1) 2 0) (h : ∀ j : InnerVertexIndex ι, j ≠ i → T.dg p j.1 (j.2.val + 1) = cellDegreeVector I j) :
    HasJumpPatternOn (IsOffBlock (i.2.val + 1)) (tyW (I i.1)) (T.W₁ p i.1) (T.W₂ p i.1) ∧ T.Blk p i.1 :=
  ⟨((((hw E ι v l T).2.2.2.2.2.2.2.2.2.2 p I hI).2.2 i hA).1.1 h).2,
    ((((hw E ι v l T).2.2.2.2.2.2.2.2.2.2 p I hI).2.2 i hA).2 h).1⟩

theorem w_blk_iff (hw : WordsAndTubes) (T : Tow v l) (p : T.P) (I : ι → Finset Ixh) (hI : ∀ a, (I a).card = Rank.r) (i : InnerVertexIndex ι)
    (hA : AtB (tyW (I i.1)) (i.2.val + 1) 2 0) :
    (∀ j : InnerVertexIndex ι, j ≠ i → T.dg p j.1 (j.2.val + 1) = cellDegreeVector I j) ↔
      (∀ a, a ≠ i.1 → HasJumpPatternOn (fun _ => True) (tyW (I a)) (T.W₁ p a) (T.W₂ p a)) ∧
      HasJumpPatternOn (IsOffBlock (i.2.val + 1)) (tyW (I i.1)) (T.W₁ p i.1) (T.W₂ p i.1) :=
  (((hw E ι v l T).2.2.2.2.2.2.2.2.2.2 p I hI).2.2 i hA).1

theorem w_eq (hw : WordsAndTubes) (T : Tow v l) (p : T.P) (I : ι → Finset Ixh) (hI : ∀ a, (I a).card = Rank.r) (i : InnerVertexIndex ι)
    (hA : AtB (tyW (I i.1)) (i.2.val + 1) 2 0) (h : ∀ j : InnerVertexIndex ι, j ≠ i → T.dg p j.1 (j.2.val + 1) = cellDegreeVector I j) :
    T.W₁ p i.1 = T.W₂ p i.1 ↔ T.dg p i.1 (i.2.val + 1) = cellDegreeVector I i ∨ T.dg p i.1 (i.2.val + 1) = cellDegreeVector I i + 1 :=
  ((((hw E ι v l T).2.2.2.2.2.2.2.2.2.2 p I hI).2.2 i hA).2 h).2.1

theorem exists_type_of_swappable (hw : WordsAndTubes) (T : Tow v l) {d : InnerVertexIndex ι → ℕ} {i : InnerVertexIndex ι} (hs : Swb d i) :
    ∃ I : ι → Finset Ixh, (∀ a, (I a).card = Rank.r) ∧ d = cellDegreeVector I ∧ AtB (tyW (I i.1)) (i.2.val + 1) 2 0 ∧
    bump d i = cellDegreeVector (Function.update I i.1 ((I i.1).map (adjacentTransposition (i.2.val + 1)).toEmbedding)) ∧
    tyW ((I i.1).map (adjacentTransposition (i.2.val + 1)).toEmbedding) = tyW (I i.1) ∘ adjacentTransposition (i.2.val + 1) :=
  (hw E ι v l T).2.2.2.2.2.2.1 d i hs

theorem card_update (I : ι → Finset Ixh) (hI : ∀ a, (I a).card = Rank.r) (a : ι) (σ : Equiv.Perm Ixh) :
    ∀ a', (Function.update I a ((I a).map σ.toEmbedding) a').card = Rank.r := fun a' => by
  by_cases h : a' = a
  · subst h; simp [hI]
  · simp [Function.update_of_ne h, hI]

end SwappableCellType
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField CategoryTheory
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open NearbyCycles (IntegralModel₂ ModelCorrespondence)
variable [Rank]
namespace SwapCellConfiguration
open CoordinateSubspacePattern MovedPointCellMembership SwappableCellType
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ}
  {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] {ν : NearbyCycles.TraitValuation O} {n : ℕ}

structure Ctx (G : GeometricHeckeSystem v l K ν n) (d : InnerVertexIndex ι → ℕ) (i : InnerVertexIndex ι) where
  hs : Swb d i
  I : ι → Finset Ixh
  hI : ∀ a, (I a).card = Rank.r
  hdI : d = cellDegreeVector I
  hAt : AtB (tyW (I i.1)) (i.2.val + 1) 2 0
  hbI : bump d i = cellDegreeVector (Function.update I i.1 ((I i.1).map (adjacentTransposition (i.2.val + 1)).toEmbedding))
  hty : tyW ((I i.1).map (adjacentTransposition (i.2.val + 1)).toEmbedding) = tyW (I i.1) ∘ adjacentTransposition (i.2.val + 1)
  p₀ : G.T.P
  hW₁ : G.T.W₁ p₀ i.1 = coordinateSubspace₃ (v i.1) (tyW (I i.1) ∘ adjacentTransposition (i.2.val + 1)) 0
  hW₂ : G.T.W₂ p₀ i.1 = coordinateSubspace₃ (v i.1) (tyW (I i.1) ∘ adjacentTransposition (i.2.val + 1)) 0
  jumpPattern_of_ne : ∀ a, a ≠ i.1 → HasJumpPatternOn (fun _ => True) (tyW (I a)) (G.T.W₁ p₀ a) (G.T.W₂ p₀ a)

abbrev adjacentSwapMatrix (i : InnerVertexIndex ι) : LocalGL₃ (v i.1) := localPermutationMatrix₂ (v i.1) (adjacentTransposition (i.2.val + 1))

section gen
variable (hk : LocalHeckeResults) {u : AutomorphyLiftingStatement.Pl E} (hl : l ≠ 0) (hd : DegOne u l)
include hk hl hd
theorem jump_crd_iff_le (τ : Ixh → Fin 3) (t : Fin 3) (b : Ixh) : Jmp (coordinateSubspace₃ u τ t) b ↔ τ b ≤ t :=
  (hk.jumpNormalForm E u l hl hd).2.2.2.1 τ t b
theorem fix (τ : Ixh → Fin 3) (t : Fin 3) {g : LocalGL₃ u} (hg : InPar τ g) : mvW g (coordinateSubspace₃ u τ t) = coordinateSubspace₃ u τ t :=
  ((hk.jumpNormalForm E u l hl hd).2.2.2.2.1 τ t g hg).1
theorem move_permutation_coordinateSubspace (τ : Ixh → Fin 3) (t : Fin 3) (σ : Equiv.Perm Ixh) : mvW (localPermutationMatrix₂ u σ) (coordinateSubspace₃ u τ t) = coordinateSubspace₃ u (τ ∘ σ) t :=
  (hk.jumpNormalForm E u l hl hd).2.2.2.2.2.1 τ t σ
theorem transposition_mem_parahoricSubgroup (j : ℕ) : localPermutationMatrix₂ u (adjacentTransposition j) ∈ ParahoricSubgroup u l hl (indicesExcept j) :=
  (hk.jumpNormalForm E u l hl hd).2.2.2.2.2.2.2.1 _
theorem inPar_upR_of_admU (τ : Ixh → Fin 3) {j : ℕ} (N : PairAcrossCut j → Fin l) (hA : IsUpperAdmissible τ N) : InPar τ (upR u l hl j N) :=
  (hk.outU E u l hl hd τ j N).1 hA
end gen

theorem hi' (i : InnerVertexIndex ι) : 1 ≤ i.2.val + 1 ∧ i.2.val + 1 < 2 * Rank.r := ⟨by omega, by have := i.2.isLt; omega⟩

namespace Ctx
variable {G : GeometricHeckeSystem v l K ν n} {d : InnerVertexIndex ι → ℕ} {i : InnerVertexIndex ι} (c : Ctx G d i)
abbrev τ : Ixh → Fin 3 := tyW (c.I i.1) ∘ adjacentTransposition (i.2.val + 1)
abbrev C : Subs (v i.1) := coordinateSubspace₃ (v i.1) c.τ 0
def Good (h : LocalGL₃ (v i.1)) : Prop := mvW h c.C = c.C
abbrev P (h : LocalGL₃ (v i.1)) : G.T.P := G.T.mv c.p₀ i.1 h

theorem no1 (b : Ixh) : c.τ b ≠ 1 := subsetType_ne_one _ _
theorem subsetType_cell_ne_one (b : Ixh) : tyW (c.I i.1) b ≠ 1 := subsetType_ne_one _ _
theorem atB : AtB c.τ (i.2.val + 1) 0 2 := atB_swap (hi' i) c.hAt
theorem ττ : c.τ ∘ adjacentTransposition (i.2.val + 1) = tyW (c.I i.1) := comp_adjacentTransposition_twice _ _

theorem good_one : c.Good 1 := moveSubspace_one_eq _

variable (hk : LocalHeckeResults)
include hk

theorem good_mul {h g : LocalGL₃ (v i.1)} (hh : c.Good h) (hg : InPar c.τ g) : c.Good (h * g) := by
  unfold Good; rw [moveSubspace_mul_eq, hh]; exact fix hk G.T.hl (G.T.one i.1) _ _ hg

theorem good_U {h : LocalGL₃ (v i.1)} (hh : c.Good h) {j : ℕ} (N : PairAcrossCut j → Fin l) (hA : IsUpperAdmissible c.τ N) :
    c.Good (h * upR (v i.1) l G.T.hl j N) :=
  c.good_mul hk hh (inPar_upR_of_admU hk G.T.hl (G.T.one i.1) c.τ N hA)

theorem good_S {h : LocalGL₃ (v i.1)} (hh : c.Good h) (N : PairAcrossCut (i.2.val + 1) → Fin l)
    (hA : IsUpperAdmissible (c.τ ∘ adjacentTransposition (i.2.val + 1)) N ∧ NoMid N) :
    c.Good (h * (adjacentSwapMatrix i * upR (v i.1) l G.T.hl (i.2.val + 1) N * adjacentSwapMatrix i)) := by
  unfold Good; rw [moveSubspace_mul_eq, hh, moveSubspace_mul_eq, moveSubspace_mul_eq, move_permutation_coordinateSubspace hk G.T.hl (G.T.one i.1),
    fix hk G.T.hl (G.T.one i.1) _ _ (inPar_upR_of_admU hk G.T.hl (G.T.one i.1) _ N hA.1), move_permutation_coordinateSubspace hk G.T.hl (G.T.one i.1), comp_adjacentTransposition_twice]

theorem hasJumpPatternOn_of_good {h : LocalGL₃ (v i.1)} (hh : c.Good h) :
    HasJumpPatternOn (fun _ => True) c.τ (G.T.W₁ (c.P h) i.1) (G.T.W₂ (c.P h) i.1) := by
  rw [W₁_self, W₂_self, c.hW₁, c.hW₂]
  change HasJumpPatternOn _ c.τ (mvW h c.C) (mvW h c.C)
  rw [hh]; exact hasJumpPatternOn_crd_zero_of_ne_one c.no1 (jump_crd_iff_le hk G.T.hl (G.T.one i.1) c.τ) _

end Ctx
end SwapCellConfiguration
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField CategoryTheory
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open NearbyCycles (IntegralModel₂ ModelCorrespondence)
variable [Rank]
namespace CellPatternEquivalence
open CoordinateSubspacePattern MovedPointCellMembership SwappableCellType SwapCellConfiguration
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ}
  {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] {ν : NearbyCycles.TraitValuation O} {n : ℕ}
  {G : GeometricHeckeSystem v l K ν n} {d : InnerVertexIndex ι → ℕ} {i : InnerVertexIndex ι} (c : Ctx G d i) (hk : LocalHeckeResults) (hw : WordsAndTubes)
include hk hw

theorem dg_eq_bump_of_good {h : LocalGL₃ (v i.1)} (hh : c.Good h) (j : InnerVertexIndex ι) :
    G.T.dg (c.P h) j.1 (j.2.val + 1) = (bump d i j : ℝ) := by
  rw [c.hbI]
  refine (w_cell hw _ _ _ (card_update _ c.hI _ _)).2 (fun a => ?_) j
  rcases eq_or_ne a i.1 with rfl | ha
  · rw [Function.update_self, c.hty]; exact c.hasJumpPatternOn_of_good hk hh
  · rw [Function.update_of_ne ha, w1_mv_of_ne _ _ ha, w2_mv_of_ne _ _ ha]; exact c.jumpPattern_of_ne a ha

theorem mem_parahoric_cell_of_good {h : LocalGL₃ (v i.1)} (hh : c.Good h) : ((G.ParahoricLevels i).LP.pt (c.P h)).red.pt ∈ (G.ParahoricLevels i).YP d :=
  (red_pt_mem_parahoric_cell_iff G c.hs _).2 fun j hj => by rw [dg_eq_bump_of_good c hk hw hh, bump, if_neg hj, add_zero]

omit hk hw in
theorem side_t : side d i true = bump d i := funext fun j => by simp [side, bump]
omit hk hw in
theorem side_f : side d i false = d := funext fun j => by simp [side]

theorem mem_cell_side_true_of_good {h : LocalGL₃ (v i.1)} (hh : c.Good h) : (G.L.pt (c.P h)).red.pt ∈ G.Y (side d i true) := by
  rw [side_t]; exact (mem_Y G c.hs.2 _).2 (dg_eq_bump_of_good c hk hw hh)

theorem mem_cell_side_false_of_eq_crd {h : LocalGL₃ (v i.1)} (hh : mvW h c.C = coordinateSubspace₃ (v i.1) (tyW (c.I i.1)) 0) :
    (G.L.pt (c.P h)).red.pt ∈ G.Y (side d i false) := by
  rw [side_f]
  refine (mem_Y G c.hs.1 _).2 fun j => ?_
  rw [congrFun c.hdI j]
  refine (w_cell hw _ _ _ c.hI).2 (fun a => ?_) j
  rcases eq_or_ne a i.1 with rfl | ha
  · rw [W₁_self, W₂_self, c.hW₁, c.hW₂]
    change HasJumpPatternOn _ _ (mvW h c.C) (mvW h c.C)
    rw [hh]
    exact hasJumpPatternOn_crd_zero_of_ne_one c.subsetType_cell_ne_one (jump_crd_iff_le hk G.T.hl (G.T.one _) _) _
  · rw [w1_mv_of_ne _ _ ha, w2_mv_of_ne _ _ ha]; exact c.jumpPattern_of_ne a ha

theorem patOn_of_mem_parahoric_cell (q : G.T.P) (hq : ((G.ParahoricLevels i).LP.pt q).red.pt ∈ (G.ParahoricLevels i).YP d) :
    HasJumpPatternOn (IsOffBlock (i.2.val + 1)) (tyW (c.I i.1)) (G.T.W₁ q i.1) (G.T.W₂ q i.1) ∧ G.T.Blk q i.1 := by
  refine w_blk hw _ _ _ c.hI i c.hAt fun j hj => ?_
  rw [(red_pt_mem_parahoric_cell_iff G c.hs q).1 hq j hj, congrFun c.hdI j]

theorem patOn_of_mem_cell_side_true (q : G.T.P) (hq : (G.L.pt q).red.pt ∈ G.Y (side d i true)) :
    HasJumpPatternOn (fun _ => True) c.τ (G.T.W₁ q i.1) (G.T.W₂ q i.1) := by
  rw [side_t] at hq
  have h1 := (mem_Y G c.hs.2 q).1 hq
  rw [c.hbI] at h1
  have := (w_cell hw _ _ _ (card_update _ c.hI _ _)).1 h1 i.1
  rwa [Function.update_self, c.hty] at this

theorem patOn_of_mem_cell_side_false (q : G.T.P) (hq : (G.L.pt q).red.pt ∈ G.Y (side d i false)) :
    HasJumpPatternOn (fun _ => True) (tyW (c.I i.1)) (G.T.W₁ q i.1) (G.T.W₂ q i.1) := by
  rw [side_f] at hq
  have h1 := (mem_Y G c.hs.1 q).1 hq
  exact (w_cell hw _ _ _ c.hI).1 (fun j => by rw [h1 j, congrFun c.hdI j]) i.1

end CellPatternEquivalence
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField CategoryTheory
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open NearbyCycles (IntegralModel₂ ModelCorrespondence)
variable [Rank]
namespace AdmissibleUnipotentSum
open CoordinateSubspacePattern MovedPointCellMembership SwappableCellType SwapCellConfiguration CellPatternEquivalence
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ}
  {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] {ν : NearbyCycles.TraitValuation O} {n : ℕ}
  {G : GeometricHeckeSystem v l K ν n} {d : InnerVertexIndex ι → ℕ} {i : InnerVertexIndex ι} (c : Ctx G d i)

theorem sum_filt {α M : Type} [Fintype α] [AddCommMonoid M] (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (g : α → M) (h : ∀ x, P x → ¬ Q x → g x = 0) (h' : ∀ x, Q x → P x) :
    ∑ x ∈ Finset.univ.filter P, g x = ∑ x ∈ Finset.univ.filter Q, g x := by
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hq : Q x
  · rw [if_pos (h' x hq), if_pos hq]
  · rw [if_neg hq]; by_cases hp : P x
    · rw [if_pos hp]; exact h x hp hq
    · rw [if_neg hp]

def R (h : LocalGL₃ (v i.1)) : (G.ParahoricLevels i).XP.SpecialFibrePoints₂ := ((G.ParahoricLevels i).LP.pt (c.P h)).red
def F (h : LocalGL₃ (v i.1)) : (G.ParahoricLevels i).XP.SpecialFibrePoints₂ →₀ ℤ :=
  if ((G.ParahoricLevels i).LP.pt (c.P h)).red.pt ∈ (G.ParahoricLevels i).YP d then Finsupp.single (R c h) 1 else 0

theorem F_inv (h : LocalGL₃ (v i.1)) (k : LocalGL₃ (v i.1)) (hk : k ∈ ParahoricSubgroup (v i.1) l G.T.hl (indicesExcept (i.2.val + 1))) :
    F c (h * k) = F c h := by
  have e : (G.ParahoricLevels i).LP.pt (c.P (h * k)) = (G.ParahoricLevels i).LP.pt (c.P h) := by
    rw [Ctx.P, ← mv_mv]; exact (G.ParahoricLevels i).LP.inv _ _ k (by rw [lev_P]; exact hk)
  simp only [F, R, e]

theorem R_inv (h : LocalGL₃ (v i.1)) (k : LocalGL₃ (v i.1)) (hk : k ∈ ParahoricSubgroup (v i.1) l G.T.hl (indicesExcept (i.2.val + 1))) :
    R c (h * k) = R c h := by
  have e : (G.ParahoricLevels i).LP.pt (c.P (h * k)) = (G.ParahoricLevels i).LP.pt (c.P h) := by
    rw [Ctx.P, ← mv_mv]; exact (G.ParahoricLevels i).LP.inv _ _ k (by rw [lev_P]; exact hk)
  simp only [R, e]

variable (hk : LocalHeckeResults) (hw : WordsAndTubes)
include hk hw

theorem F_good {h : LocalGL₃ (v i.1)} (hh : c.Good h) : F c h = Finsupp.single (R c h) 1 := by
  rw [F, if_pos (mem_parahoric_cell_of_good c hk hw hh)]

theorem F_ne {h : LocalGL₃ (v i.1)} (hF : F c h ≠ 0) : ((G.ParahoricLevels i).LP.pt (c.P h)).red.pt ∈ (G.ParahoricLevels i).YP d := by
  by_contra hn; exact hF (by rw [F, if_neg hn])

theorem admU_of_ne_zero {h : LocalGL₃ (v i.1)} (hh : c.Good h) {j : ℕ} (N : PairAcrossCut j → Fin l)
    (hF : F c (h * upR (v i.1) l G.T.hl j N) ≠ 0) : IsUpperAdmissible c.τ N := by
  have hp := (patOn_of_mem_parahoric_cell c hk hw _ (F_ne c hk hw hF)).1
  rw [W₁_self, W₂_self, c.hW₁, c.hW₂] at hp
  change HasJumpPatternOn _ _ (mvW _ c.C) (mvW _ c.C) at hp
  rw [moveSubspace_mul_eq, hh] at hp
  have hp' : HasJumpPatternOn (IsOffBlock (i.2.val + 1)) c.τ (mvW (upR (v i.1) l G.T.hl j N) (coordinateSubspace₃ (v i.1) c.τ 0))
      (mvW (upR (v i.1) l G.T.hl j N) (coordinateSubspace₃ (v i.1) c.τ 1)) := by
    rw [coordinateSubspace_one_eq_zero c.no1]
    exact hasJumpPatternOn_congr hp fun b hb => by simp only [Ctx.τ, Function.comp, adjacentTransposition_apply_of_off (hi' i) hb]
  exact ((hk.outU E (v i.1) l G.T.hl (G.T.one i.1) c.τ j N).2.2.2 _ (hi' i).1 (hi' i).2).1
    (Or.inr (Or.inl c.atB)) hp'

theorem admU_of_swap_ne_zero {h : LocalGL₃ (v i.1)} (hh : c.Good h) (N : PairAcrossCut (i.2.val + 1) → Fin l) (hM : NoMid N)
    (hF : F c (h * adjacentSwapMatrix i * upR (v i.1) l G.T.hl (i.2.val + 1) N) ≠ 0) : IsUpperAdmissible (tyW (c.I i.1)) N := by
  have hp := (patOn_of_mem_parahoric_cell c hk hw _ (F_ne c hk hw hF)).1
  rw [W₁_self, W₂_self, c.hW₁, c.hW₂] at hp
  change HasJumpPatternOn _ _ (mvW _ c.C) (mvW _ c.C) at hp
  rw [moveSubspace_mul_eq, moveSubspace_mul_eq, hh, move_permutation_coordinateSubspace hk G.T.hl (G.T.one _), c.ττ] at hp
  rw [← coordinateSubspace_one_eq_zero c.subsetType_cell_ne_one] at hp
  conv at hp => arg 3; rw [coordinateSubspace_one_eq_zero c.subsetType_cell_ne_one]
  exact ((hk.outU E (v i.1) l G.T.hl (G.T.one i.1) _ _ N).2.2.2 _ (hi' i).1 (hi' i).2).1
    (Or.inr (Or.inr (Or.inr ⟨c.hAt, hM⟩))) hp

end AdmissibleUnipotentSum
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField CategoryTheory
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open NearbyCycles (IntegralModel₂ ModelCorrespondence)
variable [Rank]
namespace SwapCellWeightFormula
open CoordinateSubspacePattern MovedPointCellMembership SwappableCellType SwapCellConfiguration CellPatternEquivalence AdmissibleUnipotentSum
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ}
  {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] {ν : NearbyCycles.TraitValuation O} {n : ℕ}
  {G : GeometricHeckeSystem v l K ν n} {d : InnerVertexIndex ι → ℕ} {i : InnerVertexIndex ι} (c : Ctx G d i) (hk : LocalHeckeResults) (hw : WordsAndTubes) (hr : ReducedCountsExist)
include hk hw hr

theorem rho_gen (γ : ModelCorrespondence (G.ParahoricLevels i).XP (G.ParahoricLevels i).XP) (g₀ : LocalGL₃ (v i.1)) (hc : (G.ParahoricLevels i).LP.Cnt γ i.1 g₀)
    (ρ : (G.ParahoricLevels i).XP.SpecialFibrePoints₂ → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ →₀ ℤ) (hρ : γ.Red ((G.ParahoricLevels i).YP d) ((G.ParahoricLevels i).YP d) ρ)
    {h : LocalGL₃ (v i.1)} (hh : c.Good h) :
    ρ (R c h) = doubleCosetOperator₄ (ParahoricSubgroup (v i.1) l G.T.hl (indicesExcept (i.2.val + 1))) (ParahoricSubgroup (v i.1) l G.T.hl (indicesExcept (i.2.val + 1))) g₀
      (fun x => F c (h * x)) 1 := by
  have e1 := (hr E ι v l O K G.T (levelForgettingVertex i) _ (G.ParahoricLevels i).LP i.1 γ g₀ _ (G.ParahoricLevels i).rd hc
    (fun p hp => (patOn_of_mem_parahoric_cell c hk hw p hp).2)).2.2.1 ρ hρ (c.P h) (mem_parahoric_cell_of_good c hk hw hh)
  have e2 : (fun x => if ((G.ParahoricLevels i).LP.pt (G.T.mv (c.P h) i.1 x)).red.pt ∈ ((G.ParahoricLevels i).YP d : Set (G.ParahoricLevels i).XP.M) then
      Finsupp.single ((G.ParahoricLevels i).LP.pt (G.T.mv (c.P h) i.1 x)).red (1 : ℤ) else 0) = fun x => F c (h * x) := by
    funext x; simp only [F, R, Ctx.P, mv_mv, SetLike.mem_coe]
  rw [R, e1, e2, lev_P]

theorem rinv (h : LocalGL₃ (v i.1)) : IsRightInvariantUnder (ParahoricSubgroup (v i.1) l G.T.hl (indicesExcept (i.2.val + 1))) (fun x => F c (h * x)) :=
  fun x k hk' => by simp only; rw [← mul_assoc]; exact F_inv c _ k hk'

theorem rho_T (ρ : (G.ParahoricLevels i).XP.SpecialFibrePoints₂ → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ →₀ ℤ)
    (hρ : ((G.ParahoricLevels i).UP none).Red ((G.ParahoricLevels i).YP d) ((G.ParahoricLevels i).YP d) ρ) {h : LocalGL₃ (v i.1)} (hh : c.Good h) :
    ρ (R c h) = stU (v i.1) l G.T.hl c.τ (i.2.val + 1) (F c) h + stS (v i.1) l G.T.hl c.τ (i.2.val + 1) (F c) h := by
  rw [rho_gen c hk hw hr _ _ (G.ParahoricLevels i).cntT ρ hρ hh,
    (hk.cosT E (v i.1) l G.T.hl (G.T.one i.1) _ (fun x => F c (h * x)) (i.2.val + 1) (hi' i).1 (hi' i).2
      (rinv c hk hw hr h) 1).1]
  unfold stT stU stS
  simp only [one_mul]
  congr 1
  · exact sum_filt _ _ _ (fun N _ hN => by by_contra hne; exact hN (admU_of_ne_zero c hk hw hh N hne))
      (fun N _ x hx => absurd hx (lt_irrefl _))
  · refine sum_filt _ _ _ (fun N hP hQ => ?_) (fun N hQ => ⟨fun x hx => absurd hx (lt_irrefl _), hQ.2⟩)
    have e : h * (adjacentSwapMatrix i * upR (v i.1) l G.T.hl (i.2.val + 1) N * adjacentSwapMatrix i) =
        h * adjacentSwapMatrix i * upR (v i.1) l G.T.hl (i.2.val + 1) N * adjacentSwapMatrix i := by simp only [mul_assoc]
    change F c (h * (adjacentSwapMatrix i * upR (v i.1) l G.T.hl (i.2.val + 1) N * adjacentSwapMatrix i)) = 0
    rw [e, F_inv c _ _ (transposition_mem_parahoricSubgroup hk G.T.hl (G.T.one _) _)]
    by_contra hne
    exact hQ ⟨by rw [c.ττ]; exact admU_of_swap_ne_zero c hk hw hh N hP.2 hne, hP.2⟩

theorem rho_U (j : ℕ) (hj : IsLevelVertex (indicesExcept (i.2.val + 1)) j) (γ : ModelCorrespondence (G.ParahoricLevels i).XP (G.ParahoricLevels i).XP)
    (hc : (G.ParahoricLevels i).LP.Cnt γ i.1 (lam (v i.1) l G.T.hl j))
    (ρ : (G.ParahoricLevels i).XP.SpecialFibrePoints₂ → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ →₀ ℤ) (hρ : γ.Red ((G.ParahoricLevels i).YP d) ((G.ParahoricLevels i).YP d) ρ)
    {h : LocalGL₃ (v i.1)} (hh : c.Good h) : ρ (R c h) = stU (v i.1) l G.T.hl c.τ j (F c) h := by
  rw [rho_gen c hk hw hr _ _ hc ρ hρ hh,
    ((hk.cosU E (v i.1) l G.T.hl (G.T.one i.1) _).2.2 _ (fun x => F c (h * x)) j hj (rinv c hk hw hr h) 1).1]
  unfold stU
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun N _ => ?_
  simp only [one_mul]
  split_ifs with hA
  · rfl
  · by_contra hne; exact hA (admU_of_ne_zero c hk hw hh N hne)

theorem rho_up (ρ : (G.ParahoricLevels i).XP.SpecialFibrePoints₂ → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ →₀ ℤ)
    (hρ : ((G.ParahoricLevels i).UP (some (succOperatorIndex i))).Red ((G.ParahoricLevels i).YP d) ((G.ParahoricLevels i).YP d) ρ) {h : LocalGL₃ (v i.1)} (hh : c.Good h) :
    ρ (R c h) = stU (v i.1) l G.T.hl c.τ (i.2.val + 1 + 1) (F c) h := by
  refine rho_U c hk hw hr (i.2.val + 1 + 1) ?_ _ ((G.ParahoricLevels i).cntU (succOperatorIndex i)) ρ hρ hh
  have := i.2.isLt
  by_cases e : i.2.val + 1 + 1 = 2 * Rank.r
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr ⟨⟨by omega, by omega, by omega⟩, by omega⟩)

theorem rho_dn (ρ : (G.ParahoricLevels i).XP.SpecialFibrePoints₂ → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ →₀ ℤ)
    (hρ : ((G.ParahoricLevels i).UP (some (predOperatorIndex i))).Red ((G.ParahoricLevels i).YP d) ((G.ParahoricLevels i).YP d) ρ) {h : LocalGL₃ (v i.1)} (hh : c.Good h) :
    ρ (R c h) = stU (v i.1) l G.T.hl c.τ (i.2.val + 1 - 1) (F c) h := by
  rw [Nat.add_sub_cancel]
  refine rho_U c hk hw hr i.2.val ?_ _ ((G.ParahoricLevels i).cntU (predOperatorIndex i)) ρ hρ hh
  have := i.2.isLt
  by_cases e : i.2.val = 0
  · exact Or.inl e
  · exact Or.inr (Or.inr ⟨⟨by omega, by omega, by omega⟩, by omega⟩)

end SwapCellWeightFormula
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField CategoryTheory
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open NearbyCycles (IntegralModel₂ ModelCorrespondence)
variable [Rank]
namespace BlockCellWeights
open CoordinateSubspacePattern MovedPointCellMembership SwappableCellType SwapCellConfiguration CellPatternEquivalence AdmissibleUnipotentSum SwapCellWeightFormula
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ}
  {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] {ν : NearbyCycles.TraitValuation O} {n : ℕ}

theorem blk_cell (hw : WordsAndTubes) (G : GeometricHeckeSystem v l K ν n) {d' : InnerVertexIndex ι → ℕ} (hd : d' ∈ cells ι) (q : G.T.P)
    (hq : (G.L.pt q).red.pt ∈ G.Y d') (a : ι) : G.T.Blk q a := by
  have hq' := (mem_Y G hd q).1 hq
  obtain ⟨I', hI', rfl⟩ := Finset.mem_image.1 hd
  exact (((hw E ι v l G.T).2.2.2.2.2.2.2.2.2.2 q I' (Finset.mem_filter.1 hI').2).2.1 hq' a).2

variable {G : GeometricHeckeSystem v l K ν n} {d : InnerVertexIndex ι → ℕ} {i : InnerVertexIndex ι} (c : Ctx G d i) (hk : LocalHeckeResults) (hw : WordsAndTubes) (hr : ReducedCountsExist)
include hk hw hr

theorem rhoX (ε : Bool) (hd : side d i ε ∈ cells ι) (ρ : G.X.SpecialFibrePoints₂ → G.X.SpecialFibrePoints₂ →₀ ℤ)
    (hρ : (G.U (stI i)).Red (G.Y (side d i ε)) (G.Y (side d i ε)) ρ) {h : LocalGL₃ (v i.1)}
    (hx : (G.L.pt (c.P h)).red.pt ∈ G.Y (side d i ε)) :
    ρ (G.L.pt (c.P h)).red = ∑ N : PairAcrossCut (i.2.val + 1) → Fin l,
      (if (G.L.pt (c.P (h * upR (v i.1) l G.T.hl (i.2.val + 1) N))).red.pt ∈ G.Y (side d i ε) then
        Finsupp.single (G.L.pt (c.P (h * upR (v i.1) l G.T.hl (i.2.val + 1) N))).red (1 : ℤ) else 0) := by
  rw [(hr E ι v l O K G.T (fun _ => sAll) G.X G.L i.1 (G.U (stI i)) (G.T.lm i.1 (i.2.val + 1)) _ (G.rd i.1) (G.cnt (stI i))
    (fun p hp => blk_cell hw G hd p hp i.1)).2.2.1 ρ hρ (c.P h) hx]
  rw [((hk.cosU E (v i.1) l G.T.hl (G.T.one i.1) sAll).2.2 _ _ (i.2.val + 1)
    (Or.inr (Or.inr ⟨⟨(hi' i).1, (hi' i).2⟩, (hi' i).2⟩)) ?_ 1).1]
  · simp only [one_mul, mv_mv, SetLike.mem_coe]
  · intro x k hk'
    simp only []
    rw [← mv_mv G.T _ _ x k, G.L.inv _ _ k hk']

theorem rhoS_T (ρU : Bool → G.X.SpecialFibrePoints₂ → G.X.SpecialFibrePoints₂ →₀ ℤ) (ρS : Bool → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ →₀ ℤ)
    (hρU : ∀ ε : Bool, (G.U (stI i)).Red (G.Y (side d i ε)) (G.Y (side d i ε)) (ρU ε))
    (hρS : ∀ (ε : Bool) (x : G.X.SpecialFibrePoints₂), x.pt ∈ G.Y (side d i ε) → ρS ε (x.map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov) =
      (ρU ε x).mapDomain fun x => x.map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov)
    {h : LocalGL₃ (v i.1)} (hh : c.Good h) : ρS true (R c h) = stU (v i.1) l G.T.hl c.τ (i.2.val + 1) (F c) h := by
  have hx := mem_cell_side_true_of_good c hk hw hh
  have em : ((G.L.pt (c.P h)).red).map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov = R c h := by rw [R, (G.ParahoricLevels i).pt_p, red_map]
  rw [← em, hρS true _ hx, rhoX c hk hw hr true (by rw [side_t]; exact c.hs.2) _ (hρU true) hx,
    Finsupp.mapDomain_finsetSum]
  unfold stU; rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun N _ => ?_
  by_cases hA : IsUpperAdmissible c.τ N
  · rw [if_pos hA, if_pos (mem_cell_side_true_of_good c hk hw (c.good_U hk hh N hA)), Finsupp.mapDomain_single,
      F_good c hk hw (c.good_U hk hh N hA), R, (G.ParahoricLevels i).pt_p, red_map]
  · rw [if_neg hA, if_neg ?_, Finsupp.mapDomain_zero]
    intro hY
    have hp := patOn_of_mem_cell_side_true c hk hw _ hY
    rw [W₁_self, W₂_self, c.hW₁, c.hW₂] at hp
    change HasJumpPatternOn _ _ (mvW _ c.C) (mvW _ c.C) at hp
    rw [moveSubspace_mul_eq, hh] at hp
    change HasJumpPatternOn _ _ (mvW _ (coordinateSubspace₃ (v i.1) c.τ 0)) (mvW _ (coordinateSubspace₃ (v i.1) c.τ 0)) at hp
    rw [← coordinateSubspace_one_eq_zero c.no1] at hp
    conv at hp => arg 3; rw [coordinateSubspace_one_eq_zero c.no1]
    exact hA ((hk.outU E (v i.1) l G.T.hl (G.T.one i.1) _ _ N).2.2.1 hp)

theorem rhoS_F (ρU : Bool → G.X.SpecialFibrePoints₂ → G.X.SpecialFibrePoints₂ →₀ ℤ) (ρS : Bool → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ →₀ ℤ)
    (hρU : ∀ ε : Bool, (G.U (stI i)).Red (G.Y (side d i ε)) (G.Y (side d i ε)) (ρU ε))
    (hρS : ∀ (ε : Bool) (x : G.X.SpecialFibrePoints₂), x.pt ∈ G.Y (side d i ε) → ρS ε (x.map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov) =
      (ρU ε x).mapDomain fun x => x.map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov)
    {h : LocalGL₃ (v i.1)} (hh : c.Good h) : ρS false (R c h) = stS (v i.1) l G.T.hl c.τ (i.2.val + 1) (F c) h := by
  have h0 : mvW (h * adjacentSwapMatrix i) c.C = coordinateSubspace₃ (v i.1) (tyW (c.I i.1)) 0 := by
    rw [moveSubspace_mul_eq, hh, move_permutation_coordinateSubspace hk G.T.hl (G.T.one _), c.ττ]
  have hx := mem_cell_side_false_of_eq_crd c hk hw h0
  have em : ((G.L.pt (c.P (h * adjacentSwapMatrix i))).red).map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov = R c h := by
    rw [← red_map, ← (G.ParahoricLevels i).pt_p]; exact R_inv c h (adjacentSwapMatrix i) (transposition_mem_parahoricSubgroup hk G.T.hl (G.T.one _) _)
  rw [← em, hρS false _ hx, rhoX c hk hw hr false (by rw [side_f]; exact c.hs.1) _ (hρU false) hx,
    Finsupp.mapDomain_finsetSum]
  unfold stS; rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun N _ => ?_
  have e : h * (adjacentSwapMatrix i * upR (v i.1) l G.T.hl (i.2.val + 1) N * adjacentSwapMatrix i) =
      h * adjacentSwapMatrix i * upR (v i.1) l G.T.hl (i.2.val + 1) N * adjacentSwapMatrix i := by simp only [mul_assoc]
  by_cases hQ : IsUpperAdmissible (c.τ ∘ adjacentTransposition (i.2.val + 1)) N ∧ NoMid N
  · have hA : IsUpperAdmissible (tyW (c.I i.1)) N := by rw [← c.ττ]; exact hQ.1
    have hW : mvW (h * adjacentSwapMatrix i * upR (v i.1) l G.T.hl (i.2.val + 1) N) c.C = coordinateSubspace₃ (v i.1) (tyW (c.I i.1)) 0 := by
      rw [moveSubspace_mul_eq, h0, fix hk G.T.hl (G.T.one _) _ _ (inPar_upR_of_admU hk G.T.hl (G.T.one _) _ N hA)]
    rw [if_pos hQ, if_pos (mem_cell_side_false_of_eq_crd c hk hw hW), Finsupp.mapDomain_single, F_good c hk hw (c.good_S hk hh N hQ)]
    change _ = Finsupp.single (R c (h * (adjacentSwapMatrix i * upR (v i.1) l G.T.hl (i.2.val + 1) N * adjacentSwapMatrix i))) 1
    rw [e, R_inv c _ _ (transposition_mem_parahoricSubgroup hk G.T.hl (G.T.one _) _), R, (G.ParahoricLevels i).pt_p, red_map]
  · rw [if_neg hQ, if_neg ?_, Finsupp.mapDomain_zero]
    intro hY
    have hp := patOn_of_mem_cell_side_false c hk hw _ hY
    rw [W₁_self, W₂_self, c.hW₁, c.hW₂] at hp
    change HasJumpPatternOn _ _ (mvW _ c.C) (mvW _ c.C) at hp
    rw [moveSubspace_mul_eq, h0] at hp
    have hA : IsUpperAdmissible (tyW (c.I i.1)) N := by
      have hp' := hp
      rw [← coordinateSubspace_one_eq_zero c.subsetType_cell_ne_one] at hp'
      conv at hp' => arg 3; rw [coordinateSubspace_one_eq_zero c.subsetType_cell_ne_one]
      exact (hk.outU E (v i.1) l G.T.hl (G.T.one i.1) _ _ N).2.2.1 hp'
    have hM : NoMid N := by
      by_contra hM
      have hj := mid_jump G.T.hl (G.T.one i.1) (hi' i) ((c.hAt ⟨i.2.val + 1, (hi' i).2⟩).2 rfl) N hM
      have h2 := ((hp ⟨i.2.val + 1 - 1, by omega⟩ trivial).1).1 hj
      rw [(c.hAt ⟨i.2.val + 1 - 1, by omega⟩).1 (by show i.2.val + 1 - 1 + 1 = i.2.val + 1; omega)] at h2
      exact absurd h2 (by decide)
    exact hQ ⟨by rw [c.ττ]; exact hA, hM⟩

end BlockCellWeights
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField CategoryTheory
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open NearbyCycles (IntegralModel₂ ModelCorrespondence)
variable [Rank]
namespace ParahoricCellLift
open CoordinateSubspacePattern MovedPointCellMembership SwappableCellType SwapCellConfiguration CellPatternEquivalence AdmissibleUnipotentSum
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ}
  {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] {ν : NearbyCycles.TraitValuation O} {n : ℕ}

theorem mk (G : GeometricHeckeSystem v l K ν n) {d : InnerVertexIndex ι → ℕ} {i : InnerVertexIndex ι} (hs : Swb d i) (I : ι → Finset Ixh)
    (hI : ∀ a, (I a).card = Rank.r) (hdI : d = cellDegreeVector I) (hAt : AtB (tyW (I i.1)) (i.2.val + 1) 2 0)
    (hbI : bump d i = cellDegreeVector (Function.update I i.1 ((I i.1).map (adjacentTransposition (i.2.val + 1)).toEmbedding)))
    (hty : tyW ((I i.1).map (adjacentTransposition (i.2.val + 1)).toEmbedding) = tyW (I i.1) ∘ adjacentTransposition (i.2.val + 1)) (q : G.T.P)
    (jumpPattern_of_ne : ∀ a, a ≠ i.1 → HasJumpPatternOn (fun _ => True) (tyW (I a)) (G.T.W₁ q a) (G.T.W₂ q a))
    (k : LocalGL₃ (v i.1)) (hk : k ∈ ParahoricSubgroup (v i.1) l G.T.hl (indicesExcept (i.2.val + 1)))
    (h1 : mvW k (G.T.W₁ q i.1) = coordinateSubspace₃ (v i.1) (tyW (I i.1) ∘ adjacentTransposition (i.2.val + 1)) 0)
    (h2 : mvW k (G.T.W₂ q i.1) = coordinateSubspace₃ (v i.1) (tyW (I i.1) ∘ adjacentTransposition (i.2.val + 1)) 0) :
    ∃ c : Ctx G d i, R c 1 = ((G.ParahoricLevels i).LP.pt q).red :=
  ⟨⟨hs, I, hI, hdI, hAt, hbI, hty, G.T.mv q i.1 k, by rw [W₁_self]; exact h1, by rw [W₂_self]; exact h2,
    fun a ha => by rw [w1_mv_of_ne _ _ ha, w2_mv_of_ne _ _ ha]; exact jumpPattern_of_ne a ha⟩, by
    show ((G.ParahoricLevels i).LP.pt (G.T.mv (G.T.mv q i.1 k) i.1 1)).red = _
    rw [mv_mv, mul_one, (G.ParahoricLevels i).LP.inv q i.1 k (by rw [lev_P]; exact hk)]⟩

theorem subsetType_eq_zero_iff (I : Finset Ixh) (b : Ixh) : tyW I b = 0 ↔ b ∈ I := by
  unfold tyW; split_ifs with h <;> simp [h]

theorem subsetType_ne_two_iff (I : Finset Ixh) (b : Ixh) : tyW I b ≠ 2 ↔ b ∈ I := by
  unfold tyW; split_ifs with h <;> simp [h]

theorem lift (hk : LocalHeckeResults) (hw : WordsAndTubes) (G : GeometricHeckeSystem v l K ν n) {d : InnerVertexIndex ι → ℕ} {i : InnerVertexIndex ι} (hs : Swb d i)
    (x : (G.ParahoricLevels i).XP.SpecialFibrePoints₂) (hx : x.pt ∈ (G.ParahoricLevels i).YP d) (hz : x.pt ∉ (G.ParahoricLevels i).Z) : ∃ c : Ctx G d i, R c 1 = x := by
  obtain ⟨I, hI, hdI, hAt, hbI, hty⟩ := exists_type_of_swappable hw G.T hs
  obtain ⟨y, rfl⟩ := (G.ParahoricLevels i).LP.lift x
  obtain ⟨q, rfl⟩ := (G.ParahoricLevels i).LP.surj y
  have hWe : G.T.W₁ q i.1 = G.T.W₂ q i.1 := by
    by_contra hne; exact hz (((G.ParahoricLevels i).Z_mem q).2 hne)
  have hdg : ∀ j : InnerVertexIndex ι, j ≠ i → G.T.dg q j.1 (j.2.val + 1) = cellDegreeVector I j := fun j hj => by
    rw [(red_pt_mem_parahoric_cell_iff G hs q).1 hx j hj, congrFun hdI j]
  obtain ⟨jumpPattern_of_ne, hoff⟩ := (w_blk_iff hw G.T q I hI i hAt).1 hdg
  have hfr : Module.finrank (DefiniteUnitaryGroup.Ew E (v i.1)) (G.T.W₁ q i.1) = Rank.r := by
    rcases G.T.W_alt q i.1 with h1 | h1
    · exact h1.2
    · exfalso; rw [← hWe] at h1; omega
  have hcard : (Finset.univ.filter (Jmp (G.T.W₁ q i.1))).card = Rank.r := by
    rw [(hk.jumpNormalForm E (v i.1) l G.T.hl (G.T.one i.1)).1, hfr]
  have hlt := i.2.isLt
  set b₁ : Ixh := ⟨i.2.val, by omega⟩ with hb₁
  set b₂ : Ixh := ⟨i.2.val + 1, by omega⟩ with hb₂
  have h12 : b₁ ≠ b₂ := fun e => by have := congrArg Fin.val e; simp [hb₁, hb₂] at this
  have hb₂I : b₂ ∈ I i.1 := (subsetType_eq_zero_iff _ _).1 ((hAt b₂).2 rfl)
  have hb₁I : b₁ ∉ I i.1 := fun h => by have := (hAt b₁).1 rfl; rw [(subsetType_eq_zero_iff _ _).2 h] at this; exact absurd this (by decide)
  have hoffB : ∀ b : Ixh, b ≠ b₁ → b ≠ b₂ → IsOffBlock (i.2.val + 1) b := fun b h1 h2 =>
    ⟨fun e => h1 (Fin.ext (by simp [hb₁]; omega)), fun e => h2 (Fin.ext (by simp [hb₂]; omega))⟩
  have hJo : ∀ b : Ixh, b ≠ b₁ → b ≠ b₂ → (Jmp (G.T.W₁ q i.1) b ↔ b ∈ I i.1) := fun b h1 h2 => by
    rw [(hoff b (hoffB b h1 h2)).1, subsetType_eq_zero_iff]
  set S := (I i.1).erase b₂ with hS
  have hSc : S.card + 1 = Rank.r := by
    rw [hS, Finset.card_erase_of_mem hb₂I]; have := Finset.card_pos.2 ⟨_, hb₂I⟩; have := hI i.1; omega
  have hSJ : S ⊆ Finset.univ.filter (Jmp (G.T.W₁ q i.1)) := fun b hb => by
    have hb' := Finset.mem_erase.1 hb
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hJo b (fun e => hb₁I (e ▸ hb'.2)) hb'.1).2 hb'.2⟩
  have hJS : Finset.univ.filter (Jmp (G.T.W₁ q i.1)) ⊆ insert b₁ (insert b₂ S) := fun b hb => by
    have hj := (Finset.mem_filter.1 hb).2
    by_cases e1 : b = b₁
    · simp [e1]
    by_cases e2 : b = b₂
    · simp [e2]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨e2, (hJo b e1 e2).1 hj⟩))
  have hn2 : b₂ ∉ S := Finset.notMem_erase _ _
  have hn1 : b₁ ∉ insert b₂ S := by
    simp only [Finset.mem_insert, not_or]; exact ⟨h12, fun h => hb₁I (Finset.mem_of_mem_erase h)⟩
  by_cases hj2 : Jmp (G.T.W₁ q i.1) b₂
  · have hj1 : ¬ Jmp (G.T.W₁ q i.1) b₁ := fun hj1 => by
      have hsub : insert b₁ (insert b₂ S) ⊆ Finset.univ.filter (Jmp (G.T.W₁ q i.1)) := by
        intro b hb
        simp only [Finset.mem_insert] at hb
        rcases hb with rfl | rfl | hb
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj1⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj2⟩
        · exact hSJ hb
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2, hcard] at this
      omega
    have hall : ∀ b, Jmp (G.T.W₁ q i.1) b ↔ b ∈ I i.1 := fun b => by
      by_cases e1 : b = b₁
      · rw [e1]; exact ⟨fun h => absurd h hj1, fun h => absurd h hb₁I⟩
      by_cases e2 : b = b₂
      · rw [e2]; exact ⟨fun _ => hb₂I, fun _ => hj2⟩
      exact hJo b e1 e2
    have hpat : HasJumpPatternOn (fun _ => True) (tyW (I i.1)) (G.T.W₁ q i.1) (G.T.W₂ q i.1) := fun b _ => by
      rw [← hWe, hall, subsetType_eq_zero_iff, subsetType_ne_two_iff]; exact ⟨Iff.rfl, Iff.rfl⟩
    obtain ⟨k, hkm, hk1, hk2⟩ := (hk.jumpNormalForm E (v i.1) l G.T.hl (G.T.one i.1)).2.2.2.2.2.2.1 _ _ _ hWe.le hpat
    refine mk G hs I hI hdI hAt hbI hty q jumpPattern_of_ne (k * adjacentSwapMatrix i) (Subgroup.mul_mem _
      (parahoricSubgroup_mono₂ _ _ (sAll_sub _) hkm) (transposition_mem_parahoricSubgroup hk G.T.hl (G.T.one _) _)) ?_ ?_
    · rw [moveSubspace_mul_eq, hk1, move_permutation_coordinateSubspace hk G.T.hl (G.T.one _)]
    · rw [moveSubspace_mul_eq, hk2, move_permutation_coordinateSubspace hk G.T.hl (G.T.one _), coordinateSubspace_one_eq_zero (ne_one_comp (subsetType_ne_one _) _)]
  · have hj1 : Jmp (G.T.W₁ q i.1) b₁ := by
      by_contra hj1
      have hsub : Finset.univ.filter (Jmp (G.T.W₁ q i.1)) ⊆ S := fun b hb => by
        have h' := hJS hb
        simp only [Finset.mem_insert] at h'
        rcases h' with rfl | rfl | h'
        · exact absurd (Finset.mem_filter.1 hb).2 hj1
        · exact absurd (Finset.mem_filter.1 hb).2 hj2
        · exact h'
      have := Finset.card_le_card hsub
      omega
    have hs1 : adjacentTransposition (i.2.val + 1) b₁ = b₂ := by
      unfold adjacentTransposition; rw [dif_pos (hi' i)]
      rw [show b₁ = ⟨i.2.val + 1 - 1, by omega⟩ from Fin.ext (by simp [hb₁]), Equiv.swap_apply_left]
    have hs2 : adjacentTransposition (i.2.val + 1) b₂ = b₁ := by rw [← hs1, adjacentTransposition_apply_apply]
    have hall : ∀ b, Jmp (G.T.W₁ q i.1) b ↔ adjacentTransposition (i.2.val + 1) b ∈ I i.1 := fun b => by
      by_cases e1 : b = b₁
      · rw [e1, hs1]; exact ⟨fun _ => hb₂I, fun _ => hj1⟩
      by_cases e2 : b = b₂
      · rw [e2, hs2]; exact ⟨fun h => absurd h hj2, fun h => absurd h hb₁I⟩
      rw [adjacentTransposition_apply_of_off (hi' i) (hoffB b e1 e2)]; exact hJo b e1 e2
    have hpat : HasJumpPatternOn (fun _ => True) (tyW (I i.1) ∘ adjacentTransposition (i.2.val + 1)) (G.T.W₁ q i.1) (G.T.W₂ q i.1) := fun b _ => by
      rw [← hWe, hall, Function.comp_apply, subsetType_eq_zero_iff, subsetType_ne_two_iff]; exact ⟨Iff.rfl, Iff.rfl⟩
    obtain ⟨k, hkm, hk1, hk2⟩ := (hk.jumpNormalForm E (v i.1) l G.T.hl (G.T.one i.1)).2.2.2.2.2.2.1 _ _ _ hWe.le hpat
    refine mk G hs I hI hdI hAt hbI hty q jumpPattern_of_ne k (parahoricSubgroup_mono₂ _ _ (sAll_sub _) hkm) hk1 ?_
    rw [hk2, coordinateSubspace_one_eq_zero (ne_one_comp (subsetType_ne_one _) _)]

end ParahoricCellLift
end UnitaryVanishing
end
end
