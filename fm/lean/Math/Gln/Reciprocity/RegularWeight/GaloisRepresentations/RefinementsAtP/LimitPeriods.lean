import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.FrobeniusInvariants
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenTraceBound
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.FrobeniusFlagSummand
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.NilpotentUpperTriangular
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Minors.TensorPowers
section

open scoped TensorProduct Matrix Topology
open Filter Polynomial

namespace SemistableCompatibility.LimitPeriods
open PadicHodge PadicHodge.Z PadicHodge.W Matrix SemistableCompatibility.MatrixTensorPowerDerivation SemistableCompatibility.MinorWedgeScaling
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem periods (hP : SemistableCompatibility.T.BoundedPolePeriodLimit p) (hE : SemistableCompatibility.T.Eig p) (hFB : SemistableCompatibility.T.InvariantMinorsFiltrationBound p) (n f b : ℕ) (H : Subgroup (Γ p))
    (ρ : LRep p n) (ρs : ℕ → LRep p n) (A : ℕ → Matrix (Fin n) (Fin n) (Qp p)) (α : ℕ → Fin n → Qp p)
    (M : ℕ → Γ p → Multiset ℤ) (ψ : ℕ → Fin (n + 1) → Γ p → (Qp p)ˣ) (κ : ℕ → Fin (n + 1) → Qp p)
    (k : ℕ → Fin (n + 1) → Γ p → ℤ) (a : Fin (n + 1) → Qp p) (hH : IsOpen (H : Set (Γ p))) (hf : 0 < f)
    (hExD : ExD H f) (hDR : DeR H ρ) (hIL : IsIntegralRepOn H ρ) (hcr : ∀ m, Crys H (ρs m) ∧ IsIntegralRepOn H (ρs m))
    (hconv : ∀ ε > (0 : ℝ), ∀ᶠ m in atTop, ∀ g ∈ H, ∀ s t, ‖(ρs m g).val s t - (ρ g).val s t‖ ≤ ε)
    (hHT : ∀ m γ, HasHT H (ρs m) γ (M m γ)) (hFm : ∀ m, EichlerShimuraIwahori.HasFrobeniusMatrix H (ρs m) f (A m))
    (hchar : ∀ m, (A m).charpoly = ∏ l, (X - C (α m l))) (hinj : ∀ m, Function.Injective (α m))
    (hψc : ∀ m i, Crys H (ch1 (ψ m i)) ∧ ∀ γ, HasHT H (ch1 (ψ m i)) γ {k m i γ})
    (hψF : ∀ m i, EichlerShimuraIwahori.HasFrobeniusMatrix H (ch1 (ψ m i)) f (Matrix.scalar _ (κ m i))) (hκ0 : ∀ m i, κ m i ≠ 0)
    (hk : ∀ m (i : Fin (n + 1)) γ, k m i γ ≤ lowSum (M m γ) i + b)
    (hψ1 : ∀ ε > (0 : ℝ), ∀ᶠ m in atTop, ∀ i, ∀ g ∈ H, ‖((ψ m i g : (Qp p)ˣ) : Qp p) - 1‖ ≤ ε)
    (ha0 : ∀ i, a i ≠ 0)
    (hlim : ∀ i : Fin (n + 1), Tendsto (fun m => (∏ l ∈ Finset.univ.filter (fun l : Fin n => (l : ℕ) < i),
      α m l) / κ m i) atTop (𝓝 (a i))) :
    ∃ (bb : Fin (n + 1) → Qp p) (y : ∀ i : Fin (n + 1), (Fin i → Fin n) → TT p), (∀ i, bb i ≠ 0) ∧
      (∀ i, bb i ^ f = a i) ∧ (∀ i, y i ≠ 0) ∧
      (∀ i : Fin (n + 1), ∀ g ∈ H,
        (tpw i (ρ g).val).map (algebraMap (Qp p) (TT p)) *ᵥ (fun s => galoisActionTensor g (y i s)) = y i) ∧
      (∀ (i : Fin (n + 1)) s, frobeniusTensor (y i s) = algebraMap _ _ (bb i) * y i s) ∧ WedgeFlagRelations y := by
  have hLL := PadicHodge.local_admissibility_laws p
  obtain ⟨bb, β, γ, hbb0, hbb, hβ, hγf, hγne, hγl⟩ := PeriodRootsData.roots_data hf a ha0 α κ hκ0 hlim
  choose d hd1 hd2 using fun m => hE n f H (ρs m) (A m) (α m) (β m) hH hExD (hcr m).1 (hFm m) (hchar m)
    (hinj m) (hβ m)
  have hcp : ∀ m (i : Fin (n + 1)), (Matrix.scalar (Fin 1) (κ m i)).charpoly = ∏ _l : Fin 1, (X - C (κ m i)) :=
    fun m i => by rw [scalar_apply, charpoly_diagonal]
  choose u hu1 hu2 using fun m i => hE 1 f H (ch1 (ψ m i)) (Matrix.scalar _ (κ m i)) (fun _ => κ m i)
    (fun _ => γ m i) hH hExD (hψc m i).1 (hψF m i) (hcp m i) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => hγf m i)
  have hle : ∀ i : Fin (n + 1), (i : ℕ) ≤ n := fun i => Nat.lt_succ_iff.1 i.2
  let x : ℕ → ∀ i : Fin (n + 1), (Fin i → Fin n) → TT p := fun m i => CharacterPeriodFrobenius.per (d m) (u m i) i (hle i)
  let as : ℕ → Fin (n + 1) → Qp p :=
    fun m i => (∏ l ∈ Finset.univ.filter (fun l : Fin n => (l : ℕ) < i), β m l) / γ m i
  have h11 : ∀ m i s, frobeniusTensor (x m i s) = algebraMap _ _ (as m i) * x m i s := fun m i s => by
    simp only [x, as]
    rw [CharacterPeriodFrobenius.per_phi (d m) (u m i) (β m) (γ m i) (hγne m i) (hd2 m) (hu2 m i) i (hle i) s,
      DualCharacterFiltration.prod_filt i (hle i)]
  have h12 : ∀ m i s, (tT p).val ^ b * x m i s ∈ F0 p := fun m i s =>
    CharacterPeriodFrobenius.per_F0 (d m) (u m i) i (hle i) b (fun δ => lowSum (M m δ⁻¹) i) (fun δ => k m i δ⁻¹)
      (fun δ s => hFB n H (ρs m) (M m) (d m) hH (hLL.cris_dR _ _ _ (hcr m).1) (hHT m) (hd1 m) i s
        (Fin.castLE (hle i)) δ)
      (DualCharacterFiltration.exists_eval_inv_period_eq_zpow_mul hLL hFB hH (hψc m i).1 (k m i) (hψc m i).2 (u m i) (hu1 m i))
      (fun δ => hk m i δ⁻¹) s
  have h13 : ∀ m, WedgeFlagRelations (x m) := fun m => flagRelations_smul (flagRelations_fam (d m)) fun i => (u m i)⁻¹.val 0 0
  obtain ⟨y, hy0, hy1, hy2, hy3⟩ := PeriodRootsData.perT_fin hP H (fun i g => tpw i (ρ g).val)
    (fun m i => TwistedTensorPowerConvergence.rI (ρs m) (ψ m i) i) bb as b x hH
    (fun i => TwistedTensorPowerConvergence.tensorPower_rep_mul hDR.1 i) (fun i => TwistedTensorPowerConvergence.tensorPower_cont hDR.1 i)
    (fun i g hg s t => TwistedTensorPowerConvergence.norm_tensorPower_le_one_of_integral hIL i hg s t) hbb0
    (fun m i => TwistedTensorPowerConvergence.rI_map_mul (hcr m).1.1 (hψc m i).1.1 i) (fun m i => TwistedTensorPowerConvergence.rI_continuousOn (hcr m).1.1 (hψc m i).1.1 i)
    (TwistedTensorPowerConvergence.eventually_norm_rI_sub_tpw_le hIL (fun m => (hcr m).2) hconv hψ1) hγl
    (fun m i => CharacterPeriodFrobenius.per_ne (d m) (u m i) i (hle i))
    (fun m i g hg => CharacterPeriodFrobenius.per_inv (d m) (u m i) (hd1 m g hg) (hu1 m i g hg) i (hle i)) h11 h12 h13
  exact ⟨bb, y, hbb0, hbb, hy0, hy1, hy2, hy3⟩

end
end SemistableCompatibility.LimitPeriods
end
section

open scoped TensorProduct Matrix Topology

namespace SemistableCompatibility
open PadicHodge PadicHodge.Z PadicHodge.W

theorem limit_flag_of_laws {p : ℕ} [Fact p.Prime] : SemistableCompatibility.T.BoundedPolePeriodLimit p → SemistableCompatibility.T.OpenSubgroupInvariantsStructure p → SemistableCompatibility.T.WedgeFlagLinearAlgebra → SemistableCompatibility.T.Eig p → SemistableCompatibility.T.InvariantMinorsFiltrationBound p →
    PhiModuleTheory.X.Mono p → SemistableCompatibility.T.WeilDeligneLaws p → SemistableCompatibility.T.CrystallineFrobeniusFlagLimit p := by
  intro hP hFS hFA hE hFB hM hW n f b H ρ ρs A α M ψ κ k a hH hf hExD hDR hIL hcr hconv hHT hFm hchar hinj
    hψc hψF hκ0 hk hψ1 ha0 hlim
  obtain ⟨bb, y, hbb0, hbb, hy0, hy1, hy2, hy3⟩ := LimitPeriods.periods hP hE hFB n f b H ρ ρs A α M ψ κ k a hH hf
    hExD hDR hIL hcr hconv hHT hFm hchar hinj hψc hψF hκ0 hk hψ1 ha0 hlim
  obtain ⟨H', hle, hH'o, hs⟩ := hM n H ρ hDR
  obtain ⟨r0, J, hwd0⟩ := hW.ex n H H' ρ hDR.1 hle hs
  obtain ⟨⟨Y0, hY0⟩, -⟩ := PeriodFlagArgument.flag_arg hFS hFA hwd0 (hW.str _ _ _ _ _ hwd0).2.1 f a bb hbb0 hbb y hy0 hy1
    hy2 hy3
  have hSSt : SSt H ρ := hW.sst _ _ _ _ _ hwd0 (UnipotentInertiaTrivial.inertia_trivial_of_unipotent hW hwd0 Y0 hY0)
  refine ⟨hSSt, fun r N hwd => ⟨fun g hg hd => isWD_eq_one_of_sSt_of_deg_zero hwd hSSt hg hd, ?_⟩⟩
  exact (PeriodFlagArgument.flag_arg hFS hFA hwd (hW.str _ _ _ _ _ hwd).2.1 f a bb hbb0 hbb y hy0 hy1 hy2 hy3).2

end SemistableCompatibility
end
section

open scoped Matrix
open Polynomial

namespace SemistableCompatibility
namespace BlockSumTopLeft
variable {F : Type} [Field F] {m m' : ℕ}

theorem bsum_castAdd_castAdd (M : Matrix (Fin m) (Fin m) F) (M' : Matrix (Fin m') (Fin m') F) (i j : Fin m) :
    reindexedBlockSum M M' (Fin.castAdd m' i) (Fin.castAdd m' j) = M i j := by
  simp [reindexedBlockSum]

theorem bsum_castAdd_natAdd (M : Matrix (Fin m) (Fin m) F) (M' : Matrix (Fin m') (Fin m') F) (i : Fin m) (j : Fin m') :
    reindexedBlockSum M M' (Fin.castAdd m' i) (Fin.natAdd m j) = 0 := by
  simp [reindexedBlockSum]

theorem bsum_natAdd_castAdd (M : Matrix (Fin m) (Fin m) F) (M' : Matrix (Fin m') (Fin m') F) (i : Fin m') (j : Fin m) :
    reindexedBlockSum M M' (Fin.natAdd m i) (Fin.castAdd m' j) = 0 := by
  simp [reindexedBlockSum]

theorem bsum_natAdd_natAdd (M : Matrix (Fin m) (Fin m) F) (M' : Matrix (Fin m') (Fin m') F) (i j : Fin m') :
    reindexedBlockSum M M' (Fin.natAdd m i) (Fin.natAdd m j) = M' i j := by
  simp [reindexedBlockSum]

theorem bsum_mul_castAdd (M : Matrix (Fin m) (Fin m) F) (M' : Matrix (Fin m') (Fin m') F)
    (Y : Matrix (Fin (m + m')) (Fin (m + m')) F) (i : Fin m) (j : Fin (m + m')) :
    (reindexedBlockSum M M' * Y) (Fin.castAdd m' i) j = ∑ k, M i k * Y (Fin.castAdd m' k) j := by
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp [bsum_castAdd_castAdd, bsum_castAdd_natAdd]

theorem bsum_mul_natAdd (M : Matrix (Fin m) (Fin m) F) (M' : Matrix (Fin m') (Fin m') F)
    (Y : Matrix (Fin (m + m')) (Fin (m + m')) F) (i : Fin m') (j : Fin (m + m')) :
    (reindexedBlockSum M M' * Y) (Fin.natAdd m i) j = ∑ k, M' i k * Y (Fin.natAdd m k) j := by
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp [bsum_natAdd_castAdd, bsum_natAdd_natAdd]

theorem eig_zero (B : Matrix (Fin m') (Fin m') F) (c : F) (z : Fin m' → F) (h : B *ᵥ z = c • z)
    (hc : ¬ B.charpoly.IsRoot c) : z = 0 := by
  by_contra hz
  apply hc
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨z, hz, ?_⟩
  rw [Matrix.sub_mulVec, h]
  simp [Matrix.scalar_apply]

theorem low_zero (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m') (Fin m') F)
    (Y T : Matrix (Fin (m + m')) (Fin (m + m')) F) (hY : reindexedBlockSum A B * Y = Y * T) (hT : T.BlockTriangular id)
    (hc : ∀ j : Fin m, ¬ B.charpoly.IsRoot (T (Fin.castAdd m' j) (Fin.castAdd m' j))) :
    ∀ (j : Fin m) (i : Fin m'), Y (Fin.natAdd m i) (Fin.castAdd m' j) = 0 := by
  intro j
  obtain ⟨k, hk⟩ : ∃ k, j.val = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
  have key : B *ᵥ (fun i => Y (Fin.natAdd m i) (Fin.castAdd m' j)) =
      T (Fin.castAdd m' j) (Fin.castAdd m' j) • (fun i => Y (Fin.natAdd m i) (Fin.castAdd m' j)) := by
    ext i
    have e := congrFun (congrFun hY (Fin.natAdd m i)) (Fin.castAdd m' j)
    rw [bsum_mul_natAdd, Matrix.mul_apply, Fin.sum_univ_add] at e
    have h2 : ∑ l : Fin m', Y (Fin.natAdd m i) (Fin.natAdd m l) * T (Fin.natAdd m l) (Fin.castAdd m' j) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [hT (by simp [Fin.lt_def]; omega), mul_zero]
    have h1 : ∑ l : Fin m, Y (Fin.natAdd m i) (Fin.castAdd m' l) * T (Fin.castAdd m' l) (Fin.castAdd m' j) =
        Y (Fin.natAdd m i) (Fin.castAdd m' j) * T (Fin.castAdd m' j) (Fin.castAdd m' j) := by
      refine Finset.sum_eq_single j (fun l _ hl => ?_) (by simp)
      rcases lt_or_gt_of_ne hl with h | h
      · rw [ih l.val (by rw [← hk]; exact Fin.lt_def.mp h) l rfl, zero_mul]
      · rw [@hT (Fin.castAdd m' l) (Fin.castAdd m' j) h, mul_zero]
    rw [h1, h2, add_zero] at e
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [e, mul_comm]
  intro i
  exact congrFun (eig_zero B _ _ key (hc j)) i

abbrev topLeft (Y : Matrix (Fin (m + m')) (Fin (m + m')) F) : Matrix (Fin m) (Fin m) F :=
  Y.submatrix (Fin.castAdd m') (Fin.castAdd m')

theorem det_topLeft (Y : Matrix (Fin (m + m')) (Fin (m + m')) F) (hY : Y.det ≠ 0)
    (h0 : ∀ (j : Fin m) (i : Fin m'), Y (Fin.natAdd m i) (Fin.castAdd m' j) = 0) : (topLeft Y).det ≠ 0 := by
  intro hd
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  apply hY
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨Fin.append v 0, fun h => hv ?_, ?_⟩
  · ext k
    have := congrFun h (Fin.castAdd m' k)
    simpa using this
  · ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero]
    refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i
    · exact congrFun hv0 i'
    · exact Finset.sum_eq_zero fun k _ => by rw [h0 k i', zero_mul]

theorem topBlk (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m') (Fin m') F)
    (Y T : Matrix (Fin (m + m')) (Fin (m + m')) F) (hY : reindexedBlockSum A B * Y = Y * T) (hT : T.BlockTriangular id) :
    A * topLeft Y = topLeft Y * topLeft T := by
  ext i j
  have e := congrFun (congrFun hY (Fin.castAdd m' i)) (Fin.castAdd m' j)
  rw [bsum_mul_castAdd, Matrix.mul_apply, Fin.sum_univ_add] at e
  have h2 : ∑ l : Fin m', Y (Fin.castAdd m' i) (Fin.natAdd m l) * T (Fin.natAdd m l) (Fin.castAdd m' j) = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hT (by simp [Fin.lt_def]; omega), mul_zero]
  rw [h2, add_zero] at e
  simpa [Matrix.mul_apply] using e
end BlockSumTopLeft
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge Polynomial

namespace SemistableCompatibility
noncomputable section

namespace TopLeftSubFlag
open BlockSumTopLeft
variable {F : Type} [Field F] {m m' : ℕ}

theorem conj_eq (Y : GL (Fin (m + m')) F) (M : Matrix (Fin (m + m')) (Fin (m + m')) F) :
    M * Y.val = Y.val * (Y⁻¹.val * M * Y.val) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

theorem topLeft_tri (T : Matrix (Fin (m + m')) (Fin (m + m')) F) (hT : T.BlockTriangular id) :
    (topLeft (m' := m') T).BlockTriangular id := fun i j hij => @hT (Fin.castAdd m' i) (Fin.castAdd m' j) hij

theorem sub_flag (Y : GL (Fin (m + m')) F)
    (h0 : ∀ (j : Fin m) (i : Fin m'), Y.val (Fin.natAdd m i) (Fin.castAdd m' j) = 0) :
    ∃ Y' : GL (Fin m) F, ∀ (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m') (Fin m') F),
      (Y⁻¹.val * reindexedBlockSum A B * Y.val).BlockTriangular id →
      Y'⁻¹.val * A * Y'.val = topLeft (Y⁻¹.val * reindexedBlockSum A B * Y.val) := by
  have hd : (topLeft Y.val).det ≠ 0 := det_topLeft Y.val (Matrix.isUnits_det_units Y).ne_zero h0
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd, fun A B hT => ?_⟩
  have e := topBlk A B Y.val _ (conj_eq Y (reindexedBlockSum A B)) hT
  rw [Matrix.coe_units_inv]
  show (topLeft Y.val)⁻¹ * A * topLeft Y.val = _
  rw [Matrix.mul_assoc, e, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)]
end TopLeftSubFlag

open BlockSumTopLeft TopLeftSubFlag
variable {p : ℕ} [Fact p.Prime]

theorem identL_of (hW : T.WeilDeligneLaws p) (hN : T.SemistableRepLaws p) : T.IdentL p := by
  intro m m' f H ρ ρ' R a hS hF ha hev
  obtain ⟨hR, hF2⟩ := hF
  have hs := (hN.sum m m' H ρ ρ' R hS).1.mp hR
  refine ⟨hs.1, fun r N hrN => ?_⟩
  obtain ⟨r', J', hr'⟩ := hW.ex m' H H ρ' hs.2.1 le_rfl hs.2
  have hRW := hW.sum m m' H ρ ρ' R r N r' _ hS hrN hr'
  obtain ⟨hin, Y, hYF, hYN1, hYN2⟩ := hF2 _ _ hRW
  refine ⟨fun g hg hd => ?_, ?_⟩
  · have e := hin g hg hd
    ext i j
    have := congrFun (congrFun e (Fin.castAdd m' i)) (Fin.castAdd m' j)
    rw [bsum_castAdd_castAdd] at this
    rw [this]
    simp [Matrix.one_apply]
  have hNt : ∀ Y' : GL (Fin m) (Qp p), Y'⁻¹.val * N * Y'.val = topLeft (Y⁻¹.val * reindexedBlockSum N (J'.map (Int.castRingHom _)) * Y.val) →
      (Y'⁻¹.val * N * Y'.val).BlockTriangular id ∧ ∀ j, (Y'⁻¹.val * N * Y'.val) j j = 0 := by
    intro Y' e
    rw [e]
    exact ⟨topLeft_tri _ hYN1, fun j => hYN2 (Fin.castAdd m' j)⟩
  by_cases hg : ∃ g ∈ H, Deg g 0 f
  · obtain ⟨g0, hg0, hd0⟩ := hg
    obtain ⟨hT0, hdiag0⟩ := hYF g0 hg0 hd0
    have hc : ∀ j : Fin m, ¬ (r' g0).charpoly.IsRoot
        ((Y⁻¹.val * reindexedBlockSum (r g0) (r' g0) * Y.val) (Fin.castAdd m' j) (Fin.castAdd m' j)) := by
      intro j
      have key : (Y⁻¹.val * reindexedBlockSum (r g0) (r' g0) * Y.val) (Fin.castAdd m' j) (Fin.castAdd m' j) =
          a (Fin.castAdd m' j).succ / a (Fin.castAdd m' j).castSucc :=
        eq_div_of_mul_eq (ha _) (by rw [mul_comm]; exact hdiag0 _)
      rw [key]
      exact hev r' _ hr' g0 hg0 hd0 j
    have h0 := low_zero (r g0) (r' g0) Y.val _ (conj_eq Y _) hT0 hc
    obtain ⟨Y', hY'⟩ := sub_flag Y h0
    refine ⟨Y', fun g hg hd => ?_, hNt Y' (hY' _ _ hYN1)⟩
    obtain ⟨hT, hdiag⟩ := hYF g hg hd
    rw [hY' _ _ hT]
    exact ⟨topLeft_tri _ hT, fun j => hdiag (Fin.castAdd m' j)⟩
  · obtain ⟨Y', hY1, hY2⟩ := NilpotentStrictTriangular.nil_tri m N (hW.str m H ρ r N hrN).1
    exact ⟨Y', fun g hg' hd => absurd ⟨g, hg', hd⟩ hg, hY1, hY2⟩
end
end SemistableCompatibility
end
section

open scoped Matrix

namespace SemistableCompatibility
namespace TopBlockSubFlagVariant
open BlockSumTopLeft
variable {F : Type} [Field F] {m m' : ℕ}

theorem low_zero' (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m') (Fin m') F)
    (Y T : Matrix (Fin (m + m')) (Fin (m + m')) F) (hY : reindexedBlockSum A B * Y = Y * T)
    (hT : ∀ i j : Fin (m + m'), (j : ℕ) < m → j < i → T i j = 0)
    (hc : ∀ j : Fin m, ¬ B.charpoly.IsRoot (T (Fin.castAdd m' j) (Fin.castAdd m' j))) :
    ∀ (j : Fin m) (i : Fin m'), Y (Fin.natAdd m i) (Fin.castAdd m' j) = 0 := by
  intro j
  obtain ⟨k, hk⟩ : ∃ k, j.val = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
  have key : B *ᵥ (fun i => Y (Fin.natAdd m i) (Fin.castAdd m' j)) =
      T (Fin.castAdd m' j) (Fin.castAdd m' j) • (fun i => Y (Fin.natAdd m i) (Fin.castAdd m' j)) := by
    ext i
    have e := congrFun (congrFun hY (Fin.natAdd m i)) (Fin.castAdd m' j)
    rw [bsum_mul_natAdd, Matrix.mul_apply, Fin.sum_univ_add] at e
    have h2 : ∑ l : Fin m', Y (Fin.natAdd m i) (Fin.natAdd m l) * T (Fin.natAdd m l) (Fin.castAdd m' j) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [hT _ _ (by simp) (by simp [Fin.lt_def]; omega), mul_zero]
    have h1 : ∑ l : Fin m, Y (Fin.natAdd m i) (Fin.castAdd m' l) * T (Fin.castAdd m' l) (Fin.castAdd m' j) =
        Y (Fin.natAdd m i) (Fin.castAdd m' j) * T (Fin.castAdd m' j) (Fin.castAdd m' j) := by
      refine Finset.sum_eq_single j (fun l _ hl => ?_) (by simp)
      rcases lt_or_gt_of_ne hl with h | h
      · rw [ih l.val (by rw [← hk]; exact Fin.lt_def.mp h) l rfl, zero_mul]
      · rw [hT (Fin.castAdd m' l) (Fin.castAdd m' j) (by simp) (Fin.lt_def.mpr (Fin.lt_def.mp h)), mul_zero]
    rw [h1, h2, add_zero] at e
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [e, mul_comm]
  intro i
  exact congrFun (eig_zero B _ _ key (hc j)) i

theorem topBlk' (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m') (Fin m') F)
    (Y T : Matrix (Fin (m + m')) (Fin (m + m')) F) (hY : reindexedBlockSum A B * Y = Y * T)
    (hT : ∀ i j : Fin (m + m'), (j : ℕ) < m → j < i → T i j = 0) :
    A * topLeft Y = topLeft Y * topLeft T := by
  ext i j
  have e := congrFun (congrFun hY (Fin.castAdd m' i)) (Fin.castAdd m' j)
  rw [bsum_mul_castAdd, Matrix.mul_apply, Fin.sum_univ_add] at e
  have h2 : ∑ l : Fin m', Y (Fin.castAdd m' i) (Fin.natAdd m l) * T (Fin.natAdd m l) (Fin.castAdd m' j) = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hT _ _ (by simp) (by simp [Fin.lt_def]; omega), mul_zero]
  rw [h2, add_zero] at e
  simpa [Matrix.mul_apply] using e

theorem topLeft_tri' (T : Matrix (Fin (m + m')) (Fin (m + m')) F)
    (hT : ∀ i j : Fin (m + m'), (j : ℕ) < m → j < i → T i j = 0) :
    (topLeft (m' := m') T).BlockTriangular id := fun i j hij =>
  hT (Fin.castAdd m' i) (Fin.castAdd m' j) (by simp) (Fin.lt_def.mpr (Fin.lt_def.mp hij))

theorem conj_eq' (Y : GL (Fin (m + m')) F) (M : Matrix (Fin (m + m')) (Fin (m + m')) F) :
    M * Y.val = Y.val * (Y⁻¹.val * M * Y.val) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

theorem sub_flag' (Y : GL (Fin (m + m')) F)
    (h0 : ∀ (j : Fin m) (i : Fin m'), Y.val (Fin.natAdd m i) (Fin.castAdd m' j) = 0) :
    ∃ Y' : GL (Fin m) F, ∀ (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m') (Fin m') F),
      (∀ i j : Fin (m + m'), (j : ℕ) < m → j < i → (Y⁻¹.val * reindexedBlockSum A B * Y.val) i j = 0) →
      Y'⁻¹.val * A * Y'.val = topLeft (Y⁻¹.val * reindexedBlockSum A B * Y.val) := by
  have hd : (topLeft Y.val).det ≠ 0 := det_topLeft Y.val (Matrix.isUnits_det_units Y).ne_zero h0
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd, fun A B hT => ?_⟩
  have e := topBlk' A B Y.val _ (conj_eq' Y (reindexedBlockSum A B)) hT
  rw [Matrix.coe_units_inv]
  show (topLeft Y.val)⁻¹ * A * topLeft Y.val = _
  rw [Matrix.mul_assoc, e, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)]
end TopBlockSubFlagVariant
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge Polynomial

namespace SemistableCompatibility
noncomputable section
open BlockSumTopLeft TopBlockSubFlagVariant
variable {p : ℕ} [Fact p.Prime]

theorem identLm_of (hW : T.WeilDeligneLaws p) (_hN : T.SemistableRepLaws p) : T.IdentLm p := by
  intro m m' f H ρ ρ' R a hS hs hs' hF ha hev
  refine ⟨hs, fun r N hrN => ⟨fun g hg hd => PadicHodge.Z.isWD_eq_one_of_sSt_of_deg_zero hrN hs hg hd, ?_⟩⟩
  obtain ⟨r', J', hr'⟩ := hW.ex m' H H ρ' hs'.1 le_rfl hs'
  have hRW := hW.sum m m' H ρ ρ' R r N r' _ hS hrN hr'
  obtain ⟨Y, -, hYF, hYN⟩ := hF _ _ hRW
  have hNT : ∀ i j : Fin (m + m'), (j : ℕ) < m → j < i →
      (Y⁻¹.val * reindexedBlockSum N (J'.map (Int.castRingHom _)) * Y.val) i j = 0 :=
    fun i j hj hij => hYN i j hj hij.le
  have hNt : ∀ Y' : GL (Fin m) (Qp p),
      Y'⁻¹.val * N * Y'.val = topLeft (Y⁻¹.val * reindexedBlockSum N (J'.map (Int.castRingHom _)) * Y.val) →
      (Y'⁻¹.val * N * Y'.val).BlockTriangular id ∧ ∀ j, (Y'⁻¹.val * N * Y'.val) j j = 0 := by
    intro Y' e
    rw [e]
    exact ⟨topLeft_tri' _ hNT, fun j => hYN _ _ (by simp) le_rfl⟩
  by_cases hg : ∃ g ∈ H, Deg g 0 f
  · obtain ⟨g0, hg0, hd0⟩ := hg
    have hT : ∀ g ∈ H, Deg g 0 f → ∀ i j : Fin (m + m'), (j : ℕ) < m → j < i →
        (Y⁻¹.val * reindexedBlockSum (r g) (r' g) * Y.val) i j = 0 :=
      fun g hg hd i j hj hij => (hYF g hg hd i j hj).1 hij
    have hc : ∀ j : Fin m, ¬ (r' g0).charpoly.IsRoot
        ((Y⁻¹.val * reindexedBlockSum (r g0) (r' g0) * Y.val) (Fin.castAdd m' j) (Fin.castAdd m' j)) := by
      intro j
      have key : (Y⁻¹.val * reindexedBlockSum (r g0) (r' g0) * Y.val) (Fin.castAdd m' j) (Fin.castAdd m' j) =
          a ((j : ℕ) + 1) / a j :=
        eq_div_of_mul_eq (ha _ j.isLt.le) (by rw [mul_comm]; exact (hYF g0 hg0 hd0 (Fin.castAdd m' j) (Fin.castAdd m' j) (by simp)).2)
      rw [key]
      exact hev r' _ hr' g0 hg0 hd0 j j.isLt
    have h0 := low_zero' (r g0) (r' g0) Y.val _ (conj_eq' Y _) (hT g0 hg0 hd0) hc
    obtain ⟨Y', hY'⟩ := sub_flag' Y h0
    refine ⟨Y', fun g hg hd => ?_, hNt Y' (hY' _ _ hNT)⟩
    rw [hY' _ _ (hT g hg hd)]
    refine ⟨topLeft_tri' _ (hT g hg hd), fun j => ?_⟩
    simpa using (hYF g hg hd (Fin.castAdd m' j) (Fin.castAdd m' j) (by simp)).2
  · obtain ⟨Y', hY1, hY2⟩ := NilpotentStrictTriangular.nil_tri m N (hW.str m H ρ r N hrN).1
    exact ⟨Y', fun g hg' hd => absurd ⟨g, hg', hd⟩ hg, hY1, hY2⟩
end
end SemistableCompatibility
end
section

open scoped Matrix
open Module

namespace SemistableCompatibility
namespace PartialFlagRelations
open WedgeEquivariance WedgeKernelUpperBound WedgeKernelLowerBound

def IsPartialFlag {F : Type} [CommRing F] {n : ℕ} (m : ℕ) (x : ∀ i : ℕ, (Fin i → Fin n) → F) : Prop :=
  (∀ i ≤ m, IsAlternatingTensor i (x i)) ∧ (∀ i ≤ m, i < n → MinZ (n - i + 1) (wedgeMatrix i (x i))) ∧
  ∀ i < m, MinZ (n - i + 1) (Matrix.fromRows (wedgeMatrix i (x i)) (wedgeMatrix (i + 1) (x (i + 1))))

def FlagAm : Prop := ∀ (F : Type) [Field F] [CharZero F] (n m : ℕ) (x : ∀ i : ℕ, (Fin i → Fin n) → F)
  (𝒯 : Set (Matrix (Fin n) (Fin n) F × (ℕ → F))) (N : Matrix (Fin n) (Fin n) F),
  m ≤ n → (∀ i ≤ m, x i ≠ 0) → IsPartialFlag m x → (∀ P ∈ 𝒯, IsUnit P.1.det) →
  (∀ P ∈ 𝒯, ∀ i ≤ m, tpw i P.1 *ᵥ x i = P.2 i • x i) → (∀ i ≤ m, tensorDerivation i N *ᵥ x i = 0) →
  ∃ Y : GL (Fin n) F,
    (∀ P ∈ 𝒯, ∀ i j : Fin n, (j : ℕ) < m → (j < i → (Y⁻¹.val * P.1 * Y.val) i j = 0) ∧
      P.2 j * (Y⁻¹.val * P.1 * Y.val) j j = P.2 ((j : ℕ) + 1)) ∧
    ∀ i j : Fin n, (j : ℕ) < m → j ≤ i → (Y⁻¹.val * N * Y.val) i j = 0

section
variable {F : Type} [Field F] {n : ℕ}

def kernelFlag (x : ∀ i : ℕ, (Fin i → Fin n) → F) (j : ℕ) : Submodule F (Fin n → F) :=
  if j < n then wedgeKernel j (x j) else ⊤

theorem exists_linearIndependent_extension_fin {m : ℕ} (hmn : m ≤ n) (y : Fin m → (Fin n → F)) (hy : LinearIndependent F y) :
    ∃ z : Fin n → (Fin n → F), LinearIndependent F z ∧
      ∀ k : Fin n, ∀ hk : (k : ℕ) < m, z k = y ⟨k, hk⟩ := by
  have key : ∀ j, m ≤ j → j ≤ n → ∃ z : Fin j → (Fin n → F), LinearIndependent F z ∧
      ∀ k : Fin j, ∀ hk : (k : ℕ) < m, z k = y ⟨k, hk⟩ := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; exact ⟨y, hy, fun k hk => rfl⟩
    | succ j hj ih =>
      intro hjn
      obtain ⟨z, hz, hzy⟩ := ih (by omega)
      have hne : Submodule.span F (Set.range z) ≠ ⊤ := by
        intro h
        have := finrank_span_eq_card hz
        rw [h, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at this
        omega
      obtain ⟨v, hv⟩ : ∃ v, v ∉ Submodule.span F (Set.range z) := by
        by_contra h
        push Not at h
        exact hne (eq_top_iff.2 fun v _ => h v)
      refine ⟨Fin.snoc z v, linearIndependent_finSnoc.2 ⟨hz, hv⟩, fun k hk => ?_⟩
      have hkj : (k : ℕ) < j := by omega
      simp only [Fin.snoc, dif_pos hkj, cast_eq]
      exact hzy _ hk
  exact key n hmn le_rfl

variable {m : ℕ} (x : ∀ i : ℕ, (Fin i → Fin n) → F) (hmn : m ≤ n) (hx : ∀ i ≤ m, x i ≠ 0)
  (hF : IsPartialFlag m x)

include hmn hx hF in
theorem kernelFlag_le_succ (j : ℕ) (hj : j < m) : kernelFlag x j ≤ kernelFlag x (j + 1) := by
  have hjn : j < n := by omega
  simp only [kernelFlag, if_pos hjn]
  split_ifs with h
  · have h1 := le_add_finrank_wedgeKernel_inf j (x j) (x (j + 1)) _ (hF.2.2 j hj)
    have h3 := finrank_wedgeKernel_le j (x j) (hx j hj.le)
    have h2 : wedgeKernel j (x j) ⊓ wedgeKernel (j + 1) (x (j + 1)) = wedgeKernel j (x j) :=
      Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
    rw [← h2]
    exact inf_le_right
  · exact le_top

include hmn hx hF in
theorem kernelFlag_mono (a b : ℕ) (hab : a ≤ b) (hb : b ≤ m) : kernelFlag x a ≤ kernelFlag x b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (ih (by omega)).trans (kernelFlag_le_succ x hmn hx hF b (by omega))

include hx in
theorem finrank_kernelFlag_le (j : ℕ) (hj : j ≤ m) (hjn : j < n) : finrank F (kernelFlag x j) ≤ j := by
  rw [kernelFlag, if_pos hjn]
  exact finrank_wedgeKernel_le j _ (hx j hj)

include hF in
theorem le_finrank_kernelFlag (j : ℕ) (hj : j ≤ m) (hjn : j ≤ n) : j ≤ finrank F (kernelFlag x j) := by
  by_cases h : j < n
  · rw [kernelFlag, if_pos h]
    have := le_add_finrank_wedgeKernel j (x j) _ (hF.2.1 j hj h)
    omega
  · rw [kernelFlag, if_neg h, finrank_top, Module.finrank_fin_fun]
    omega

include hmn hx hF in
theorem exists_mem_kernelFlag_succ_not_mem (k : ℕ) (hk : k < m) : ∃ v ∈ kernelFlag x (k + 1), v ∉ kernelFlag x k := by
  by_contra h
  push Not at h
  have h1 := Submodule.finrank_mono (show kernelFlag x (k + 1) ≤ kernelFlag x k from h)
  have h2 := finrank_kernelFlag_le x hx k hk.le (by omega)
  have h3 := le_finrank_kernelFlag x hF (k + 1) hk (by omega)
  omega

include hmn hx hF in
theorem exists_linearIndependent_mem_flagK : ∃ y : Fin m → (Fin n → F), LinearIndependent F y ∧
    ∀ k : Fin m, ∀ j, (k : ℕ) < j → j ≤ m → y k ∈ kernelFlag x j := by
  choose! yv hy1 hy2 using exists_mem_kernelFlag_succ_not_mem x hmn hx hF
  have hli : ∀ j ≤ m, LinearIndependent F (fun k : Fin j => yv k) ∧
      Submodule.span F (Set.range (fun k : Fin j => yv k)) ≤ kernelFlag x j := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨linearIndependent_empty_type, ?_⟩
      rw [Set.range_eq_empty, Submodule.span_empty]
      exact bot_le
    | succ j ih =>
      intro hj
      obtain ⟨hl, hs⟩ := ih (by omega)
      have hfun : (fun k : Fin (j + 1) => yv k) = Fin.snoc (fun k : Fin j => yv k) (yv j) := by
        funext k
        refine Fin.lastCases ?_ (fun i => ?_) k
        · rw [Fin.snoc_last]; rfl
        · rw [Fin.snoc_castSucc]; rfl
      refine ⟨?_, ?_⟩
      · rw [hfun, linearIndependent_finSnoc]
        exact ⟨hl, fun h => hy2 j (by omega) (hs h)⟩
      · rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact kernelFlag_mono x hmn hx hF (k + 1) (j + 1) (by omega) hj (hy1 k (by omega))
  exact ⟨fun k => yv k, (hli m le_rfl).1, fun k j hkj hj =>
    kernelFlag_mono x hmn hx hF _ _ hkj hj (hy1 k k.isLt)⟩

include hmn hx hF in
theorem exists_basis_adapted_to_flag : ∃ Y : GL (Fin n) F, ∀ j ≤ m, j < n → ∀ k : Fin n, (k : ℕ) < j →
    wedgeMatrix j (x j) *ᵥ (Y.val *ᵥ Pi.single k 1) = 0 := by
  obtain ⟨y, hy, hyf⟩ := exists_linearIndependent_mem_flagK x hmn hx hF
  obtain ⟨z, hz, hzy⟩ := exists_linearIndependent_extension_fin hmn y hy
  have hu : IsUnit (Matrix.of fun a k => z k a) := Matrix.linearIndependent_cols_iff_isUnit.mp hz
  refine ⟨hu.unit, fun j hj hjn k hk => ?_⟩
  rw [IsUnit.unit_spec, Matrix.mulVec_single_one]
  have h1 := hyf ⟨k, by omega⟩ j hk hj
  rw [kernelFlag, if_pos hjn] at h1
  rw [show (Matrix.of fun a k => z k a).col k = z k from rfl, hzy k (by omega)]
  exact h1

end

end PartialFlagRelations
end SemistableCompatibility
end
section

open scoped Matrix

namespace SemistableCompatibility
namespace TensorEigenvalueDiagonal
open TensorMatrixDerivation WedgeEquivariance AlternatingTensorSupport WedgeKernelSupport TriangularTensorTrace WedgeCoordinateChange PartialFlagRelations

variable {F : Type} [Field F] {n : ℕ}

def wedgeCoordinatesInBasis (Y : GL (Fin n) F) (x : ∀ i : ℕ, (Fin i → Fin n) → F) (j : ℕ) : (Fin j → Fin n) → F :=
  tpw j (Y⁻¹).val *ᵥ x j

theorem eigenvalue_eq_prod_diag {j : ℕ} (hj : j ≤ n) {x : (Fin j → Fin n) → F} (hS : SupportCoversInitialIndices j x) (h0 : x (Fin.castLE hj) ≠ 0)
    (T : Matrix (Fin n) (Fin n) F) (hT : ∀ a b : Fin n, (b : ℕ) < j → b < a → T a b = 0) (c : F)
    (hc : tpw j T *ᵥ x = c • x) : c = ∏ k : Fin j, T (Fin.castLE hj k) (Fin.castLE hj k) := by
  have e := congrFun hc (Fin.castLE hj)
  simp only [Matrix.mulVec, dotProduct, tpw, Pi.smul_apply, smul_eq_mul] at e
  rw [Finset.sum_eq_single (Fin.castLE hj)] at e
  · exact (mul_right_cancel₀ h0 e).symm
  · intro J _ hJ
    by_cases hx : x J = 0
    · rw [hx, mul_zero]
    · have hp : ∏ k, T (Fin.castLE hj k) (J k) = 0 := by
        by_contra hne
        apply hJ
        refine eq_of_ge hj hS J hx fun k => ?_
        by_contra hlt
        rw [not_le] at hlt
        exact (Finset.prod_ne_zero_iff.mp hne) k (Finset.mem_univ _)
          (hT _ _ (lt_of_supp hj hS J hx k) (Fin.lt_def.mpr (by simpa using hlt)))
      rw [hp, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

section
variable {m : ℕ} (x : ∀ i : ℕ, (Fin i → Fin n) → F) (hmn : m ≤ n) (hx : ∀ i ≤ m, x i ≠ 0)
  (hF : IsPartialFlag m x) (Y : GL (Fin n) F)
  (hY : ∀ j ≤ m, j < n → ∀ k : Fin n, (k : ℕ) < j → wedgeMatrix j (x j) *ᵥ (Y.val *ᵥ Pi.single k 1) = 0)

theorem wedgeCoordinatesInBasis_ne_zero (j : ℕ) (h : x j ≠ 0) : wedgeCoordinatesInBasis Y x j ≠ 0 := by
  intro h0
  apply h
  have e : tpw j Y.val *ᵥ wedgeCoordinatesInBasis Y x j = x j := by
    rw [wedgeCoordinatesInBasis, Matrix.mulVec_mulVec, ← tensorPower_mul₅, Units.mul_inv, tensorPower_one_matrix, Matrix.one_mulVec]
  rw [← e, h0, Matrix.mulVec_zero]

theorem alternating_wedgeCoordinatesInBasis [CharZero F] (j : ℕ) (h : IsAlternatingTensor j (x j)) : IsAlternatingTensor j (wedgeCoordinatesInBasis Y x j) := altT_tpw_mulVec j _ (x j) h

include hY in
theorem wedge_wedgeCoordinatesInBasis_mulVec_single (j : ℕ) (hj : j ≤ m) (hjn : j < n) (k : Fin n) (hk : (k : ℕ) < j) :
    wedgeMatrix j (wedgeCoordinatesInBasis Y x j) *ᵥ Pi.single k 1 = 0 := by
  have e := wed_tpw_mulVec_equivariant j (Y⁻¹).val (x j) (Y.val *ᵥ Pi.single k 1)
  rw [show (Y⁻¹).val *ᵥ (Y.val *ᵥ Pi.single k 1) = Pi.single k 1 by
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec], hY j hj hjn k hk, Matrix.mulVec_zero] at e
  exact e

include hF hY in
theorem wedgeCoordinatesInBasis_support [CharZero F] (j : ℕ) (hj : j ≤ m) (hjn : j ≤ n) : SupportCoversInitialIndices j (wedgeCoordinatesInBasis Y x j) := by
  intro J hJ l hl
  by_cases h : j < n
  · by_contra hr
    exact hJ (supp_of_ker j _ l (wedge_wedgeCoordinatesInBasis_mulVec_single x Y hY j hj h l hl) J hr)
  · have hinj : Function.Injective J := by
      intro k k' e
      by_contra hk
      exact hJ ((alternating_wedgeCoordinatesInBasis x Y j (hF.1 j hj)).1 J k k' hk e)
    have hsurj : Function.Surjective J :=
      ((Fintype.bijective_iff_injective_and_card J).mpr ⟨hinj, by simp; omega⟩).2
    exact hsurj l

include hx hF hY in
theorem wedgeCoordinatesInBasis_castLE_ne_zero [CharZero F] (j : ℕ) (hj : j ≤ m) (hjn : j ≤ n) : wedgeCoordinatesInBasis Y x j (Fin.castLE hjn) ≠ 0 :=
  x0_ne hjn (alternating_wedgeCoordinatesInBasis x Y j (hF.1 j hj)) (wedgeCoordinatesInBasis_ne_zero x Y j (hx j hj)) (wedgeCoordinatesInBasis_support x hF Y hY j hj hjn)

section T
variable (T : Matrix (Fin n) (Fin n) F) (hdet : IsUnit T.det) (c : ℕ → F)
  (hc : ∀ i ≤ m, tpw i T *ᵥ x i = c i • x i)

theorem tensorPower_conj_mulVec_wedgeCoordinatesInBasis (j : ℕ) (h : tpw j T *ᵥ x j = c j • x j) :
    tpw j ((Y⁻¹).val * T * Y.val) *ᵥ wedgeCoordinatesInBasis Y x j = c j • wedgeCoordinatesInBasis Y x j := by
  have e : (Y⁻¹).val * T * Y.val * (Y⁻¹).val = (Y⁻¹).val * T := by
    rw [mul_assoc, Units.mul_inv, mul_one]
  rw [wedgeCoordinatesInBasis, Matrix.mulVec_mulVec, ← tensorPower_mul₅, e, tensorPower_mul₅, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul]

include hdet in
theorem eigenvalue_tensorPower_ne_zero (j : ℕ) (hxj : x j ≠ 0) (h : tpw j T *ᵥ x j = c j • x j) : c j ≠ 0 := by
  intro h0
  apply hxj
  have e : tpw j T⁻¹ *ᵥ (tpw j T *ᵥ x j) = x j := by
    rw [Matrix.mulVec_mulVec, ← tensorPower_mul₅, Matrix.nonsing_inv_mul T hdet, tensorPower_one_matrix, Matrix.one_mulVec]
  rw [← e, h, h0, zero_smul, Matrix.mulVec_zero]

include hx hF hY hdet hc in
theorem conj_frobenius_apply_eq_zero_of_lt [CharZero F] (a b : Fin n) (hb : (b : ℕ) < m) (hab : b < a) :
    ((Y⁻¹).val * T * Y.val) a b = 0 := by
  have hab' : (b : ℕ) < a := hab
  have hjn : (b : ℕ) + 1 < n := by omega
  have hjm : (b : ℕ) + 1 ≤ m := by omega
  have hk := wedge_wedgeCoordinatesInBasis_mulVec_single x Y hY _ hjm hjn b (by omega)
  have e := wed_tpw_mulVec_equivariant _ ((Y⁻¹).val * T * Y.val) (wedgeCoordinatesInBasis Y x ((b : ℕ) + 1)) (Pi.single b 1)
  rw [tensorPower_conj_mulVec_wedgeCoordinatesInBasis x Y T c _ (hc _ hjm), WedgeCoordinateChange.wedge_smul_mulVec, hk, Matrix.mulVec_zero, smul_eq_zero] at e
  have hv := e.resolve_left (eigenvalue_tensorPower_ne_zero x T hdet c _ (hx _ hjm) (hc _ hjm))
  have := ker_zero hjn.le (wedgeCoordinatesInBasis_support x hF Y hY _ hjm hjn.le) (wedgeCoordinatesInBasis_castLE_ne_zero x hx hF Y hY _ hjm hjn.le) _ hv a
    (by omega)
  rwa [Matrix.mulVec_single_one] at this

include hmn hx hF hY hdet hc in
theorem eigenvalue_mul_conj_diag_eq_succ [CharZero F] (j : Fin n) (hj : (j : ℕ) < m) :
    c j * ((Y⁻¹).val * T * Y.val) j j = c ((j : ℕ) + 1) := by
  set Tp := (Y⁻¹).val * T * Y.val with hTp
  let D : ℕ → F := fun l => if h : l < n then Tp ⟨l, h⟩ ⟨l, h⟩ else 0
  have hcD : ∀ i ≤ m, c i = ∏ l ∈ Finset.range i, D l := by
    intro i hi
    have hin : i ≤ n := by omega
    rw [eigenvalue_eq_prod_diag hin (wedgeCoordinatesInBasis_support x hF Y hY i hi hin) (wedgeCoordinatesInBasis_castLE_ne_zero x hx hF Y hY i hi hin) Tp
      (fun a b hb hab => conj_frobenius_apply_eq_zero_of_lt x hx hF Y hY T hdet c hc a b (by omega) hab) (c i)
      (tensorPower_conj_mulVec_wedgeCoordinatesInBasis x Y T c i (hc i hi)), ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hk : (k : ℕ) < n := by omega
    simp only [D, dif_pos hk]
    rfl
  rw [hcD j hj.le, hcD _ hj, Finset.prod_range_succ]
  congr 1
  simp only [D, dif_pos j.isLt]

end T

section N
variable (N : Matrix (Fin n) (Fin n) F) (hN : ∀ i ≤ m, tensorDerivation i N *ᵥ x i = 0)

theorem tensorDerivation_conj_mulVec_eq_zero (j : ℕ) (h : tensorDerivation j N *ᵥ x j = 0) : tensorDerivation j ((Y⁻¹).val * N * Y.val) *ᵥ wedgeCoordinatesInBasis Y x j = 0 := by
  have e : (Y⁻¹).val * N = (Y⁻¹).val * N * Y.val * (Y⁻¹).val := by
    rw [mul_assoc _ Y.val, Units.mul_inv, mul_one]
  rw [wedgeCoordinatesInBasis, Matrix.mulVec_mulVec, ← tpw_mul_tensorDerivation_of_intertwine j _ N _ e, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

include hx hF hY hN in
theorem conj_monodromy_apply_eq_zero_of_lt [CharZero F] (a b : Fin n) (hb : (b : ℕ) < m) (hab : b < a) :
    ((Y⁻¹).val * N * Y.val) a b = 0 := by
  have hab' : (b : ℕ) < a := hab
  have hjn : (b : ℕ) + 1 ≤ n := by omega
  exact tri_N hjn (wedgeCoordinatesInBasis_support x hF Y hY _ hb hjn) (wedgeCoordinatesInBasis_castLE_ne_zero x hx hF Y hY _ hb hjn) _
    (tensorDerivation_conj_mulVec_eq_zero x Y N _ (hN _ hb)) (Fin.last b) a (by simp; omega)

include hmn hx hF hY hN in
theorem conj_monodromy_diag_eq_zero [CharZero F] (j : Fin n) (hj : (j : ℕ) < m) : ((Y⁻¹).val * N * Y.val) j j = 0 := by
  set Np := (Y⁻¹).val * N * Y.val with hNp
  let E : ℕ → F := fun l => if h : l < n then Np ⟨l, h⟩ ⟨l, h⟩ else 0
  have hE : ∀ i ≤ m, ∑ l ∈ Finset.range i, E l = 0 := by
    intro i hi
    have hin : i ≤ n := by omega
    rw [← Fin.sum_univ_eq_sum_range, ← trace_N hin (wedgeCoordinatesInBasis_support x hF Y hY i hi hin)
      (wedgeCoordinatesInBasis_castLE_ne_zero x hx hF Y hY i hi hin) Np (tensorDerivation_conj_mulVec_eq_zero x Y N i (hN i hi))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (k : ℕ) < n := by omega
    simp only [E, dif_pos hk]
    rfl
  have h1 := hE _ hj
  have h2 := hE j hj.le
  rw [Finset.sum_range_succ, h2, zero_add] at h1
  simpa [E, dif_pos j.isLt] using h1

end N
end

end TensorEigenvalueDiagonal

theorem flagAm_holds : PartialFlagRelations.FlagAm := by
  intro F _ _ n m x 𝒯 N hmn hx hF hdet hc hN
  obtain ⟨Y, hY⟩ := PartialFlagRelations.exists_basis_adapted_to_flag x hmn hx hF
  refine ⟨Y, fun P hP i j hj => ⟨fun hij => TensorEigenvalueDiagonal.conj_frobenius_apply_eq_zero_of_lt x hx hF Y hY P.1 (hdet P hP) P.2
    (hc P hP) i j hj hij, TensorEigenvalueDiagonal.eigenvalue_mul_conj_diag_eq_succ x hmn hx hF Y hY P.1 (hdet P hP) P.2 (hc P hP) j hj⟩,
    fun i j hj hij => ?_⟩
  rcases eq_or_lt_of_le hij with h | h
  · subst h
    exact TensorEigenvalueDiagonal.conj_monodromy_diag_eq_zero x hmn hx hF Y hY N hN j hj
  · exact TensorEigenvalueDiagonal.conj_monodromy_apply_eq_zero_of_lt x hx hF Y hY N hN i j hj h

end SemistableCompatibility
end
section

open scoped Matrix

namespace SemistableCompatibility
namespace PartialFlagPolynomials
open Matrix MvPolynomial PartialFlagRelations
noncomputable section
variable {n m : ℕ}

abbrev VrM (n m : ℕ) : Type := Σ i : Fin (m + 1), (Fin i → Fin n)
abbrev PlM (n m : ℕ) : Type := MvPolynomial (VrM n m) ℤ
def gXM (n m : ℕ) : ∀ i : Fin (m + 1), (Fin i → Fin n) → PlM n m := fun i I => X ⟨i, I⟩
def wtM (n m : ℕ) : VrM n m → (Fin (m + 1) →₀ ℕ) := fun v => Finsupp.single v.1 1

def partialFlagPolys (n m : ℕ) : Set (PlM n m) := {F |
  (∃ (i : Fin (m + 1)) (I : Fin i → Fin n) (k k' : Fin i), k ≠ k' ∧ I k = I k' ∧ F = gXM n m i I) ∨
  (∃ (i : Fin (m + 1)) (I : Fin i → Fin n) (σ : Equiv.Perm (Fin i)),
     F = gXM n m i (I ∘ σ) - C (Equiv.Perm.sign σ : ℤ) * gXM n m i I) ∨
  (∃ (i : Fin (m + 1)) (_ : (i : ℕ) < n) (r : Fin (n - i + 1) → (Fin (i + 1) → Fin n)) (c : Fin (n - i + 1) → Fin n),
     F = ((wedgeMatrix i (gXM n m i)).submatrix r c).det) ∨
  (∃ (i : Fin m) (r : Fin (n - i + 1) → ((Fin (i + 1) → Fin n) ⊕ (Fin (i + 1 + 1) → Fin n)))
     (c : Fin (n - i + 1) → Fin n),
     F = ((fromRows (wedgeMatrix i (gXM n m i.castSucc)) (wedgeMatrix (i + 1) (gXM n m i.succ))).submatrix r c).det)}

theorem map_wedge₂ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i : ℕ) (y : (Fin i → Fin n) → R) :
    (wedgeMatrix i y).map f = wedgeMatrix i (fun I => f (y I)) := by
  ext I l
  simp [wedgeMatrix, map_sum, apply_ite]

theorem partialFlagPolys_iff {R : Type} [CommRing R] (x : ∀ i : ℕ, (Fin i → Fin n) → R) :
    IsPartialFlag m x ↔ ∀ F ∈ partialFlagPolys n m, aeval (fun v : VrM n m => x v.1 v.2) F = 0 := by
  have hg : ∀ i I, aeval (fun v : VrM n m => x v.1 v.2) (gXM n m i I) = x i I := fun i I => aeval_X _ _
  have hw : ∀ i : Fin (m + 1),
      (wedgeMatrix (i : ℕ) (gXM n m i)).map ((aeval (R := ℤ) (fun v : VrM n m => x v.1 v.2) : PlM n m →ₐ[ℤ] R) :
        PlM n m →+* R) = wedgeMatrix i (x i) := by
    intro i
    rw [map_wedge₂]
    exact congrArg (wedgeMatrix _) (funext fun I => hg i I)
  constructor
  · rintro ⟨h1, h2, h3⟩ F (⟨i, I, k, k', hk, e, rfl⟩ | ⟨i, I, σ, rfl⟩ | ⟨i, hi, r, c, rfl⟩ | ⟨i, r, c, rfl⟩)
    · rw [hg]; exact (h1 i (by omega)).1 I k k' hk e
    · rw [map_sub, map_mul, hg, hg, aeval_C, (h1 i (by omega)).2, algebraMap_int_eq, eq_intCast, zsmul_eq_mul,
        sub_self]
    · have := h2 i (by omega) hi r c
      rw [← AlgHom.coe_toRingHom, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, hw i]
      exact this
    · have := h3 i i.isLt r c
      rw [← AlgHom.coe_toRingHom, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map]
      convert this using 3
      ext (a | a) l
      · exact congrFun (congrFun (hw i.castSucc) a) l
      · exact congrFun (congrFun (hw i.succ) a) l
  · intro h
    refine ⟨fun i hi => ⟨fun I k k' hk e => ?_, fun I σ => ?_⟩, fun i hi hin r c => ?_, fun i hi r c => ?_⟩
    · rw [← hg ⟨i, by omega⟩]; exact h _ (.inl ⟨⟨i, by omega⟩, I, k, k', hk, e, rfl⟩)
    · have := h _ (.inr (.inl ⟨⟨i, by omega⟩, I, σ, rfl⟩))
      rw [map_sub, map_mul, hg, hg, aeval_C, algebraMap_int_eq, eq_intCast, sub_eq_zero] at this
      rw [this, zsmul_eq_mul]
    · have := h _ (.inr (.inr (.inl ⟨⟨i, by omega⟩, hin, r, c, rfl⟩)))
      rw [← AlgHom.coe_toRingHom, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map,
        hw ⟨i, by omega⟩] at this
      exact this
    · have := h _ (.inr (.inr (.inr ⟨⟨i, hi⟩, r, c, rfl⟩)))
      rw [← AlgHom.coe_toRingHom, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map] at this
      convert this using 3
      ext (a | a) l
      · exact (congrFun (congrFun (hw (Fin.castSucc ⟨i, hi⟩)) a) l).symm
      · exact (congrFun (congrFun (hw (Fin.succ ⟨i, hi⟩)) a) l).symm

theorem det_hom {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (PlM n m)) (d : ι → (Fin (m + 1) →₀ ℕ))
    (h : ∀ a b, IsWeightedHomogeneous (wtM n m) (M a b) (d a)) :
    IsWeightedHomogeneous (wtM n m) M.det (∑ a, d a) := by
  rw [det_apply']
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [← eq_intCast (C : ℤ →+* PlM n m), ← Equiv.sum_comp σ d]
  exact (IsWeightedHomogeneous.prod _ _ _ fun i _ => h _ _).C_mul _

theorem wedge_hom (i : Fin (m + 1)) (a b) :
    IsWeightedHomogeneous (wtM n m) (wedgeMatrix i (gXM n m i) a b) (Finsupp.single i 1) := by
  simp only [wedgeMatrix]
  refine IsWeightedHomogeneous.sum _ _ _ fun k _ => ?_
  have h1 : IsWeightedHomogeneous (wtM n m) ((-1 : PlM n m) ^ (k : ℕ)) 0 := by
    simpa using ((isWeightedHomogeneous_one (R := ℤ) (wtM n m)).neg.pow (k : ℕ))
  split_ifs
  · have := h1.mul (isWeightedHomogeneous_X ℤ (wtM n m) ⟨i, a ∘ k.succAbove⟩)
    rw [zero_add] at this
    exact this
  · simpa using h1.mul (isWeightedHomogeneous_zero ℤ (wtM n m) (Finsupp.single i 1))

theorem partialFlagPolys_hom : ∀ F ∈ partialFlagPolys n m, ∃ d, IsWeightedHomogeneous (wtM n m) F d := by
  rintro F (⟨i, I, k, k', hk, e, rfl⟩ | ⟨i, I, σ, rfl⟩ | ⟨i, hi, r, c, rfl⟩ | ⟨i, r, c, rfl⟩)
  · exact ⟨_, isWeightedHomogeneous_X ℤ _ _⟩
  · exact ⟨Finsupp.single i 1, (isWeightedHomogeneous_X ℤ (wtM n m) ⟨i, I ∘ σ⟩).sub
      ((isWeightedHomogeneous_X ℤ (wtM n m) ⟨i, I⟩).C_mul _)⟩
  · exact ⟨_, det_hom _ (fun _ => Finsupp.single i 1) fun a b => wedge_hom i _ _⟩
  · refine ⟨_, det_hom _ (fun a => Sum.elim (fun _ => Finsupp.single i.castSucc 1)
      (fun _ => Finsupp.single i.succ 1) (r a)) fun a b => ?_⟩
    simp only [submatrix_apply]
    generalize r a = z
    rcases z with z | z
    · exact wedge_hom i.castSucc _ _
    · exact wedge_hom i.succ _ _

end
end PartialFlagPolynomials
end SemistableCompatibility
end
section

open scoped Matrix

namespace SemistableCompatibility
namespace PartialFlagTensorPower
open Matrix PartialFlagRelations MatrixTensorPowerDerivation
noncomputable section
variable {F : Type} [CommRing F] {n : ℕ}

theorem isPartialFlag_tensorPower (h2 : ∀ z : F, z + z = 0 → z = 0) (G G' : Matrix (Fin n) (Fin n) F) (hG : G * G' = 1)
    {m : ℕ} {x : ∀ i : ℕ, (Fin i → Fin n) → F} (hx : IsPartialFlag m x) :
    IsPartialFlag m (fun i => tpw i G *ᵥ x i) := by
  have W : ∀ (i : ℕ) (y : (Fin i → Fin n) → F), wedgeMatrix i (tpw i G *ᵥ y) = tpw (i + 1) G * wedgeMatrix i y * G' :=
    fun i y => by rw [tensorPower_mul_wedge, Matrix.mul_assoc, hG, Matrix.mul_one]
  refine ⟨fun i hi => alternating_tensorPower_mulVec h2 G (hx.1 i hi), fun i hi hin => ?_, fun i hi => ?_⟩
  · beta_reduce
    rw [W]
    exact minorsVanish_mul_mul (hx.2.1 i hi hin) _ _
  · beta_reduce
    rw [W, W, show fromRows (tpw (i + 1) G * wedgeMatrix i (x i) * G')
        (tpw (i + 1 + 1) G * wedgeMatrix (i + 1) (x (i + 1)) * G') = fromBlocks (tpw (i + 1) G) 0 0
        (tpw (i + 1 + 1) G) * fromRows (wedgeMatrix i (x i)) (wedgeMatrix (i + 1) (x (i + 1))) * G' by
      rw [fromBlocks_mul_fromRows, fromRows_mul]; simp]
    exact minorsVanish_mul_mul (hx.2.2 i hi) _ _

theorem wedge_smul_eq_smul_one_mul (i : ℕ) (c : F) (y : (Fin i → Fin n) → F) :
    wedgeMatrix i (c • y) = (c • (1 : Matrix (Fin (i + 1) → Fin n) (Fin (i + 1) → Fin n) F)) * wedgeMatrix i y *
      (1 : Matrix (Fin n) (Fin n) F) := by
  rw [Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
  ext I l
  simp only [wedgeMatrix, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

theorem isPartialFlag_smul (c : ℕ → F) {m : ℕ} {x : ∀ i : ℕ, (Fin i → Fin n) → F} (hx : IsPartialFlag m x) :
    IsPartialFlag m (fun i => c i • x i) := by
  refine ⟨fun i hi => ⟨fun I k k' hk e => ?_, fun I σ => ?_⟩, fun i hi hin => ?_, fun i hi => ?_⟩
  · simp [(hx.1 i hi).1 I k k' hk e]
  · simp only [Pi.smul_apply, smul_eq_mul, (hx.1 i hi).2 I σ]
    rw [zsmul_eq_mul, zsmul_eq_mul]
    ring
  · beta_reduce
    rw [wedge_smul_eq_smul_one_mul]
    exact minorsVanish_mul_mul (hx.2.1 i hi hin) _ _
  · beta_reduce
    rw [wedge_smul_eq_smul_one_mul, wedge_smul_eq_smul_one_mul, show fromRows ((c i • (1 : Matrix (Fin (i + 1) → Fin n) (Fin (i + 1) → Fin n) F)) *
        wedgeMatrix i (x i) * (1 : Matrix (Fin n) (Fin n) F)) ((c (i + 1) • (1 : Matrix (Fin (i + 1 + 1) → Fin n) (Fin (i + 1 + 1) → Fin n) F)) *
        wedgeMatrix (i + 1) (x (i + 1)) * (1 : Matrix (Fin n) (Fin n) F)) = fromBlocks (c i • (1 : Matrix (Fin (i + 1) → Fin n) (Fin (i + 1) → Fin n) F)) 0 0
        (c (i + 1) • (1 : Matrix (Fin (i + 1 + 1) → Fin n) (Fin (i + 1 + 1) → Fin n) F)) *
        fromRows (wedgeMatrix i (x i)) (wedgeMatrix (i + 1) (x (i + 1))) * (1 : Matrix (Fin n) (Fin n) F) by
      rw [fromBlocks_mul_fromRows, fromRows_mul]; simp]
    exact minorsVanish_mul_mul (hx.2.2 i hi) _ _

def ewd (n i : ℕ) : (Fin i → Fin n) → F := fun J =>
  if h : i ≤ n then ((1 : Matrix (Fin n) (Fin n) F).submatrix J (Fin.castLE h)).det else 0

theorem alternating_standardWedge (i : ℕ) : IsAlternatingTensor i (ewd (F := F) n i) := by
  refine ⟨fun I k k' hk e => ?_, fun I σ => ?_⟩
  · simp only [ewd]
    split_ifs with h
    · exact det_zero_of_row_eq hk (funext fun c => by simp only [submatrix_apply]; rw [e])
    · rfl
  · simp only [ewd]
    split_ifs with h
    · rw [show (1 : Matrix (Fin n) (Fin n) F).submatrix (I ∘ σ) (Fin.castLE h) =
        ((1 : Matrix (Fin n) (Fin n) F).submatrix I (Fin.castLE h)).submatrix σ id from rfl, det_permute,
        zsmul_eq_mul]
    · simp

theorem wedge_standardWedge_apply_of_lt (i : ℕ) (I : Fin (i + 1) → Fin n) (l : Fin n) (hl : (l : ℕ) < i) :
    wedgeMatrix i (ewd (F := F) n i) I l = 0 := by
  by_cases h : i ≤ n
  · let Q : Matrix (Fin (i + 1)) (Fin (i + 1)) F := fun k c =>
      (1 : Matrix (Fin n) (Fin n) F) (I k) ((Fin.cons l (Fin.castLE h) : Fin (i + 1) → Fin n) c)
    have e1 := det_succ_column_zero Q
    have e2 : Q.det = 0 := det_zero_of_column_eq (i := 0) (j := (⟨l, hl⟩ : Fin i).succ)
      (Fin.succ_ne_zero _).symm fun k => by simp [Q]; rfl
    rw [e2] at e1
    rw [e1]
    simp only [wedgeMatrix, ewd, dif_pos h]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Q, Fin.cons_zero, one_apply]
    split_ifs with h1
    · rw [mul_one]
      rfl
    · simp
  · simp only [wedgeMatrix, ewd, dif_neg h]
    simp

theorem minorsVanish_of_columns_zero {a : Type} (i : ℕ) (M : Matrix a (Fin n) F) (hM : ∀ r (l : Fin n), (l : ℕ) < i → M r l = 0) :
    MinZ (n - i + 1) M := by
  intro r c
  by_cases hinj : Function.Injective c
  · by_cases hall : ∀ k, i ≤ (c k : ℕ)
    · exfalso
      have := Fintype.card_le_of_injective (fun k => (⟨c k - i, by have := (c k).isLt; have := hall k; omega⟩ :
        Fin (n - i))) fun k k' e => hinj (Fin.ext (by
          have h1 := congrArg Fin.val e; have := hall k; have := hall k'; simp at h1; omega))
      simp at this
    · push Not at hall
      obtain ⟨k, hk⟩ := hall
      exact det_eq_zero_of_column_eq_zero k fun r' => hM _ _ hk
  · obtain ⟨k, k', e, hk⟩ : ∃ k k', c k = c k' ∧ k ≠ k' := by
      by_contra h
      push Not at h
      exact hinj fun k k' e => h k k' e
    exact det_zero_of_column_eq hk fun r' => by simp [e]

theorem isPartialFlag_ewd {m : ℕ} : IsPartialFlag m (fun i => ewd (F := F) n i) := by
  refine ⟨fun i _ => alternating_standardWedge i, fun i hi hin => minorsVanish_of_columns_zero i _ fun I l hl => wedge_standardWedge_apply_of_lt i I l hl,
    fun i hi => minorsVanish_of_columns_zero i _ fun I l hl => ?_⟩
  rcases I with I | I
  · exact wedge_standardWedge_apply_of_lt i I l hl
  · exact wedge_standardWedge_apply_of_lt (i + 1) I l (by omega)

theorem standardWedge_last (i : ℕ) (h : i ≤ n) : ewd (F := F) n i (Fin.castLE h) = 1 := by
  simp only [ewd, dif_pos h]
  rw [show (1 : Matrix (Fin n) (Fin n) F).submatrix (Fin.castLE h) (Fin.castLE h) = 1 by
    ext a b; simp [one_apply, Fin.castLE_inj]]
  exact det_one

end
end PartialFlagTensorPower
end SemistableCompatibility
end
section

open scoped Matrix

namespace SemistableCompatibility
namespace PartialFlagArgument
open PadicHodge PadicHodge.Z PadicHodge.W Matrix MatrixTensorPowerDerivation FlagRelationProjection PartialFlagRelations
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem two_TT (z : TT p) (h : z + z = 0) : z = 0 := by
  have u : IsUnit (2 : TT p) := by
    have := (IsUnit.mk0 (2 : Qp p) two_ne_zero).map (algebraMap (Qp p) (TT p))
    rwa [map_ofNat] at this
  rw [← two_mul] at h
  exact u.mul_right_eq_zero.1 h

theorem isPartialFlag_congr {F : Type} [CommRing F] {m : ℕ} {x x' : ∀ i : ℕ, (Fin i → Fin n) → F}
    (h : ∀ i ≤ m, x i = x' i) (hx : IsPartialFlag m x) : IsPartialFlag m x' := by
  refine ⟨fun i hi => h i hi ▸ hx.1 i hi, fun i hi hin => h i hi ▸ hx.2.1 i hi hin, fun i hi => ?_⟩
  rw [← h i hi.le, ← h (i + 1) hi]
  exact hx.2.2 i hi

theorem isPartialFlag_of_isEigenvalueOn {T K : Type} [CommRing T] [Field K] [Algebra K T] {e : T} (he : e ≠ 0) {m : ℕ}
    {x : ∀ i : ℕ, (Fin i → Fin n) → T} {x' : ∀ i : ℕ, (Fin i → Fin n) → K}
    (h : ∀ i ≤ m, ∀ I, IsEigenvalueOn e (x i I) (x' i I)) (hx : IsPartialFlag m x) : IsPartialFlag m x' := by
  refine ⟨fun i hi => ⟨fun I k k' hk e' => isEigenvalueOn_eq_zero he (h i hi I) ((hx.1 i hi).1 I k k' hk e'),
    fun I σ => rl_unique he (h i hi _) ?_⟩, fun i hi hin => minorsVanish_of_isEigenvalueOn he (isEigenvalueOn_wedge (h i hi)) (hx.2.1 i hi hin),
    fun i hi => minorsVanish_of_isEigenvalueOn he (fun a b => ?_) (hx.2.2 i hi)⟩
  · rw [(hx.1 i hi).2 I σ, zsmul_eq_mul, zsmul_eq_mul]; exact isEigenvalueOn_mul (isEigenvalueOn_intCast _) (h i hi I)
  · rcases a with a | a
    · exact isEigenvalueOn_wedge (h i hi.le) a b
    · exact isEigenvalueOn_wedge (h (i + 1) hi) a b

theorem proj_m (hF : T.OpenSubgroupInvariantsStructure p) {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) (m : ℕ)
    (c : ∀ i : ℕ, (Fin i → Fin n) → TT p) (hc : ∀ (i : ℕ) s, ∀ g ∈ U, galoisActionTensor g (c i s) = c i s)
    (V0 : GL (Fin n) (TT p)) (y : ∀ i : ℕ, (Fin i → Fin n) → TT p)
    (hy : ∀ i ≤ m, y i = tpw i V0.val *ᵥ c i) (b : ℕ → Qp p) (hb : ∀ i ≤ m, b i ≠ 0)
    (hφ : ∀ i ≤ m, ∀ s, frobeniusTensor (y i s) = algebraMap _ _ (b i) * y i s) (hy0 : ∀ i ≤ m, y i ≠ 0) :
    ∃ e : TT p, e ≠ 0 ∧ ∃ c' : ∀ i : ℕ, (Fin i → Fin n) → Qp p,
      (∀ (i : ℕ) s, IsEigenvalueOn e (c i s) (c' i s)) ∧ ∀ i ≤ m, c' i ≠ 0 := by
  obtain ⟨f, ε, hco, -, -, htr, hsp⟩ := hF U hU
  have key : ∀ x : TT p, (∀ g ∈ U, galoisActionTensor g x = x) → ∃ q, IsEigenvalueOn (ε 0) x q := fun x hx => by
    obtain ⟨a, rfl⟩ := hsp x hx
    refine ⟨a 0, ?_⟩
    rw [IsEigenvalueOn, Finset.mul_sum, Finset.sum_eq_single 0]
    · rw [mul_left_comm, (hco.idem 0).eq]
    · intro j _ hj
      rw [mul_left_comm, hco.ortho (Ne.symm hj), mul_zero]
    · simp
  choose c' hc' using fun (i : ℕ) s => key (c i s) (hc i s)
  have ney : ∀ i ≤ m, ∃ s, ε 0 * y i s ≠ 0 := fun i hi => by
    by_contra hne
    simp only [not_exists, not_not] at hne
    refine hy0 i hi (funext fun s => ?_)
    have h1 : ∀ j, ε j * y i s = 0 := fun j => by
      obtain ⟨k, hk⟩ := htr 0 j
      have := congrArg (⇑(frobeniusTensor (p := p) ^ k)) (hne s)
      rw [map_mul, map_zero, AlgHom.coe_pow, hk, FrobeniusIterateProjection.frobeniusTensor_iterate_of_eigenvector _ _ (hφ i hi s), mul_left_comm,
        ← Algebra.smul_def, smul_eq_zero] at this
      exact this.resolve_left (pow_ne_zero _ (hb i hi))
    rw [← one_mul (y i s), ← hco.complete, Finset.sum_mul]
    exact Finset.sum_eq_zero fun j _ => h1 j
  obtain ⟨s0, hs0⟩ := ney 0 (Nat.zero_le _)
  refine ⟨ε 0, fun h => hs0 (by rw [h, zero_mul]), c', hc', fun i hi h0 => ?_⟩
  obtain ⟨s, hs⟩ := ney i hi
  apply hs
  rw [hy i hi]
  simp only [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_eq_zero fun J _ => ?_
  rw [mul_left_comm, hc' i J, congrFun h0 J]
  simp

theorem flag_arg_m (hFS : SemistableCompatibility.T.OpenSubgroupInvariantsStructure p) (hFA : FlagAm) {H : Subgroup (Γ p)} {ρ : LRep p n}
    {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)} {N : Matrix (Fin n) (Fin n) (Qp p)} (hW : IsWeilDeligneRepOf H ρ r N)
    (hunit : ∀ g ∈ H, InWeilGroup g → IsUnit (r g)) (f m : ℕ) (hmn : m ≤ n) (a b : ℕ → Qp p)
    (hb : ∀ i ≤ m, b i ≠ 0) (hba : ∀ i ≤ m, b i ^ f = a i) (y : ∀ i : ℕ, (Fin i → Fin n) → TT p)
    (hy0 : ∀ i ≤ m, y i ≠ 0)
    (hy1 : ∀ i ≤ m, ∀ g ∈ H,
      (tpw i (ρ g).val).map (algebraMap (Qp p) (TT p)) *ᵥ (fun s => galoisActionTensor g (y i s)) = y i)
    (hφ : ∀ i ≤ m, ∀ s, frobeniusTensor (y i s) = algebraMap _ _ (b i) * y i s) (hfl : IsPartialFlag m y) :
    ∃ Y : GL (Fin n) (Qp p),
      (∀ g ∈ H, Deg g 0 0 → ∀ (i j : Fin n), (j : ℕ) < m →
        (j < i → (Y⁻¹.val * r g * Y.val) i j = 0) ∧ (Y⁻¹.val * r g * Y.val) j j = 1) ∧
      (∀ g ∈ H, Deg g 0 f → ∀ (i j : Fin n), (j : ℕ) < m →
        (j < i → (Y⁻¹.val * r g * Y.val) i j = 0) ∧ a j * (Y⁻¹.val * r g * Y.val) j j = a (j + 1)) ∧
      ∀ (i j : Fin n), (j : ℕ) < m → j ≤ i → (Y⁻¹.val * N * Y.val) i j = 0 := by
  classical
  let Yp : ∀ i : Fin (n + 1), (Fin i → Fin n) → TT p := fun i => if (i : ℕ) ≤ m then y i else 0
  obtain ⟨U, V0, c, hU, cinv, hyc, htdr, hine, hfro⟩ := WeilDeligneFrobeniusDescent.descend hW f (fun i => a i) Yp
    (fun i g hg => by
      by_cases h : (i : ℕ) ≤ m
      · simp only [Yp, if_pos h]; exact hy1 i h g hg
      · simp only [Yp, if_neg h, Pi.zero_apply, map_zero]
        exact mulVec_zero _)
    (fun i s => by
      by_cases h : (i : ℕ) ≤ m
      · simp only [Yp, if_pos h]
        rw [FrobeniusIterateProjection.frobeniusTensor_iterate_of_eigenvector _ _ (hφ i h s), hba i h]
      · simp only [Yp, if_neg h, Pi.zero_apply, mul_zero]
        exact iterate_map_zero _ _)
  let cN : ∀ i : ℕ, (Fin i → Fin n) → TT p := fun i => if h : i ≤ n then c ⟨i, by omega⟩ else 0
  have cNe : ∀ i (h : i ≤ n), cN i = c ⟨i, by omega⟩ := fun i h => by simp only [cN, dif_pos h]
  have hyN : ∀ i ≤ m, y i = tpw i V0.val *ᵥ cN i := fun i hi => by
    have := hyc ⟨i, by omega⟩
    simp only [Yp, if_pos hi] at this
    rw [cNe i (by omega)]
    exact this
  have cNinv : ∀ (i : ℕ) s, ∀ g ∈ U, galoisActionTensor g (cN i s) = cN i s := fun i s g hg => by
    by_cases h : i ≤ n
    · rw [cNe i h]; exact cinv ⟨i, by omega⟩ s g hg
    · simp only [cN, dif_neg h, Pi.zero_apply, map_zero]
  obtain ⟨e, he, c', hrel, hc0⟩ := proj_m hFS hU m cN cNinv V0 y hyN b hb hφ hy0
  have hcy : ∀ i ≤ m, cN i = tpw i V0⁻¹.val *ᵥ y i := fun i hi => by
    rw [hyN i hi, mulVec_mulVec, tensorPower_inv_mul, one_mulVec]
  have hflc : IsPartialFlag m cN := by
    have := PartialFlagTensorPower.isPartialFlag_tensorPower two_TT V0⁻¹.val V0.val
      (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) hfl
    exact isPartialFlag_congr (fun i hi => (hcy i hi).symm) this
  have hfl' : IsPartialFlag m c' := isPartialFlag_of_isEigenvalueOn he (fun i _ I => hrel i I) hflc
  have hN' : ∀ i ≤ m, tensorDerivation i N *ᵥ c' i = 0 := fun i hi => by
    have := mulVec_eq_smul_of_isEigenvalueOn he (tensorDerivation i N) (hrel i) 0 (by
      rw [cNe i (by omega), htdr ⟨i, by omega⟩, map_zero, zero_smul])
    rwa [zero_smul] at this
  have hdet : ∀ g ∈ H, InWeilGroup g → IsUnit (r g).det := fun g hg hw =>
    (Matrix.isUnit_iff_isUnit_det _).1 (hunit g hg hw)
  obtain ⟨Y, hY, hNY⟩ := hFA (Qp p) n m c'
    {P | ∃ g ∈ H, (Deg g 0 0 ∧ P = (r g, fun _ => 1)) ∨ (Deg g 0 f ∧ P = (r g, a))} N hmn hc0 hfl'
    (by
      rintro _ ⟨g, hg, ⟨hd, rfl⟩ | ⟨hd, rfl⟩⟩
      · exact hdet g hg ⟨0, 0, hd⟩
      · exact hdet g hg ⟨0, f, hd⟩)
    (by
      rintro _ ⟨g, hg, ⟨hd, rfl⟩ | ⟨hd, rfl⟩⟩ i hi
      · rw [one_smul]
        have := mulVec_eq_smul_of_isEigenvalueOn he (tpw i (r g)) (hrel i) 1 (by
          rw [cNe i (by omega), hine ⟨i, by omega⟩ g hg hd, map_one, one_smul])
        rwa [one_smul] at this
      · exact mulVec_eq_smul_of_isEigenvalueOn he (tpw i (r g)) (hrel i) (a i) (by
          rw [cNe i (by omega)]
          exact hfro ⟨i, by omega⟩ g hg hd)) hN'
  refine ⟨Y, fun g hg hd i j hj => ?_, fun g hg hd i j hj => hY (r g, a) ⟨g, hg, .inr ⟨hd, rfl⟩⟩ i j hj,
    hNY⟩
  obtain ⟨h1, h2⟩ := hY (r g, fun _ => 1) ⟨g, hg, .inl ⟨hd, rfl⟩⟩ i j hj
  exact ⟨h1, by simpa using h2⟩

end
end PartialFlagArgument
end SemistableCompatibility
end
section

open scoped Matrix

namespace SemistableCompatibility
namespace PartialFlagConclusion
open PadicHodge PadicHodge.Z PadicHodge.W Matrix PartialFlagRelations
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem flag_final (hFS : SemistableCompatibility.T.OpenSubgroupInvariantsStructure p) (hFA : FlagAm) (hLaw : SemistableCompatibility.T.WeilDeligneLaws p) {H : Subgroup (Γ p)} {ρ : LRep p n}
    (f m : ℕ) (hmn : m ≤ n) (a b : ℕ → Qp p)
    (hb : ∀ i ≤ m, b i ≠ 0) (hba : ∀ i ≤ m, b i ^ f = a i) (y : ∀ i : ℕ, (Fin i → Fin n) → TT p)
    (hy0 : ∀ i ≤ m, y i ≠ 0)
    (hy1 : ∀ i ≤ m, ∀ g ∈ H,
      (tpw i (ρ g).val).map (algebraMap (Qp p) (TT p)) *ᵥ (fun s => galoisActionTensor g (y i s)) = y i)
    (hφ : ∀ i ≤ m, ∀ s, frobeniusTensor (y i s) = algebraMap _ _ (b i) * y i s) (hfl : IsPartialFlag m y) :
    HasWeilDeligneFlag H f ρ m a := by
  intro r N hW
  obtain ⟨-, hunit, hmul, -, U, hU, hU1⟩ := hLaw.str _ _ _ _ _ hW
  obtain ⟨Y, hI, hF, hN⟩ := PartialFlagArgument.flag_arg_m hFS hFA hW hunit f m hmn a b hb hba y hy0 hy1 hφ hfl
  refine ⟨Y, fun g hg hd i j hj => ?_, hF, hN⟩
  obtain ⟨k, hk, hgk⟩ := UnipotentInertiaTrivial.fin_pow hU g
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have hp : ∀ l : ℕ, r (g ^ (l + 1)) = r g ^ (l + 1) := by
    intro l
    induction l with
    | zero => rw [zero_add, pow_one, pow_one]
    | succ l ih =>
      rw [pow_succ g, hmul _ (H.pow_mem hg _) _ hg ⟨0, 0, UnipotentInertiaTrivial.deg_pow hd l⟩ ⟨0, 0, hd⟩, ih, ← pow_succ]
  have h1 : r g ^ (k + 1) = 1 := by
    rw [← hp]; exact hU1 _ hgk (H.pow_mem hg _) (UnipotentInertiaTrivial.deg_pow hd k)
  have hconj : ∀ l : ℕ, (Y⁻¹.val * r g * Y.val) ^ l = Y⁻¹.val * r g ^ l * Y.val := by
    intro l
    induction l with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    | succ l ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Y.val Y⁻¹.val, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  exact TriangularDiagonalPowers.cols_one hmn _ (hI g hg hd) k.succ_pos (by
    rw [hconj, h1, Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]) i j hj

end
end PartialFlagConclusion
end SemistableCompatibility
end
section

open scoped Matrix Topology
open Filter

namespace SemistableCompatibility
namespace TwistedTensorPower
open PadicHodge Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def charTwistedTensorPower (i : ℕ) (ψ : Γ p → (Qp p)ˣ) (ρ : LRep p n) (g : Γ p) : Matrix (Fin i → Fin n) (Fin i → Fin n) (Qp p) :=
  (((ψ g)⁻¹ : (Qp p)ˣ) : Qp p) • tpw i (ρ g).val

theorem prod_le_one {i : ℕ} (a : Fin i → Qp p) (ha : ∀ k, ‖a k‖ ≤ 1) : ‖∏ k, a k‖ ≤ 1 := by
  rw [norm_prod]
  exact CompatibilityTheory.Finset.prod_le_one (fun k _ => norm_nonneg _) fun k _ => ha k

theorem prod_sub {ε : ℝ} (hε : 0 ≤ ε) : ∀ {i : ℕ} (a b : Fin i → Qp p), (∀ k, ‖a k‖ ≤ 1) → (∀ k, ‖b k‖ ≤ 1) →
    (∀ k, ‖a k - b k‖ ≤ ε) → ‖∏ k, a k - ∏ k, b k‖ ≤ ε := by
  intro i
  induction i with
  | zero => intro a b _ _ _; simpa using hε
  | succ i ih =>
    intro a b ha hb hab
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ,
      show a 0 * ∏ k : Fin i, a k.succ - b 0 * ∏ k : Fin i, b k.succ =
        a 0 * (∏ k : Fin i, a k.succ - ∏ k : Fin i, b k.succ) + (a 0 - b 0) * ∏ k : Fin i, b k.succ by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha 0)).trans
        (ih _ _ (fun k => ha _) (fun k => hb _) fun k => hab _)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (prod_le_one _ fun k => hb _)).trans (hab 0)

theorem inv_near {u : Qp p} {ε : ℝ} (hε : ε < 1) (hu : ‖u - 1‖ ≤ ε) : ‖u⁻¹ - 1‖ ≤ ε := by
  have h1 : ‖u‖ = 1 := by
    have e : u = 1 + (u - 1) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; linarith), norm_one]
    exact max_eq_left (by linarith)
  have hu0 : u ≠ 0 := fun h => by simp [h] at h1
  rw [show u⁻¹ - 1 = -(u - 1) * u⁻¹ by field_simp; ring, norm_mul, norm_neg, norm_inv, h1, inv_one, mul_one]
  exact hu

theorem norm_tensorPower_le_one (i : ℕ) (ψ : Γ p → (Qp p)ˣ) (ρ : LRep p n) (g : Γ p) (hρ : ∀ s u, ‖(ρ g).val s u‖ ≤ 1)
    (I J : Fin i → Fin n) : ‖tpw i (ρ g).val I J‖ ≤ 1 :=
  prod_le_one _ fun k => hρ _ _

theorem norm_twistedTensorPower_sub_le (i : ℕ) (ψ : Γ p → (Qp p)ˣ) (ρ ρ' : LRep p n) (g : Γ p) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1)
    (hρ : ∀ s u, ‖(ρ g).val s u‖ ≤ 1) (hρ' : ∀ s u, ‖(ρ' g).val s u‖ ≤ 1)
    (hd : ∀ s u, ‖(ρ' g).val s u - (ρ g).val s u‖ ≤ ε) (hψ : ‖((ψ g : (Qp p)ˣ) : Qp p) - 1‖ ≤ ε)
    (I J : Fin i → Fin n) : ‖charTwistedTensorPower i ψ ρ' g I J - tpw i (ρ g).val I J‖ ≤ ε := by
  have h1 := prod_sub hε0 (fun k => (ρ' g).val (I k) (J k)) (fun k => (ρ g).val (I k) (J k))
    (fun k => hρ' _ _) (fun k => hρ _ _) fun k => hd _ _
  have h2 := inv_near hε hψ
  simp only [charTwistedTensorPower, Matrix.smul_apply, smul_eq_mul, tpw, Units.val_inv_eq_inv_val] at h1 h2 ⊢
  set A := ∏ k, (ρ' g).val (I k) (J k)
  set B := ∏ k, (ρ g).val (I k) (J k)
  rw [show (((ψ g : (Qp p)ˣ) : Qp p))⁻¹ * A - B = (((ψ g : (Qp p)ˣ) : Qp p))⁻¹ * (A - B) +
      ((((ψ g : (Qp p)ˣ) : Qp p))⁻¹ - 1) * B by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · have hn : ‖(((ψ g : (Qp p)ˣ) : Qp p))⁻¹‖ ≤ 1 := by
      have e : (((ψ g : (Qp p)ˣ) : Qp p))⁻¹ = 1 + ((((ψ g : (Qp p)ˣ) : Qp p))⁻¹ - 1) := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) (h2.trans hε.le))
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hn).trans h1
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (prod_le_one _ fun k => hρ _ _)).trans h2

theorem ch1_mul {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} (h : IsRepL H (ch1 ψ)) {g g' : Γ p} (hg : g ∈ H)
    (hg' : g' ∈ H) : ψ (g * g') = ψ g * ψ g' := by
  have := congrArg (fun M : GL (Fin 1) (Qp p) => M.val 0 0) (h.2.1 g hg g' hg')
  simp only [ch1, dgL, Units.val_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at this
  exact Units.ext this

theorem ch1_cont {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} (h : IsRepL H (ch1 ψ)) :
    ContinuousOn (fun g => (((ψ g)⁻¹ : (Qp p)ˣ) : Qp p)) H := by
  have h1 : ContinuousOn (fun g => ((ψ g : (Qp p)ˣ) : Qp p)) H := by
    have := h.2.2
    rw [continuousOn_iff_continuous_domRestrict] at this ⊢
    have e := this.matrix_elem 0 0
    simp only [ch1, dgL, Matrix.diagonal_apply_eq] at e
    exact e
  simp only [Units.val_inv_eq_inv_val]
  exact h1.inv₀ fun g _ => Units.ne_zero _

theorem twistedTensorPower_mul {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} {ρ : LRep p n} (hψ : IsRepL H (ch1 ψ))
    (hρ : ∀ g ∈ H, ∀ g' ∈ H, ρ (g * g') = ρ g * ρ g') (i : ℕ) {g g' : Γ p} (hg : g ∈ H) (hg' : g' ∈ H) :
    charTwistedTensorPower i ψ ρ (g * g') = charTwistedTensorPower i ψ ρ g * charTwistedTensorPower i ψ ρ g' := by
  simp only [charTwistedTensorPower, ch1_mul hψ hg hg', hρ g hg g' hg', Units.val_mul, MatrixTensorPowerDerivation.tensorPower_mul₄, _root_.mul_inv_rev,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem tensorPower_cont {H : Subgroup (Γ p)} {ρ : LRep p n} (hρ : ContinuousOn (fun g => (ρ g).val) H) (i : ℕ) :
    ContinuousOn (fun g => tpw i (ρ g).val) H := by
  rw [continuousOn_iff_continuous_domRestrict] at hρ ⊢
  refine continuous_matrix fun I J => ?_
  show Continuous fun a : H => ∏ k, (ρ a).val (I k) (J k)
  exact continuous_finsetProd _ fun k _ => hρ.matrix_elem (I k) (J k)

theorem twistedTensorPower_continuousOn {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} {ρ : LRep p n} (hψ : IsRepL H (ch1 ψ))
    (hρ : ContinuousOn (fun g => (ρ g).val) H) (i : ℕ) : ContinuousOn (charTwistedTensorPower i ψ ρ) H :=
  (ch1_cont hψ).smul (tensorPower_cont hρ i)

end
end TwistedTensorPower
end SemistableCompatibility
end
section

open scoped Matrix Topology
open Filter

namespace SemistableCompatibility
namespace PartialFlagLimit
open PadicHodge PadicHodge.Z PadicHodge.W Matrix PartialFlagRelations TwistedTensorPower
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem limFm_of_x (hPT : SemistableCompatibility.T.BoundedPolePeriodLimit p) (hFS : SemistableCompatibility.T.OpenSubgroupInvariantsStructure p) (hFA : FlagAm) (hLaw : SemistableCompatibility.T.WeilDeligneLaws p) (n m f bd : ℕ)
    (hmn : m ≤ n) (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) (ρ : LRep p n) (hρ : IsRepL H ρ)
    (hρi : IsIntegralRepOn H ρ) (ρs : ℕ → LRep p n) (hρs : ∀ t, IsRepL H (ρs t) ∧ IsIntegralRepOn H (ρs t))
    (hconv : ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, ∀ g ∈ H, ∀ s u, ‖(ρs t g).val s u - (ρ g).val s u‖ ≤ ε)
    (ψ : ℕ → ℕ → Γ p → (Qp p)ˣ) (hψ : ∀ t i, i ≤ m → IsRepL H (ch1 (ψ t i)))
    (hψc : ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, ∀ i ≤ m, ∀ g ∈ H, ‖((ψ t i g : (Qp p)ˣ) : Qp p) - 1‖ ≤ ε)
    (a bb : ℕ → Qp p) (hbb : ∀ i ≤ m, bb i ≠ 0) (hba : ∀ i ≤ m, bb i ^ f = a i)
    (as : ℕ → ℕ → Qp p) (has : ∀ i ≤ m, Tendsto (fun t => as t i) atTop (𝓝 (bb i)))
    (x : ℕ → ∀ i : ℕ, (Fin i → Fin n) → TT p) (hx0 : ∀ t, ∀ i ≤ m, x t i ≠ 0)
    (hx1 : ∀ t, ∀ i ≤ m, ∀ g ∈ H,
      (charTwistedTensorPower i (ψ t i) (ρs t) g).map (algebraMap (Qp p) (TT p)) *ᵥ (fun s => galoisActionTensor g (x t i s)) = x t i)
    (hx2 : ∀ t, ∀ i ≤ m, ∀ s, frobeniusTensor (x t i s) = algebraMap _ _ (as t i) * x t i s)
    (hx3 : ∀ t, ∀ i ≤ m, ∀ s, (tT p).val ^ bd * x t i s ∈ F0 p) (hx4 : ∀ t, IsPartialFlag m (x t)) :
    HasWeilDeligneFlag H f ρ m a := by
  obtain ⟨y, hy0, hy1, hy2, -, hy4⟩ := hPT H (Fin (m + 1)) (fun i => Fin i → Fin n)
    (fun i g => tpw i (ρ g).val) (fun t i => charTwistedTensorPower i (ψ t i) (ρs t)) (fun i => bb i) (fun t i => as t i) bd
    (PartialFlagPolynomials.partialFlagPolys n m) (fun t i => x t i) hH
    (fun i g hg g' hg' => by simp only [hρ.2.1 g hg g' hg', Units.val_mul, MatrixTensorPowerDerivation.tensorPower_mul₄])
    (fun i => tensorPower_cont hρ.2.2 i)
    (fun i g hg s u => norm_tensorPower_le_one i (ψ 0 0) ρ g (fun s u => hρi g hg s u) s u)
    (fun i => hbb i (Fin.is_le i))
    (fun t i g hg g' hg' => twistedTensorPower_mul (hψ t i (Fin.is_le i)) (hρs t).1.2.1 i hg hg')
    (fun t i => twistedTensorPower_continuousOn (hψ t i (Fin.is_le i)) (hρs t).1.2.2 i)
    (fun ε hε => by
      filter_upwards [hconv (min ε (1 / 2)) (lt_min hε (by norm_num)),
        hψc (min ε (1 / 2)) (lt_min hε (by norm_num))] with t h1 h2
      intro i g hg s u
      exact (norm_twistedTensorPower_sub_le i (ψ t i) ρ (ρs t) g (le_min hε.le (by norm_num)) (min_lt_of_right_lt (by norm_num))
        (fun s u => hρi g hg s u) (fun s u => (hρs t).2 g hg s u) (h1 g hg) (h2 i (Fin.is_le i) g hg) s u).trans
        (min_le_left _ _))
    (fun i => has i (Fin.is_le i))
    (fun F hF => PartialFlagPolynomials.partialFlagPolys_hom F hF)
    (fun t i => hx0 t i (Fin.is_le i))
    (fun t i g hg => hx1 t i (Fin.is_le i) g hg)
    (fun t i s => hx2 t i (Fin.is_le i) s)
    (fun t i s => hx3 t i (Fin.is_le i) s)
    (fun t => (PartialFlagPolynomials.partialFlagPolys_iff (x t)).1 (hx4 t))
  let y' : ∀ i : ℕ, (Fin i → Fin n) → TT p := fun i => if h : i ≤ m then y ⟨i, by omega⟩ else 0
  have ye : ∀ i (h : i ≤ m), y' i = y ⟨i, by omega⟩ := fun i h => by simp only [y', dif_pos h]
  have hfl : IsPartialFlag m y' := by
    rw [PartialFlagPolynomials.partialFlagPolys_iff]
    intro F hF
    have e : (fun v : PartialFlagPolynomials.VrM n m => y' v.1 v.2) = fun v => y v.1 v.2 := by
      funext v
      rw [ye _ (Fin.is_le v.1)]
    rw [e]
    exact hy4 F hF
  exact PartialFlagConclusion.flag_final hFS hFA hLaw f m hmn a bb hbb hba y'
    (fun i hi => by rw [ye i hi]; exact hy0 ⟨i, by omega⟩)
    (fun i hi g hg => by rw [ye i hi]; exact hy1 ⟨i, by omega⟩ g hg)
    (fun i hi s => by rw [ye i hi]; exact hy2 ⟨i, by omega⟩ s) hfl

end
end PartialFlagLimit
end SemistableCompatibility
end
section

open scoped Matrix

namespace SemistableCompatibility
namespace MinorVectorFlag
open PadicHodge PadicHodge.Z PadicHodge.W Matrix MinorWedgeScaling PartialFlagRelations TwistedTensorPower
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def wedgePeriods (d : Matrix (Fin n) (Fin n) (TT p)) (v : TT p) (i : ℕ) : (Fin i → Fin n) → TT p :=
  if h : i ≤ n then fun s => v * mn d i h s else 0

theorem leadingMinors_one (i : ℕ) (h : i ≤ n) : mn (1 : Matrix (Fin n) (Fin n) (TT p)) i h = PartialFlagTensorPower.ewd n i := by
  funext I
  simp only [mn, PartialFlagTensorPower.ewd, dif_pos h]

theorem wedgePeriods_ne_zero (d : GL (Fin n) (TT p)) (v : (TT p)ˣ) (i : ℕ) (h : i ≤ n) : wedgePeriods d.val v.val i ≠ 0 := by
  intro h0
  apply leadingMinors_ne_zero d i h
  funext s
  have := congrFun h0 s
  simp only [wedgePeriods, dif_pos h, Pi.zero_apply] at this
  simpa using v.isUnit.mul_right_eq_zero.1 this

theorem wedgePeriods_galois_invariant (ρ : LRep p n) (ψ : Γ p → (Qp p)ˣ) (d : Matrix (Fin n) (Fin n) (TT p)) (v : TT p) (g : Γ p)
    (hd : acT galoisActionTensor ρ g d = d) (hv : galoisActionTensor g v = algebraMap _ _ ((ψ g : (Qp p)ˣ) : Qp p) * v) (i : ℕ) :
    (charTwistedTensorPower i ψ ρ g).map (algebraMap (Qp p) (TT p)) *ᵥ (fun s => galoisActionTensor g (wedgePeriods d v i s)) = wedgePeriods d v i := by
  by_cases h : i ≤ n
  · have e1 : (charTwistedTensorPower i ψ ρ g).map (algebraMap (Qp p) (TT p)) =
        algebraMap (Qp p) (TT p) (((ψ g)⁻¹ : (Qp p)ˣ) : Qp p) • tpw i ((ρ g).val.map (algebraMap (Qp p) (TT p))) := by
      ext I J
      simp only [charTwistedTensorPower, tpw, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_prod]
    have e2 : (fun s => galoisActionTensor g (wedgePeriods d v i s)) =
        (algebraMap (Qp p) (TT p) ((ψ g : (Qp p)ˣ) : Qp p) * v) • mn (d.map (galoisActionTensor g)) i h := by
      funext s
      simp only [wedgePeriods, dif_pos h, map_mul, hv, Pi.smul_apply, smul_eq_mul]
      rw [show d.map (galoisActionTensor g) = d.map ((galoisActionTensor g : TT p →ₐ[Qp p] TT p) : TT p →+* TT p) from rfl, leadingMinors_map]
      rfl
    rw [e1, e2, Matrix.smul_mulVec, Matrix.mulVec_smul, ← leadingMinors_mul,
      show (ρ g).val.map (algebraMap (Qp p) (TT p)) * d.map (galoisActionTensor g) = d from hd, smul_smul, ← mul_assoc,
      ← map_mul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ (Units.ne_zero _), map_one, one_mul]
    funext s
    simp [wedgePeriods, dif_pos h]
  · simp only [wedgePeriods, dif_neg h, Pi.zero_apply, map_zero]
    exact mulVec_zero _

theorem frobeniusTensor_wedgePeriods (d : Matrix (Fin n) (Fin n) (TT p)) (β : Fin n → Qp p)
    (hd : d.map frobeniusTensor = d * diagonal (fun l => algebraMap _ _ (β l))) (v : TT p) (c : Qp p)
    (hv : frobeniusTensor v = algebraMap _ _ c * v) (i : ℕ) (s : Fin i → Fin n) :
    frobeniusTensor (wedgePeriods d v i s) = algebraMap _ _ (c * ∏ k : Fin i, if h : (k : ℕ) < n then β ⟨k, h⟩ else 1) * wedgePeriods d v i s := by
  by_cases h : i ≤ n
  · simp only [wedgePeriods, dif_pos h, map_mul, hv]
    have e := congrFun (leadingMinors_map ((frobeniusTensor (p := p) : TT p →ₐ[Qp p] TT p) : TT p →+* TT p) d i h) s
    rw [show d.map ((frobeniusTensor (p := p) : TT p →ₐ[Qp p] TT p) : TT p →+* TT p) = d.map frobeniusTensor from rfl, hd,
      leadingMinors_mul_diagonal] at e
    simp only [RingHom.coe_coe] at e
    rw [← e, map_prod]
    have e3 : ∀ k : Fin i, algebraMap (Qp p) (TT p) (if h : (k : ℕ) < n then β ⟨k, h⟩ else 1) =
        algebraMap (Qp p) (TT p) (β (Fin.castLE h k)) := fun k => by
      rw [dif_pos (by omega)]
      rfl
    simp only [e3]
    ring
  · simp [wedgePeriods, dif_neg h]

theorem isPartialFlag_wedgePeriods {m : ℕ} (hmn : m ≤ n) (d : GL (Fin n) (TT p)) (v : ℕ → TT p) :
    IsPartialFlag m (fun i => wedgePeriods d.val (v i) i) := by
  have h1 := PartialFlagTensorPower.isPartialFlag_smul v (PartialFlagTensorPower.isPartialFlag_tensorPower PartialFlagArgument.two_TT d.val d⁻¹.val
    (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) (PartialFlagTensorPower.isPartialFlag_ewd (F := TT p) (n := n) (m := m)))
  refine PartialFlagArgument.isPartialFlag_congr (fun i hi => ?_) h1
  funext s
  simp only [wedgePeriods, dif_pos (show i ≤ n by omega), Pi.smul_apply, smul_eq_mul]
  rw [← leadingMinors_one i (by omega), ← leadingMinors_mul, Matrix.mul_one]

end
end MinorVectorFlag
end SemistableCompatibility
end
