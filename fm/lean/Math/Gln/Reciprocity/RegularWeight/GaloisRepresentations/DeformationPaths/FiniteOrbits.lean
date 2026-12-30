import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.IntegralPoints
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.DiagonalBlocks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.FamiliesAwayFromEll
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace GenericAtPFamily
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

def KerLe : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (Rp B : CompleteNoetherianLocalAlgebra E) (J : Ideal Rp.R)
  (φ : Rp.R →ₐ[OE E] B.R) (_b : OPt B), FiniteDimensional ℚ_[l] E → IsDomain B.R →
  (∀ z : Pt B, z.comp φ ∈ V Rp J) → J ≤ RingHom.ker φ
def PtEq : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L' : Fld) (E : Cf l) (a₀ : G → OE E)
  (r₀ : G → BlockMatrix₃ m (OE E)) (ι : Type) (D : ι → Subgroup G) (Rp : CompleteNoetherianLocalAlgebra E) (ρ : ι → G → BlockMatrix₃ m Rp.R)
  (y y' : OPt Rp), FiniteDimensional ℚ_[l] E → IsLoc pol L' a₀ r₀ D Rp ρ →
  (∀ i, ∀ g ∈ D i, (ρ i g).map y = (ρ i g).map y') → y = y'
def LargeAll : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld), Fd k →
  ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ P : Ideal Zb, Large E k P
def LocalIdealTangentBound : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L' : Fld) (r' : G → BlockMatrix₃ m (Ql l))
  (R' S' : Rep m (Ol l)) (C : LocalRepCondition l m) (E : Cf l) (ι : Type) [Fintype ι] (P : ι → Ideal Zb)
  (a₀ : G → OE E) (r'₀ : G → BlockMatrix₃ m (OE E)) (Rp : CompleteNoetherianLocalAlgebra E) (ρ : ι → G → BlockMatrix₃ m Rp.R) (y₀ : OPt Rp)
  (t t' : ι → ℕ), FiniteDimensional ℚ_[l] E → Fd L' → 0 < m →
  (∀ g ∈ Gal L', (r' g).toBlocks₁₁ = (gen R' g).val ∧ (r' g).toBlocks₂₂ = (gen S' g).val) →
  (∀ i, (P i).IsMaximal ∧ (l : Zb) ∈ P i ∧ AutomorphyLiftingStatement.loc (kp L') (P i) ≤ Gal L' ∧ Large E L' (P i) ∧
    ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), ∀ s u, ‖(r' g - 1) s u‖ < 1) →
  AgreesOn₂ (Gal (kp L')) r'₀ r' → IsLoc pol L' a₀ r'₀ (fun i => AutomorphyLiftingStatement.loc L' (P i)) Rp ρ →
  (∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (ρ i g).map y₀ = r'₀ g) →
  C.Inv → C.Cut → (∀ i, C.TanAt L' (P i) R' (t i)) → (¬ pol → ∀ i, C.TanAt L' (P i) S' (t' i)) →
  ∃ J : Ideal Rp.R, (∀ y : Pt Rp, y ∈ V Rp J ↔
      ∀ i, (if pol then C.up else C.up2) L' (P i) fun g => (ρ i g).map y) ∧
    TanLe J (Nat.card (Omg m pol) * Fintype.card ι + ∑ i, (t i + if pol then 0 else t' i)) y₀
def OrbitBlockFamilies : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L : Fld) (a : G → Ql l)
  (r r' : G → BlockMatrix₃ m (Ql l)) (R R' S S' : Rep m (Ol l)) (C : LocalRepCondition l m),
  Fd L → 0 < m → IsBlockInducedHom pol L (Gal (kp L)) a r → IsBlockInducedHom pol L (Gal (kp L)) a r' → Ext L r R → Ext L r' R' →
  (∀ g ∈ Gal L, (r g).toBlocks₂₂ = (gen S g).val ∧ (r' g).toBlocks₂₂ = (gen S' g).val) →
  IsRep (Gal L) R → IsRep (Gal L) R' → IsRep (Gal L) S → IsRep (Gal L) S' →
  (∀ g ∈ Gal L, red R g = red R' g ∧ red S g = red S' g) → C.Inv → C.Tr →
  (∀ (W : Type) [Fintype W] (P : W → Ideal Zb) (β : W → Bool),
    (∀ w, (P w).IsMaximal ∧ (l : Zb) ∈ P w ∧ (pol → β w = true)) →
    C.Fam P (fun w => if β w then R' else S') fun w => if β w then R else S) →
  ∀ (c : ℕ) (N₀ : Fld), FiniteDimensional ℚ N₀ → ∃ N : Fld, FiniteDimensional ℚ N ∧ Gal N ≤ Gal N₀ ∧
    (∀ g ∈ Gal L ⊓ Gal N, ∀ s u, ‖(r' g - 1) s u‖ < 1) ∧
    ∀ L' : Fld, FieldTower₃ L L' → Fd L' → ∀ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ →
    ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧ E₀ ≤ E₁ ∧ ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E →
    ∀ (ι : Type) [Fintype ι] (P : ι → Ideal Zb) (a₀ : G → OE E) (r₀ r'₀ : G → BlockMatrix₃ m (OE E)),
      (∀ i, (P i).IsMaximal ∧ (l : Zb) ∈ P i ∧ AutomorphyLiftingStatement.loc (kp L') (P i) ≤ Gal L' ⊓ Gal N) →
      (∀ g ∈ Gal (kp L'), (a₀ g : Ql l) = a g) → AgreesOn₂ (Gal (kp L')) r₀ r → AgreesOn₂ (Gal (kp L')) r'₀ r' →
      ∃ (B : CompleteNoetherianLocalAlgebra E) (b b' : OPt B) (σ : ι → G → BlockMatrix₃ m B.R), IsDomain B.R ∧ ∀ i,
        IsContinuousLift pol L' a₀ r'₀ (AutomorphyLiftingStatement.loc L' (P i)) B (σ i) ∧
        (∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (σ i g).map b = r'₀ g ∧ (σ i g).map b' = r₀ g) ∧
        (∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), ∀ s u, (σ i g - 1) s u ∈ Ideal.span {(l : B.R) ^ c}) ∧
        ∀ z : Pt B, (if pol then C.up else C.up2) L' (P i) fun g => (σ i g).map z

theorem le_of_tower₁₀ {K K' : Fld} (h : FieldTower₃ K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ s ih => obtain ⟨d, s⟩ := s; exact ih.trans s.2.2.2.1

theorem gal_anti {K K' : Fld} (h : K ≤ K') : Gal K' ≤ Gal K := IntermediateField.fixingSubgroup_antitone h

theorem cC_congr (C : LocalRepCondition l m) (pol : Prop) {k : Fld} {P : Ideal Zb} {σ σ' : G → BlockMatrix₃ m (Ql l)}
    (h : ∀ g ∈ AutomorphyLiftingStatement.loc k P, σ g = σ' g) :
    (if pol then C.up else C.up2) k P σ → (if pol then C.up else C.up2) k P σ' := by
  have key : C.up k P σ → C.up k P σ' := fun ⟨ρ, hρ, hC⟩ => ⟨ρ, fun g hg => (hρ g hg).trans (by rw [h g hg]), hC⟩
  split_ifs
  · exact key
  · rintro ⟨h1, ρ, hρ, hC⟩
    exact ⟨key h1, ρ, fun g hg => (hρ g hg).trans (by rw [h g hg]), hC⟩

theorem atPGen_of (hK : KerLe) (hPt : PtEq) (hLA : LargeAll) (hLo : LocalIdealTangentBound) (hF : OrbitBlockFamilies) : FramedDeformation.T.AtPGen := by
  intro l _ m pol L a r r' R R' S S' C t t' tp hL hm hg hg' hE hE' hB hR hR' hS hS' hred hInv hTr hCut hFam
    hTan hSum
  obtain ⟨NT, fNT, hNT⟩ := hTan
  intro c
  obtain ⟨N, fN, hNN, hres, hF'⟩ := hF l m pol L a r r' R R' S S' C hL hm hg hg' hE hE' hB hR hR' hS hS' hred
    hInv hTr hFam c NT fNT
  refine ⟨N, fN, fun L' hT hFd => ?_⟩
  obtain ⟨E₀, fE₀, hE₀⟩ := hLA l L' hFd
  obtain ⟨E₁, fE₁, hle, hE1⟩ := hF' L' hT hFd E₀ fE₀
  refine ⟨E₁, fE₁, fun E hE1E fE ι _ P a₀ r₀ r'₀ Rp ρ y₀ y₁ hP hd hcov ha hr hr' hloc hy => ?_⟩
  obtain ⟨B, b, b', σ, hdom, hσ⟩ := hE1 E hE1E fE ι P a₀ r₀ r'₀ hP ha hr hr'
  have hLL : Gal L' ≤ Gal L := gal_anti (le_of_tower₁₀ hT)
  have hkp : Gal L' ≤ Gal (kp L') := gal_anti inf_le_left
  have hlocN : ∀ i, AutomorphyLiftingStatement.loc L' (P i) ≤ Gal N := fun i g hg =>
    ((hP i).2.2 ⟨hg.1, hkp hg.2⟩).2
  have hlocL : ∀ i, AutomorphyLiftingStatement.loc L' (P i) ≤ Gal L := fun i g hg => hLL hg.2
  obtain ⟨J, hJ, hTJ⟩ := hLo l m pol L' r' R' S' C E ι P a₀ r'₀ Rp ρ y₀ (fun i => t L' (P i))
    (fun i => t' L' (P i)) fE hFd hm (fun g hg => ⟨hE' g (hLL hg), (hB g (hLL hg)).2⟩)
    (fun i => ⟨(hP i).1, (hP i).2.1, le_trans (hP i).2.2 inf_le_left,
      fun j hj x hx => hE1E (hle (hE₀ (P i) j hj x hx)), fun g hg => hres g ⟨hlocL i hg, hlocN i hg⟩⟩)
    hr' hloc (fun i g hg => (hy i g hg).1) hInv hCut
    (fun i => (hNT L' (P i) hT hFd (hP i).1 (hP i).2.1 (fun g hg => hNN (hlocN i hg))).1)
    (fun hp i => (hNT L' (P i) hT hFd (hP i).1 (hP i).2.1 (fun g hg => hNN (hlocN i hg))).2 hp)
  have hsum := hSum L' hT hFd ι P (fun i => ⟨(hP i).1, (hP i).2.1, le_trans (hP i).2.2 inf_le_left⟩) hd hcov
  obtain ⟨φ, hφ, -⟩ := hloc.2 B σ fun i => (hσ i).1
  have hmap : ∀ (z : B.R →ₐ[OE E] Ql l) i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (ρ i g).map (z.comp φ) = (σ i g).map z :=
    fun z i g hg => by rw [← hφ i g hg, Matrix.map_map]; rfl
  refine ⟨J, hJ, le_trans hTJ (Nat.add_le_add_left hsum _), B, φ, b, b', hdom,
    hK l E Rp B J φ b fE hdom fun z => (hJ _).2 fun i => cC_congr C pol (fun g hg => (hmap z i g hg).symm)
      ((hσ i).2.2.2 z), fun i g hg s u => by rw [hφ i g hg]; exact (hσ i).2.2.1 g hg s u, ?_, ?_⟩
  · refine hPt l m pol L' E a₀ r'₀ ι _ Rp ρ _ _ fE hloc fun i g hg => ?_
    rw [(hy i g hg).1, ← ((hσ i).2.1 g hg).1, ← hφ i g hg, Matrix.map_map]; rfl
  · refine hPt l m pol L' E a₀ r'₀ ι _ Rp ρ _ _ fE hloc fun i g hg => ?_
    rw [(hy i g hg).2, ← ((hσ i).2.1 g hg).2, ← hφ i g hg, Matrix.map_map]; rfl

end GenericAtPFamily
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace KernelBoundLargeness

theorem kerLe : GenericAtPFamily.KerLe := by
  intro l _ E Rp B J φ b fE hdom hz h hh
  haveI := hdom
  by_contra hne
  have hl : (l : B.R) ∉ (⊥ : Ideal B.R) := by
    intro h0
    have h1 := congrArg b (Ideal.mem_bot.1 h0)
    rw [map_natCast, map_zero] at h1
    have h2 := congrArg (fun o : OE E => (o : Ql l)) h1
    simp only [Subring.coe_natCast, ZeroMemClass.coe_zero, Nat.cast_eq_zero] at h2
    exact (Fact.out : l.Prime).ne_zero h2
  obtain ⟨x, -, hx⟩ := (LocalLiftingRing.dens l E B fE).1 ⊥ Ideal.isPrime_bot hl (φ h) (by simpa using hne)
  exact hx (hz x hh)

theorem largeAll : GenericAtPFamily.LargeAll := by
  intro l _ k hk
  have : FiniteDimensional ℚ k := hk.1.fd
  let b := Module.finBasis ℚ k
  let S : Set (Ql l) := ⋃ i, (((minpoly ℚ ((b i : k) : Qb)).aroots (Ql l)).toFinset : Set (Ql l))
  have hSf : S.Finite := Set.finite_iUnion fun i => Finset.finite_toSet _
  have hint : ∀ i, IsIntegral ℚ ((b i : k) : Qb) := fun i => Algebra.IsIntegral.isIntegral _
  have hSi : ∀ x ∈ S, IsIntegral ℚ_[l] x := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    have hr := (Polynomial.mem_aroots.1 (Multiset.mem_toFinset.1 hi)).2
    have hxi : IsIntegral ℚ x := ⟨minpoly ℚ _, minpoly.monic (hint i), by rwa [Polynomial.aeval_def] at hr⟩
    exact hxi.tower_top
  have : Finite S := hSf.to_subtype
  refine ⟨IntermediateField.adjoin ℚ_[l] S, IntermediateField.finiteDimensional_adjoin hSi,
    fun P j _ a ha => ?_⟩
  have hjb : ∀ i, j ((b i : k) : Qb) ∈ S := by
    intro i
    refine Set.mem_iUnion.2 ⟨i, Multiset.mem_toFinset.2 (Polynomial.mem_aroots.2 ⟨minpoly.ne_zero (hint i), ?_⟩)⟩
    have := Polynomial.aeval_algHom_apply j.toRatAlgHom ((b i : k) : Qb) (minpoly ℚ ((b i : k) : Qb))
    rw [minpoly.aeval, map_zero] at this
    exact this
  have hx := congrArg (fun y : k => (y : Qb)) (b.sum_repr ⟨a, ha⟩)
  simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at hx
  rw [← hx, map_sum]
  refine IntermediateField.sum_mem _ fun i _ => ?_
  rw [map_rat_smul, Rat.smul_def]
  exact mul_mem (SubfieldClass.ratCast_mem _ _) (IntermediateField.subset_adjoin _ _ (hjb i))

end KernelBoundLargeness
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace LiftPushforwardPoints

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem map_blk {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : BlockMatrix₃ m A) :
    (M.map f).toBlocks₁₂ = M.toBlocks₁₂.map f ∧ (M.map f).toBlocks₂₁ = M.toBlocks₂₁.map f ∧
    (M.map f).toBlocks₁₁ = M.toBlocks₁₁.map f ∧ (M.map f).toBlocks₂₂ = M.toBlocks₂₂.map f :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem splitSymmetricForm_map₂ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    (SplitSymmetricForm m A).map f = SplitSymmetricForm m B := by
  unfold SplitSymmetricForm; rw [Matrix.fromBlocks_map]; simp

theorem max_pow_map {R A : CompleteNoetherianLocalAlgebra E} (f : R.R →ₐ[OE E] A.R) (K : ℕ) {r : R.R}
    (hr : r ∈ maximalIdeal R.R ^ K) : f r ∈ maximalIdeal A.R ^ K := by
  have h1 : (maximalIdeal R.R).map (f : R.R →+* A.R) ≤ maximalIdeal A.R :=
    Ideal.map_le_iff_le_comap.2 fun x hx => LocalLiftingRing.A.map_max f hx
  have h2 := Ideal.mem_map_of_mem (f : R.R →+* A.R) hr
  rw [Ideal.map_pow] at h2
  exact Ideal.pow_right_mono h1 K h2

theorem lift_map_algHom {pol : Prop} {L' : Fld} {a₀ : G → OE E} {r₀ : G → BlockMatrix₃ m (OE E)} {H : Subgroup G}
    {R A : CompleteNoetherianLocalAlgebra E} {ρ : G → BlockMatrix₃ m R.R} (h : IsContinuousLift pol L' a₀ r₀ H R ρ) (f : R.R →ₐ[OE E] A.R) :
    IsContinuousLift pol L' a₀ r₀ H A fun g => (ρ g).map f := by
  have hf : ∀ M : BlockMatrix₃ m R.R, M.map f = (f : R.R →+* A.R).mapMatrix M := fun _ => rfl
  refine ⟨⟨fun a ha b hb => ?_, ?_, fun g hg hL => ?_, fun g hg hL => ?_, fun hp g hg => ?_⟩,
    fun K => ?_, fun g hg i j => ?_⟩
  · simp only [hf, h.gh.hom a ha b hb, map_mul]
  · simp only [hf, h.gh.one, map_one]
  · obtain ⟨h1, h2⟩ := h.gh.ev g hg hL
    refine ⟨?_, ?_⟩ <;> ext i j
    · have e := congrFun (congrFun h1 i) j
      simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.map_apply, Matrix.zero_apply] at e ⊢
      rw [e, map_zero]
    · have e := congrFun (congrFun h2 i) j
      simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.map_apply, Matrix.zero_apply] at e ⊢
      rw [e, map_zero]
  · obtain ⟨h1, h2⟩ := h.gh.od g hg hL
    refine ⟨?_, ?_⟩ <;> ext i j
    · have e := congrFun (congrFun h1 i) j
      simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.map_apply, Matrix.zero_apply] at e ⊢
      rw [e, map_zero]
    · have e := congrFun (congrFun h2 i) j
      simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.map_apply, Matrix.zero_apply] at e ⊢
      rw [e, map_zero]
  · have e := congrArg (f : R.R →+* A.R).mapMatrix (h.gh.orth hp g hg)
    rw [map_mul, map_mul] at e
    simp only [RingHom.mapMatrix_apply] at e
    rw [Matrix.transpose_map, splitSymmetricForm_map₂] at e
    refine e.trans ?_
    rw [← splitSymmetricForm_map₂ (f : R.R →+* A.R)]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, RingHom.coe_coe, map_mul, AlgHom.commutes]
  · obtain ⟨N, fN, hN⟩ := h.cont K
    refine ⟨N, fN, fun g hg hgN i j => ?_⟩
    have := max_pow_map f K (hN g hg hgN i j)
    convert this using 1
    simp [Matrix.sub_apply, Matrix.one_apply]
  · have := LocalLiftingRing.A.map_max f (h.red g hg i j)
    convert this using 1
    simp

theorem ptEq : GenericAtPFamily.PtEq := by
  intro l _ m pol L' E a₀ r₀ ι D Rp ρ y y' fE hloc heq
  obtain ⟨f, -, hu⟩ := hloc.2 (LocalLiftingRing.integersCompleteLocal E fE) (fun v g => (ρ v g).map y)
    fun v => lift_map_algHom (hloc.1 v) (A := LocalLiftingRing.integersCompleteLocal E fE) y
  exact (hu y fun v g hg => rfl).trans (hu y' fun v g hg => (heq v g hg).symm).symm

end

end LiftPushforwardPoints
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace VanishingLocusPoints
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l}

theorem push_comp {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (y : B →+* Ql l) (ρ : Rep m A)
    (g : G) : push (y.comp f) ρ g = push y (push f ρ) g := by
  apply Units.ext; ext i j; simp [push]

theorem mem_V_iSup {Q : Type} {A : CompleteNoetherianLocalAlgebra E} (Bq : Q → CompleteNoetherianLocalAlgebra E) (f : ∀ q, (Bq q).R →ₐ[OE E] A.R)
    (K : ∀ q, Ideal (Bq q).R) (y : Pt A) :
    y ∈ V A (⨆ q, (K q).map (f q)) ↔ ∀ q, y.comp (f q) ∈ V (Bq q) (K q) := by
  show (⨆ q, (K q).map (f q)) ≤ RingHom.ker y ↔ ∀ q, K q ≤ RingHom.ker (y.comp (f q))
  rw [iSup_le_iff]
  exact forall_congr' fun q => Ideal.map_le_iff_le_comap.trans ⟨fun h a ha => h ha, fun h a ha => h ha⟩

theorem le_van (A : CompleteNoetherianLocalAlgebra E) (I : Ideal A.R) : I ≤ van A (V A I) :=
  le_iInf₂ fun _ hx => hx

theorem V_van (A : CompleteNoetherianLocalAlgebra E) (I : Ideal A.R) (x : Pt A) : x ∈ V A (van A (V A I)) ↔ x ∈ V A I :=
  ⟨fun h => le_trans (le_van A I) h, fun h => show van A (V A I) ≤ RingHom.ker x from iInf₂_le x h⟩

theorem pt_iff (C : LocalRepCondition l m) (hInv : C.Inv) {k : Fld} {P : Ideal Zb} {R : CompleteNoetherianLocalAlgebra E} {ρu : Rep m R.R}
    (hS : PerfectRingCohomology.UniversalLiftingRingData k P E (fun _ => 1) R ρu) {I : Ideal R.R}
    (hI : ∀ (x : Pt R) σ, IsPt (loc k P) ρu (x : R.R →+* Ql l) σ → (x ∈ V R I ↔ C k P σ))
    (x : Pt R) (M : G → Matrix (Fin m) (Fin m) (Ql l))
    (hM : ∀ g ∈ loc k P, (push (x : R.R →+* Ql l) ρu g).val = M g) :
    x ∈ V R I ↔ ∃ ρ' : Rep m (Ol l), (∀ g ∈ loc k P, (gen ρ' g).val = M g) ∧ C k P ρ' := by
  obtain ⟨σ, hσ⟩ := ((ptInt l E R x hS.fd).2.2 m (loc k P) _ ρu hS.univ.1).1
  rw [hI x σ hσ]
  have hg : ∀ g ∈ loc k P, (gen σ g).val = M g := fun g hg => by rw [← hσ g hg, hM g hg]
  refine ⟨fun h => ⟨σ, hg, h⟩, ?_⟩
  rintro ⟨ρ', h1, h2⟩
  refine hInv k P ρ' σ ⟨1, fun g hgl => ?_⟩ h2
  rw [one_mul, inv_one, mul_one]
  exact Units.ext (by rw [hg g hgl, h1 g hgl])

end VanishingLocusPoints
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation.DiagonalBlockLift FramedDeformation.VanishingLocusPoints FramedDeformation.DerivationDeterminedByBlocks FramedDeformation.TangentSpaceBlockBound

noncomputable section
namespace FramedDeformation
namespace GenericAtPLocalStep

theorem localIdealTangentBound_of_det (hDet : FramedDeformation.TangentBoundStatements₂.Det) : FramedDeformation.GenericAtPFamily.LocalIdealTangentBound := by
  intro l _ m pol L' r' R' S' C E ι _ P a₀ r'₀ Rp ρ y₀ t t' fE hFd _ hr' hP hagr hloc hy₀ hInv hCut hTan hTan'
  have fdL : FiniteDimensional ℚ L' := hFd.1.fd
  have hHL : ∀ i, AutomorphyLiftingStatement.loc L' (P i) ≤ Gal L' := fun i => inf_le_right
  have hkp : Gal L' ≤ Gal (kp L') := fun g hg =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x ((show kp L' ≤ L' from inf_le_left) hx)
  have hr0 : ∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), ∀ s u, ‖(((r'₀ g - 1) s u : OE E) : Ql l)‖ < 1 := by
    intro i g hg s u
    have h := (hP i).2.2.2.2 g hg s u
    rw [← hagr g (hkp (hHL i hg))] at h
    convert h using 2
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply]
    split_ifs <;> simp
  have hlift : ∀ p : ι × Bool, IsLift E (AutomorphyLiftingStatement.loc L' (P p.1)) (fun _ => 1) (maximalIdeal Rp.R)
      (bu p.2 (ρ p.1) (AutomorphyLiftingStatement.loc L' (P p.1))) := fun p => isLift_diagBlockUnit (hloc.1 p.1) (hHL p.1) (hr0 p.1) p.2
  choose Ru ρu hU using fun p : ι × Bool =>
    univ_exists l m E L' (P p.1) (fun _ => 1) fE fdL (hP p.1).1 (over_one E _)
  choose f hf using fun p => ((hU p).2 Rp _ (hlift p)).exists
  have hS : ∀ p, PerfectRingCohomology.UniversalLiftingRingData L' (P p.1) E (fun _ => 1) (Ru p) (ρu p) := fun p =>
    ⟨⟨fdL, (hP p.1).1, (hP p.1).2.1⟩, fE, (hP p.1).2.2.2.1, hU p⟩
  choose I hI using fun p => hCut L' (P p.1) E (Ru p) (ρu p) (hS p)
  have hpush : ∀ p (y : Pt Rp), ∀ g ∈ AutomorphyLiftingStatement.loc L' (P p.1),
      (push ((y.comp (f p) : (Ru p).R →ₐ[OE E] Ql l) : (Ru p).R →+* Ql l) (ρu p) g).val =
        bk p.2 ((ρ p.1 g).map y) := by
    intro p y g hg
    rw [AlgHom.comp_toRingHom, push_comp]
    show ((push (f p : (Ru p).R →+* Rp.R) (ρu p) g).val).map y = _
    rw [hf p g hg]
    rw [bu_val_eq_bk (hloc.1 p.1).gh (hHL p.1) p.2 hg]
    exact (diagBlock_map (y : Rp.R →+* Ql l) p.2 (ρ p.1 g)).symm
  have hpt : ∀ p (y : Pt Rp), y.comp (f p) ∈ V _ (I p) ↔ ∃ ρ' : Rep m (Ol l),
      (∀ g ∈ AutomorphyLiftingStatement.loc L' (P p.1), (gen ρ' g).val = bk p.2 ((ρ p.1 g).map y)) ∧ C L' (P p.1) ρ' :=
    fun p y => pt_iff C hInv (hS p) (hI p) _ _ (hpush p y)
  refine ⟨⨆ q : {p : ι × Bool // pol → p.2 = true}, (van (Ru q.1) (V (Ru q.1) (I q.1))).map (f q.1),
    fun y => ?_, ?_⟩
  · rw [mem_V_iSup]
    simp only [V_van]
    by_cases hp : pol
    · rw [if_pos hp]
      constructor
      · intro h i; exact (hpt (i, true) y).1 (h ⟨(i, true), fun _ => rfl⟩)
      · rintro h ⟨⟨i, b⟩, hb⟩
        obtain rfl := hb hp
        exact (hpt (i, true) y).2 (h i)
    · rw [if_neg hp]
      constructor
      · intro h i
        exact ⟨(hpt (i, true) y).1 (h ⟨(i, true), fun x => absurd x hp⟩),
          (hpt (i, false) y).1 (h ⟨(i, false), fun x => absurd x hp⟩)⟩
      · rintro h ⟨⟨i, b⟩, hb⟩
        cases b
        · exact (hpt (i, false) y).2 (h i).2
        · exact (hpt (i, true) y).2 (h i).1
  · have hle : ∀ q : {p : ι × Bool // pol → p.2 = true}, (van (Ru q.1) (V (Ru q.1) (I q.1))).map (f q.1) ≤
        ⨆ q : {p : ι × Bool // pol → p.2 = true}, (van (Ru q.1) (V (Ru q.1) (I q.1))).map (f q.1) :=
      fun q => le_iSup (fun q : {p : ι × Bool // pol → p.2 = true} => (van (Ru q.1) (V (Ru q.1) (I q.1))).map (f q.1)) q
    have : ∀ q : {p : ι × Bool // pol → p.2 = true}, Module.Finite (Ql l)
        (Tan (Ru q.1) (van (Ru q.1) (V (Ru q.1) (I q.1))) (y₀.pt.comp (f q.1))) := fun q => tan_fin _ _ _ fE
    let Φ : Tan Rp (⨆ q : {p : ι × Bool // pol → p.2 = true}, (van (Ru q.1) (V (Ru q.1) (I q.1))).map (f q.1))
        y₀.pt →ₗ[Ql l] ((q : {p : ι × Bool // pol → p.2 = true}) →
          Tan (Ru q.1) (van (Ru q.1) (V (Ru q.1) (I q.1))) (y₀.pt.comp (f q.1))) :=
      { toFun := fun D q => ⟨D.1.comp (f q.1).toLinearMap, tan_comp (f q.1) (hle q) y₀.pt D.2⟩
        map_add' := fun D D' => by funext q; apply Subtype.ext; exact LinearMap.add_comp _ _ _
        map_smul' := fun c D => by funext q; apply Subtype.ext; exact LinearMap.smul_comp _ _ _ }
    have hinj : Function.Injective Φ := by
      intro D₁ D₂ h
      apply Subtype.ext
      have hd : D₁.1 - D₂.1 = 0 := by
        refine det_app hDet fE hloc hHL y₀ (D₁.1 - D₂.1) (fun a b => ?_) fun v g hg b hb i j => ?_
        · simp only [LinearMap.sub_apply, D₁.2.1, D₂.2.1]; ring
        · have e := congrArg (fun F => (F ⟨(v, b), hb⟩).1 ((ρu (v, b) g).val i j)) h
          have e2 : bk b (ρ v g) i j = f (v, b) ((ρu (v, b) g).val i j) := by
            rw [← bu_val_eq_bk (hloc.1 v).gh (hHL v) b hg, ← hf (v, b) g hg]; rfl
          rw [e2, LinearMap.sub_apply, sub_eq_zero]; exact e
      exact sub_eq_zero.1 hd
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    rw [finrank_pi_tan] at h1
    refine le_trans h1 (le_trans (Finset.sum_le_sum fun q _ => ?_) (le_of_eq ((bound pol ι m t t').trans (by rw [Nat.card_eq_fintype_card]))))
    obtain ⟨⟨i, b⟩, hb⟩ := q
    have hy : ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (ρ i g).map y₀.pt = r' g := fun g hg => by
      rw [← hagr g (hkp (hHL i hg)), ← hy₀ i g hg, Matrix.map_map]; rfl
    have hIsPt : ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i),
        (push ((y₀.pt.comp (f (i, b)) : (Ru (i, b)).R →ₐ[OE E] Ql l) : (Ru (i, b)).R →+* Ql l) (ρu (i, b)) g).val =
          bk b (r' g) := fun g hg => by rw [hpush (i, b) y₀.pt g hg, hy g hg]
    cases b
    · show _ ≤ m ^ 2 + t' i
      exact hTan' (fun hp => Bool.false_ne_true (hb hp)) i E (Ru (i, false)) (ρu _) (I _) _ (hS (i, false)) (hI (i, false))
        fun g hg => Units.ext ((hIsPt g hg).trans (hr' g (hHL i hg)).2)
    · show _ ≤ m ^ 2 + t i
      exact hTan i E (Ru (i, true)) (ρu _) (I _) _ (hS (i, true)) (hI (i, true))
        fun g hg => Units.ext ((hIsPt g hg).trans (hr' g (hHL i hg)).1)

end GenericAtPLocalStep
end FramedDeformation
end
end
section

theorem FramedDeformation.GenericAtPFamily.localIdealTangentBound_holds : FramedDeformation.GenericAtPFamily.LocalIdealTangentBound := FramedDeformation.GenericAtPLocalStep.localIdealTangentBound_of_det FramedDeformation.TangentBoundStatements₂.det_holds

end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace OrbitCosetFiniteness

def OrbFin : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Fld), FiniteDimensional ℚ L →
  ∃ (n : ℕ) (Q : Fin n → Ideal Zb), (∀ w, (Q w).IsMaximal ∧ (l : Zb) ∈ Q w) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ w, ∃ γ ∈ Gal L, P = γ • Q w
def CosFin : Prop := ∀ K : Fld, FiniteDimensional ℚ K →
  ∃ (n : ℕ) (δ : Fin n → G), ∀ γ : G, ∃ j, ∃ h ∈ Gal K, γ = h * δ j
def ExistsConjugateField : Prop := ∀ (K : Fld) (γ : G), FiniteDimensional ℚ K →
  ∃ K' : Fld, FiniteDimensional ℚ K' ∧ ∀ g, g ∈ Gal K' ↔ γ * g * γ⁻¹ ∈ Gal K
def GalCl : Prop := ∀ N₁ N₂ : Fld, FiniteDimensional ℚ N₁ → FiniteDimensional ℚ N₂ →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ Gal N ≤ Gal N₁ ⊓ Gal N₂ ∧ ∀ γ g, g ∈ Gal N → γ * g * γ⁻¹ ∈ Gal N
def CongruentOneOnOpenSubgroup : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L : Fld) (a : G → Ql l)
  (r' : G → BlockMatrix₃ m (Ql l)) (R' S' : Rep m (Ol l)) (c : ℕ), Fd L → IsBlockInducedHom pol L (Gal (kp L)) a r' → Ext L r' R' →
  (∀ g ∈ Gal L, (r' g).toBlocks₂₂ = (gen S' g).val) → IsRep (Gal L) R' → IsRep (Gal L) S' → 0 < c →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal L ⊓ Gal N, ∀ s u,
    ‖(r' g - 1) s u‖ ≤ ‖(l : Ql l)‖ ^ c ∧ ‖(r' g - 1) s u‖ < 1
def ExistsCommonCoeffField : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (T : Type) [Fintype T] (v : T → Matrix (Fin m) (Fin m) (Ql l))
  (E₀ E₂ : Cf l), FiniteDimensional ℚ_[l] E₀ → FiniteDimensional ℚ_[l] E₂ →
  ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧ E₀ ≤ E₁ ∧ E₂ ≤ E₁ ∧ ∀ q i j, v q i j ∈ E₁

variable {l : ℕ} [Fact l.Prime] {m : ℕ}
def Blk (C : LocalRepCondition l m) (c : ℕ) {E : Cf l} (B : CompleteNoetherianLocalAlgebra E) (b b' : OPt B) (k : Fld) (P₀ : Ideal Zb)
    (s : Rep m B.R) (ρ' ρ : Rep m (Ol l)) : Prop :=
  IsHom (AutomorphyLiftingStatement.loc k P₀) s ∧ Cont (AutomorphyLiftingStatement.loc k P₀) (maximalIdeal B.R) s ∧
  (∀ g ∈ AutomorphyLiftingStatement.loc k P₀, ∀ a a', ((s g).val - 1) a a' ∈ Ideal.span {(l : B.R) ^ c}) ∧
  IsPt (AutomorphyLiftingStatement.loc k P₀) s (b.pt : B.R →+* Ql l) ρ' ∧ IsPt (AutomorphyLiftingStatement.loc k P₀) s (b'.pt : B.R →+* Ql l) ρ ∧
  ∀ (z : Pt B) σ, IsPt (AutomorphyLiftingStatement.loc k P₀) s (z : B.R →+* Ql l) σ → C k P₀ σ

def LocalFamilyAtConjugatePrime : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L L' k : Fld) (a : G → Ql l)
  (r r' : G → BlockMatrix₃ m (Ql l)) (R R' S S' : Rep m (Ol l)) (C : LocalRepCondition l m) (c c' : ℕ) (E : Cf l)
  (B B' : CompleteNoetherianLocalAlgebra E) (ι : B.R →ₐ[OE E] B'.R) (t : B'.R) (x : OE E) (b b' : OPt B) (bt bt' : OPt B')
  (sR sS : Rep m B.R) (P₀ P : Ideal Zb) (h δ : G) (a₀ : G → OE E) (r₀ r'₀ : G → BlockMatrix₃ m (OE E)),
  FiniteDimensional ℚ_[l] E → Fd L → Fd L' → L ≤ L' → FiniteDimensional ℚ k → 0 < m → c ≤ c' → 0 < c' →
  IsBlockInducedHom pol L (Gal (kp L)) a r → IsBlockInducedHom pol L (Gal (kp L)) a r' → Ext L r R → Ext L r' R' →
  (∀ g ∈ Gal L, (r g).toBlocks₂₂ = (gen S g).val ∧ (r' g).toBlocks₂₂ = (gen S' g).val) →
  IsRep (Gal L) R → IsRep (Gal L) R' → IsRep (Gal L) S → IsRep (Gal L) S' →
  (∀ g ∈ Gal L, red R g = red R' g ∧ red S g = red S' g) → C.Inv → C.Tr →
  (∀ ρ ∈ ({R, R', S, S'} : Set (Rep m (Ol l))), ∀ i j, (gen ρ δ).val i j ∈ E ∧ (gen ρ δ⁻¹).val i j ∈ E) →
  Unif x → IsDomain B.R → IsDomain B'.R → t ∈ maximalIdeal B'.R →
  bt.comp ι = b → bt t = 0 → bt'.comp ι = b' → bt' t = x →
  P.IsMaximal → (l : Zb) ∈ P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L' → h ∈ Gal L' → h * δ ∈ Gal L →
  P = (h * δ) • P₀ → (∀ g, g ∈ Gal k ↔ h * δ * g * (h * δ)⁻¹ ∈ Gal L') →
  (∀ g ∈ AutomorphyLiftingStatement.loc L' P, ∀ s u, ‖(r' g - 1) s u‖ ≤ ‖(l : Ql l)‖ ^ c' ∧ ‖(r' g - 1) s u‖ < 1) →
  (∀ g ∈ Gal (kp L'), (a₀ g : Ql l) = a g) → AgreesOn₂ (Gal (kp L')) r₀ r → AgreesOn₂ (Gal (kp L')) r'₀ r' →
  Blk C c' B b b' k P₀ sR R' R → (¬ pol → Blk C c' B b b' k P₀ sS S' S) →
  ∃ σ : G → BlockMatrix₃ m B'.R, IsContinuousLift pol L' a₀ r'₀ (AutomorphyLiftingStatement.loc L' P) B' σ ∧
    (∀ g ∈ AutomorphyLiftingStatement.loc L' P, (σ g).map bt = r'₀ g ∧ (σ g).map bt' = r₀ g) ∧
    (∀ g ∈ AutomorphyLiftingStatement.loc L' P, ∀ s u, (σ g - 1) s u ∈ Ideal.span {(l : B'.R) ^ c}) ∧
    ∀ z : Pt B', (if pol then C.up else C.up2) L' P fun g => (σ g).map z

theorem orbitBlockFamilies_of (hO : OrbFin) (hCo : CosFin) (hCj : ExistsConjugateField) (hG : GalCl) (hRe : CongruentOneOnOpenSubgroup) (hDe : ExistsCommonCoeffField)
    (hPS : ChainStatements.PowerSeriesCompleteLocalDomain) (hLC : LocalFamilyAtConjugatePrime) : GenericAtPFamily.OrbitBlockFamilies := by
  intro l _ m pol L a r r' R R' S S' C hL hm hg hg' hE hE' hB hR hR' hS hS' hred hInv hTr hFam c N₀ fN₀
  have fL : FiniteDimensional ℚ L := hL.1.fd
  obtain ⟨n, Q, hQ, hQall⟩ := hO l L fL
  obtain ⟨NF, fNF, hNF⟩ := hFam {x : Fin n × Bool // pol → x.2 = true} (fun w => Q w.1.1) (fun w => w.1.2)
    (fun w => ⟨(hQ w.1.1).1, (hQ w.1.1).2, w.2⟩) (max c 1)
  obtain ⟨NR, fNR, hNR⟩ := hRe l m pol L a r' R' S' (max c 1) hL hg' hE' (fun g hg => (hB g hg).2) hR' hS'
    (lt_max_of_lt_right one_pos)
  obtain ⟨N₁, fN₁, hN₁, -⟩ := hG N₀ NF fN₀ fNF
  obtain ⟨N, fN, hN, hNn⟩ := hG N₁ NR fN₁ fNR
  have hres : ∀ g ∈ Gal L ⊓ Gal N, ∀ s u, ‖(r' g - 1) s u‖ ≤ ‖(l : Ql l)‖ ^ max c 1 ∧ ‖(r' g - 1) s u‖ < 1 :=
    fun g hg => hNR g ⟨hg.1, (hN hg.2).2⟩
  refine ⟨N, fN, fun g hg => (hN₁ (hN hg).1).1, fun g hg s u => (hres g hg s u).2, ?_⟩
  intro L' hT hFd E₀ fE₀
  have fL' : FiniteDimensional ℚ L' := hFd.1.fd
  have hLL' : L ≤ L' := GenericAtPFamily.le_of_tower₁₀ hT
  obtain ⟨nc, δ, hδ⟩ := hCo L' fL'
  choose K fK hK using fun j => hCj L' (δ j) fL'
  obtain ⟨EF, fEF, hEF⟩ := hNF {x : {x : Fin n × Bool // pol → x.2 = true} × Fin nc //
      AutomorphyLiftingStatement.loc (K x.2) (Q x.1.1.1) ≤ Gal NF} (fun x => x.1.1) (fun x => K x.1.2) (fun x => ⟨fK _, x.2⟩)
  obtain ⟨E₁, fE₁, h01, hF1, hdef⟩ := hDe l m (Fin nc × Bool × Fin 4)
    (fun q => (gen (![R, R', S, S'] q.2.2) (if q.2.1 then δ q.1 else (δ q.1)⁻¹)).val) E₀ EF fE₀ fEF
  refine ⟨E₁, fE₁, h01, fun E hE1 fE ι _ P a₀ r₀ r'₀ hP ha hr hr' => ?_⟩
  obtain ⟨B, b, b', s, hdom, hs⟩ := hEF E (hF1.trans hE1) fE
  obtain ⟨x, hx⟩ := (LocalLiftingRing.oEx l E fE).2.1
  obtain ⟨B', ιB, t, hdom', ht, hpt⟩ := hPS l E B fE hdom
  obtain ⟨bt, hbt, hbt0⟩ := hpt b 0 (by simp)
  obtain ⟨bt', hbt', hbtx⟩ := hpt b' x hx.1
  have hLL : Gal L' ≤ Gal L := GenericAtPFamily.gal_anti hLL'
  have hkp : Gal L' ≤ Gal (kp L') := GenericAtPFamily.gal_anti inf_le_left
  have key : ∀ i, ∃ σ : G → BlockMatrix₃ m B'.R, IsContinuousLift pol L' a₀ r'₀ (AutomorphyLiftingStatement.loc L' (P i)) B' σ ∧
      (∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (σ g).map bt = r'₀ g ∧ (σ g).map bt' = r₀ g) ∧
      (∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), ∀ s u, (σ g - 1) s u ∈ Ideal.span {(l : B'.R) ^ c}) ∧
      ∀ z : Pt B', (if pol then C.up else C.up2) L' (P i) fun g => (σ g).map z := by
    intro i
    obtain ⟨w, γ, hγ, hPw⟩ := hQall (P i) (hP i).1 (hP i).2.1
    obtain ⟨j, h, hh, rfl⟩ := hδ γ
    have hKj : ∀ g, g ∈ Gal (K j) ↔ h * δ j * g * (h * δ j)⁻¹ ∈ Gal L' := by
      intro g
      rw [hK j g, show h * δ j * g * (h * δ j)⁻¹ = h * (δ j * g * (δ j)⁻¹) * h⁻¹ by group]
      constructor
      · intro hg; exact (Gal L').mul_mem ((Gal L').mul_mem hh hg) ((Gal L').inv_mem hh)
      · intro hg
        have := (Gal L').mul_mem ((Gal L').mul_mem ((Gal L').inv_mem hh) hg) hh
        simpa [mul_assoc] using this
    have hloc : AutomorphyLiftingStatement.loc (K j) (Q w) ≤ Gal NF := by
      intro g hg
      have h1 : h * δ j * g * (h * δ j)⁻¹ ∈ AutomorphyLiftingStatement.loc (kp L') (P i) := by
        refine ⟨?_, hkp ((hKj g).1 hg.2)⟩
        have hd : g • Q w = Q w := hg.1
        show (h * δ j * g * (h * δ j)⁻¹) • P i = P i
        rw [hPw, ← mul_smul, inv_mul_cancel_right, mul_smul, hd]
      have h2 := hNn (h * δ j)⁻¹ _ ((hP i).2.2 h1).2
      have h3 : g ∈ Gal N := by simpa [mul_assoc] using h2
      exact (hN₁ (hN h3).1).2
    have hent : ∀ ρ ∈ ({R, R', S, S'} : Set (Rep m (Ol l))), ∀ a b,
        (gen ρ (δ j)).val a b ∈ E ∧ (gen ρ (δ j)⁻¹).val a b ∈ E := by
      have key4 : ∀ q : Fin 4, ∀ a b, (gen (![R, R', S, S'] q) (δ j)).val a b ∈ E ∧
          (gen (![R, R', S, S'] q) (δ j)⁻¹).val a b ∈ E :=
        fun q a b => ⟨hE1 (hdef (j, true, q) a b), hE1 (hdef (j, false, q) a b)⟩
      intro ρ hρ
      rcases hρ with rfl | rfl | rfl | rfl
      exacts [key4 0, key4 1, key4 2, key4 3]
    have hlocN : ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), ∀ s u,
        ‖(r' g - 1) s u‖ ≤ ‖(l : Ql l)‖ ^ max c 1 ∧ ‖(r' g - 1) s u‖ < 1 := fun g hg =>
      hres g ⟨hLL hg.2, ((hP i).2.2 ⟨hg.1, hkp hg.2⟩).2⟩
    have hBR : Blk C (max c 1) B b b' (K j) (Q w) (s ⟨(⟨(w, true), fun _ => rfl⟩, j), hloc⟩) R' R := by
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs ⟨(⟨(w, true), fun _ => rfl⟩, j), hloc⟩
      exact ⟨a1, a2, a3, by simpa using a4, by simpa using a5, fun z σ hz => a6 z σ hz⟩
    have hBS : ∀ hp : ¬ pol, Blk C (max c 1) B b b' (K j) (Q w)
        (s ⟨(⟨(w, false), fun h => absurd h hp⟩, j), hloc⟩) S' S := by
      intro hp
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs ⟨(⟨(w, false), fun h => absurd h hp⟩, j), hloc⟩
      exact ⟨a1, a2, a3, by simpa using a4, by simpa using a5, fun z σ hz => a6 z σ hz⟩
    exact hLC l m pol L L' (K j) a r r' R R' S S' C c (max c 1) E B B' ιB t x b b' bt bt'
      (s ⟨(⟨(w, true), fun _ => rfl⟩, j), hloc⟩)
      (if hp : pol then s ⟨(⟨(w, true), fun _ => rfl⟩, j), hloc⟩ else s ⟨(⟨(w, false), fun h => absurd h hp⟩, j), hloc⟩)
      (Q w) (P i) h (δ j) a₀ r₀ r'₀ fE hL hFd hLL' (fK j) hm (le_max_left _ _) (lt_max_of_lt_right one_pos)
      hg hg' hE hE' hB hR hR' hS hS' hred hInv hTr hent
      hx hdom hdom' ht hbt hbt0 hbt' hbtx (hP i).1 (hP i).2.1 (le_trans (hP i).2.2 inf_le_left)
      hh hγ hPw hKj hlocN ha hr hr' hBR (fun hp => by rw [dif_neg hp]; exact hBS hp)
  choose σ hσ using key
  exact ⟨B', bt, bt', σ, hdom', hσ⟩

end OrbitCosetFiniteness
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace BlockPropertyStatements
open OrbitCosetFiniteness

variable {l : ℕ} [Fact l.Prime] {m : ℕ}
def IsInterpolatingLiftBlock {E : Cf l} (B' : CompleteNoetherianLocalAlgebra E) (H : Subgroup G) (X : G → Matrix (Fin m) (Fin m) B'.R) (bt bt' : OPt B')
    (T' T : G → Matrix (Fin m) (Fin m) (Ql l)) (c' : ℕ) : Prop :=
  (∀ g ∈ H, ∀ g' ∈ H, X (g * g') = X g * X g') ∧ (∀ g ∈ H, IsUnit (X g)) ∧
  (∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → ∀ i j, (X g - 1) i j ∈ maximalIdeal B'.R ^ K) ∧
  (∀ g ∈ H, (X g).map (fun y => ((bt y : OE E) : Ql l)) = T' g ∧ (X g).map (fun y => ((bt' y : OE E) : Ql l)) = T g) ∧
  (∀ g ∈ H, ∀ i j, (X g - 1) i j ∈ Ideal.span {(l : B'.R) ^ c'})

def ExistsInterpolatingBlock : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (L L' k : Fld) (C : LocalRepCondition l m) (c' : ℕ) (E : Cf l)
  (B B' : CompleteNoetherianLocalAlgebra E) (ι : B.R →ₐ[OE E] B'.R) (t : B'.R) (x : OE E) (b b' : OPt B) (bt bt' : OPt B')
  (s : Rep m B.R) (P₀ P : Ideal Zb) (h δ : G) (ρ' ρ : Rep m (Ol l)),
  FiniteDimensional ℚ_[l] E → Fd L' → L ≤ L' → FiniteDimensional ℚ k → 0 < c' → C.Inv → C.Tr →
  IsRep (Gal L) ρ → IsRep (Gal L) ρ' → (∀ g ∈ Gal L, red ρ g = red ρ' g) →
  (∀ g ∈ ({h, δ, h⁻¹, δ⁻¹} : Set G), ∀ i j, (gen ρ g).val i j ∈ E ∧ (gen ρ' g).val i j ∈ E) →
  Unif x → t ∈ maximalIdeal B'.R → bt.comp ι = b → bt t = 0 → bt'.comp ι = b' → bt' t = x →
  P.IsMaximal → h ∈ Gal L' → h * δ ∈ Gal L → P = (h * δ) • P₀ →
  (∀ g, g ∈ Gal k ↔ h * δ * g * (h * δ)⁻¹ ∈ Gal L') → Blk C c' B b b' k P₀ s ρ' ρ →
  ∃ X : G → Matrix (Fin m) (Fin m) B'.R,
    IsInterpolatingLiftBlock B' (AutomorphyLiftingStatement.loc L' P) X bt bt' (fun g => (gen ρ' g).val) (fun g => (gen ρ g).val) c' ∧ ∀ z : Pt B', ∃ ρz : Rep m (Ol l), (∀ g ∈ AutomorphyLiftingStatement.loc L' P, (gen ρz g).val = (X g).map z) ∧ C L' P ρz

def DualInterpolatingBlock : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L L' : Fld) (a : G → Ql l)
  (r r' : G → BlockMatrix₃ m (Ql l)) (R R' S S' : Rep m (Ol l)) (c' : ℕ) (E : Cf l) (B' : CompleteNoetherianLocalAlgebra E) (bt bt' : OPt B')
  (P : Ideal Zb) (a₀ : G → OE E) (X : G → Matrix (Fin m) (Fin m) B'.R),
  pol → FiniteDimensional ℚ_[l] E → Fd L → Fd L' → L ≤ L' → 0 < m → 0 < c' →
  IsBlockInducedHom pol L (Gal (kp L)) a r → IsBlockInducedHom pol L (Gal (kp L)) a r' → Ext L r R → Ext L r' R' →
  (∀ g ∈ Gal L, (r g).toBlocks₂₂ = (gen S g).val ∧ (r' g).toBlocks₂₂ = (gen S' g).val) →
  IsRep (Gal L) R → IsRep (Gal L) R' → IsRep (Gal L) S → IsRep (Gal L) S' →
  (∀ g ∈ AutomorphyLiftingStatement.loc L' P, ∀ s u, ‖(r' g - 1) s u‖ ≤ ‖(l : Ql l)‖ ^ c' ∧ ‖(r' g - 1) s u‖ < 1) →
  (∀ g ∈ Gal (kp L'), (a₀ g : Ql l) = a g) →
  IsInterpolatingLiftBlock B' (AutomorphyLiftingStatement.loc L' P) X bt bt' (fun g => (gen R' g).val) (fun g => (gen R g).val) c' →
  ∃ Y : G → Matrix (Fin m) (Fin m) B'.R,
    IsInterpolatingLiftBlock B' (AutomorphyLiftingStatement.loc L' P) Y bt bt' (fun g => (r' g).toBlocks₂₂) (fun g => (r g).toBlocks₂₂) c' ∧
    ∀ g ∈ AutomorphyLiftingStatement.loc L' P, X g * (Y g)ᵀ = algebraMap (OE E) B'.R (a₀ g) • 1

end BlockPropertyStatements
end FramedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation
namespace GaloisClosureConjugation

theorem existsCommonCoeffField_holds : OrbitCosetFiniteness.ExistsCommonCoeffField := by
  intro l _ m T _ v E₀ E₂ f0 f2
  let S : Set (Ql l) := Set.range fun p : T × Fin m × Fin m => v p.1 p.2.1 p.2.2
  have : Finite S := (Set.finite_range _).to_subtype
  have fS : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨E₀ ⊔ E₂ ⊔ IntermediateField.adjoin ℚ_[l] S, inferInstance, le_sup_left.trans le_sup_left,
    le_sup_right.trans le_sup_left, fun q i j => (le_sup_right : _ ≤ E₀ ⊔ E₂ ⊔ _)
      (IntermediateField.subset_adjoin _ _ ⟨(q, i, j), rfl⟩)⟩

theorem mem_gal {K : Fld} {g : G} : g ∈ Gal K ↔ ∀ x ∈ K, g x = x := by
  unfold Gal IntermediateField.fixingSubgroup
  rw [mem_fixingSubgroup_iff]
  rfl

theorem existsConjugateField_holds : OrbitCosetFiniteness.ExistsConjugateField := by
  intro K γ fK
  refine ⟨K.map (γ⁻¹ : G).toAlgHom, ?_, fun g => ?_⟩
  · exact LinearEquiv.finiteDimensional (IntermediateField.equivMap K _).toLinearEquiv
  · rw [mem_gal, mem_gal]
    constructor
    · intro h x hx
      have := h ((γ⁻¹ : G) x) ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)
      simp only [AlgEquiv.mul_apply]
      rw [this]; simp
    · intro h y hy
      obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map _).1 hy
      have := h x hx
      simp only [AlgEquiv.mul_apply] at this
      have e := congrArg (γ⁻¹ : G) this
      simpa using e

theorem galCl_holds : OrbitCosetFiniteness.GalCl := by
  intro N₁ N₂ f1 f2
  let N := IntermediateField.normalClosure ℚ (↥(N₁ ⊔ N₂)) Qb
  have hle : N₁ ⊔ N₂ ≤ N := IntermediateField.le_normalClosure (N₁ ⊔ N₂)
  have hn : ∀ σ : G, N.map (σ : Qb →ₐ[ℚ] Qb) = N :=
    IntermediateField.normal_iff_forall_map_eq'.1 inferInstance
  refine ⟨N, inferInstance, le_inf (IntermediateField.fixingSubgroup_antitone (le_sup_left.trans hle))
    (IntermediateField.fixingSubgroup_antitone (le_sup_right.trans hle)), fun γ g hg => ?_⟩
  rw [mem_gal] at hg ⊢
  intro x hx
  have hx' : (γ⁻¹ : G) x ∈ N := by
    rw [← hn γ⁻¹]; exact (IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩
  simp only [AlgEquiv.mul_apply]
  rw [hg _ hx']; simp

end GaloisClosureConjugation
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace BlockPropertyCongruence
open OrbitCosetFiniteness BlockPropertyStatements

variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem fromBlocks_sub_one_mem {A : Type} [CommRing A] (I : Ideal A) (X Y : Matrix (Fin m) (Fin m) A)
    (hX : ∀ i j, (X - 1) i j ∈ I) (hY : ∀ i j, (Y - 1) i j ∈ I) :
    ∀ s u, (Matrix.fromBlocks X 0 0 Y - 1 : BlockMatrix₃ m A) s u ∈ I := by
  intro s u
  rw [← Matrix.fromBlocks_one]
  rcases s with i | i <;> rcases u with j | j
  · simpa [Matrix.one_apply] using hX i j
  · simp [Matrix.one_apply]
  · simp [Matrix.one_apply]
  · simpa [Matrix.one_apply] using hY i j

theorem isInterpolatingLiftBlock_congr {E : Cf l} {B' : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {X : G → Matrix (Fin m) (Fin m) B'.R}
    {bt bt' : OPt B'} {T₁ T₂ U₁ U₂ : G → Matrix (Fin m) (Fin m) (Ql l)} {c' : ℕ}
    (h1 : ∀ g ∈ H, T₁ g = T₂ g) (h2 : ∀ g ∈ H, U₁ g = U₂ g) (hX : IsInterpolatingLiftBlock B' H X bt bt' T₁ U₁ c') :
    IsInterpolatingLiftBlock B' H X bt bt' T₂ U₂ c' :=
  ⟨hX.1, hX.2.1, hX.2.2.1, fun g hg => ⟨(hX.2.2.2.1 g hg).1.trans (h1 g hg), (hX.2.2.2.1 g hg).2.trans (h2 g hg)⟩,
    hX.2.2.2.2⟩

theorem unit_one {A : Type} [CommRing A] {H : Subgroup G} {X : G → Matrix (Fin m) (Fin m) A}
    (hm : ∀ g ∈ H, ∀ g' ∈ H, X (g * g') = X g * X g') (hu : ∀ g ∈ H, IsUnit (X g)) : X 1 = 1 := by
  have h := hm 1 H.one_mem 1 H.one_mem
  rw [one_mul] at h
  exact (hu 1 H.one_mem).mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem lam_l {E : Cf l} (A : CompleteNoetherianLocalAlgebra E) {c : ℕ} (hc : 0 < c) : Ideal.span {(l : A.R) ^ c} ≤ maximalIdeal A.R := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  have hl : (l : A.R) ∈ maximalIdeal A.R := by
    have := A.lam (l : OE E) (by
      rw [show ((l : OE E) : Ql l) = (l : Ql l) from by simp]; exact LocalLiftingRing.norm_l)
    simpa using this
  exact Ideal.pow_mem_of_mem _ hl _ hc


theorem spec_eq {E : Cf l} {B' : CompleteNoetherianLocalAlgebra E} (y : OPt B') (X Y : Matrix (Fin m) (Fin m) B'.R) (M : BlockMatrix₃ m (OE E))
    (hX : X.map (fun z => ((y z : OE E) : Ql l)) = (M.map ((↑) : OE E → Ql l)).toBlocks₁₁)
    (hY : Y.map (fun z => ((y z : OE E) : Ql l)) = (M.map ((↑) : OE E → Ql l)).toBlocks₂₂)
    (h12 : (M.map ((↑) : OE E → Ql l)).toBlocks₁₂ = 0) (h21 : (M.map ((↑) : OE E → Ql l)).toBlocks₂₁ = 0) :
    (Matrix.fromBlocks X 0 0 Y).map y = M := by
  ext s u
  rcases s with i | i <;> rcases u with j | j
  · simpa [Matrix.toBlocks₁₁] using congrArg (fun M => M i j) hX
  · simpa [Matrix.toBlocks₁₂] using (congrArg (fun M => M i j) h12).symm
  · simpa [Matrix.toBlocks₂₁] using (congrArg (fun M => M i j) h21).symm
  · simpa [Matrix.toBlocks₂₂] using congrArg (fun M => M i j) hY

theorem blocks {pol : Prop} {L' : Fld} {E : Cf l} {B' : CompleteNoetherianLocalAlgebra E} {bt bt' : OPt B'} {P : Ideal Zb}
    {r r' : G → BlockMatrix₃ m (Ql l)} {a₀ : G → OE E} {r₀ r'₀ : G → BlockMatrix₃ m (OE E)} {c c' : ℕ}
    (X Y : G → Matrix (Fin m) (Fin m) B'.R)
    (hX : IsInterpolatingLiftBlock B' (AutomorphyLiftingStatement.loc L' P) X bt bt' (fun g => (r' g).toBlocks₁₁) (fun g => (r g).toBlocks₁₁) c')
    (hY : IsInterpolatingLiftBlock B' (AutomorphyLiftingStatement.loc L' P) Y bt bt' (fun g => (r' g).toBlocks₂₂) (fun g => (r g).toBlocks₂₂) c')
    (hXY : pol → ∀ g ∈ AutomorphyLiftingStatement.loc L' P, X g * (Y g)ᵀ = algebraMap (OE E) B'.R (a₀ g) • 1)
    (hev : ∀ g ∈ AutomorphyLiftingStatement.loc L' P, (r g).toBlocks₁₂ = 0 ∧ (r g).toBlocks₂₁ = 0 ∧ (r' g).toBlocks₁₂ = 0 ∧
      (r' g).toBlocks₂₁ = 0)
    (hr : AgreesOn₂ (AutomorphyLiftingStatement.loc L' P) r₀ r) (hr' : AgreesOn₂ (AutomorphyLiftingStatement.loc L' P) r'₀ r')
    (hres : ∀ g ∈ AutomorphyLiftingStatement.loc L' P, ∀ s u, ‖(r' g - 1) s u‖ < 1) (hcc : c ≤ c') (hc' : 0 < c') :
    IsContinuousLift pol L' a₀ r'₀ (AutomorphyLiftingStatement.loc L' P) B' (fun g => Matrix.fromBlocks (X g) 0 0 (Y g)) ∧
    (∀ g ∈ AutomorphyLiftingStatement.loc L' P, (Matrix.fromBlocks (X g) 0 0 (Y g)).map bt = r'₀ g ∧
      (Matrix.fromBlocks (X g) 0 0 (Y g)).map bt' = r₀ g) ∧
    (∀ g ∈ AutomorphyLiftingStatement.loc L' P, ∀ s u, (Matrix.fromBlocks (X g) 0 0 (Y g) - 1) s u ∈ Ideal.span {(l : B'.R) ^ c}) := by
  refine ⟨⟨⟨fun a ha b hb => ?_, ?_, fun g _ _ => by simp, fun g hg hn => absurd hg.2 hn, fun hp g hg => ?_⟩,
    fun K => ?_, fun g hg s u => ?_⟩, fun g hg => ⟨?_, ?_⟩, fun g hg s u => ?_⟩
  · show Matrix.fromBlocks (X (a * b)) 0 0 (Y (a * b)) = Matrix.fromBlocks (X a) 0 0 (Y a) * Matrix.fromBlocks (X b) 0 0 (Y b)
    rw [hX.1 a ha b hb, hY.1 a ha b hb, Matrix.fromBlocks_multiply]
    simp
  · show Matrix.fromBlocks (X 1) 0 0 (Y 1) = 1
    rw [unit_one hX.1 hX.2.1, unit_one hY.1 hY.2.1, Matrix.fromBlocks_one]
  · have e := hXY hp g hg
    have e' : Y g * (X g)ᵀ = algebraMap (OE E) B'.R (a₀ g) • 1 := by
      rw [← Matrix.transpose_transpose (Y g * (X g)ᵀ), Matrix.transpose_mul, Matrix.transpose_transpose, e]
      simp
    simp only [SplitSymmetricForm]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul]
    simp [e, e']
  · obtain ⟨N₁, f1, h1⟩ := hX.2.2.1 K
    obtain ⟨N₂, f2, h2⟩ := hY.2.2.1 K
    obtain ⟨N, fN, hN, -⟩ := GaloisClosureConjugation.galCl_holds N₁ N₂ f1 f2
    exact ⟨N, fN, fun g hg hgN => fromBlocks_sub_one_mem _ _ _ (h1 g hg (hN hgN).1) (h2 g hg (hN hgN).2)⟩
  · have h1 := lam_l B' hc' (fromBlocks_sub_one_mem _ _ _ (hX.2.2.2.2 g hg) (hY.2.2.2.2 g hg) s u)
    have e2 : (((1 : BlockMatrix₃ m (OE E)) s u - r'₀ g s u : OE E) : Ql l) = -((r' g - 1) s u) := by
      rw [← hr' g hg]
      simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp
    have h2 : algebraMap (OE E) B'.R ((1 : BlockMatrix₃ m (OE E)) s u - r'₀ g s u) ∈ maximalIdeal B'.R :=
      B'.lam _ (by rw [e2, norm_neg]; exact hres g hg s u)
    have e1 : algebraMap (OE E) B'.R ((1 : BlockMatrix₃ m (OE E)) s u) = (1 : BlockMatrix₃ m B'.R) s u := by
      simp only [Matrix.one_apply]; split_ifs <;> simp
    have := Ideal.add_mem _ h1 h2
    rw [map_sub, e1, Matrix.sub_apply] at this
    convert this using 1
    ring
  · have x1 : (X g).map (fun z => ((bt z : OE E) : Ql l)) = (r' g).toBlocks₁₁ := (hX.2.2.2.1 g hg).1
    have y1 : (Y g).map (fun z => ((bt z : OE E) : Ql l)) = (r' g).toBlocks₂₂ := (hY.2.2.2.1 g hg).1
    obtain ⟨-, -, e12, e21⟩ := hev g hg
    rw [← hr' g hg] at x1 y1 e12 e21
    exact spec_eq bt _ _ _ x1 y1 e12 e21
  · have x1 : (X g).map (fun z => ((bt' z : OE E) : Ql l)) = (r g).toBlocks₁₁ := (hX.2.2.2.1 g hg).2
    have y1 : (Y g).map (fun z => ((bt' z : OE E) : Ql l)) = (r g).toBlocks₂₂ := (hY.2.2.2.1 g hg).2
    obtain ⟨e12, e21, -, -⟩ := hev g hg
    rw [← hr g hg] at x1 y1 e12 e21
    exact spec_eq bt' _ _ _ x1 y1 e12 e21
  · exact (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hcc))
      (fromBlocks_sub_one_mem _ _ _ (hX.2.2.2.2 g hg) (hY.2.2.2.2 g hg) s u)

end BlockPropertyCongruence
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace LocalStepOfBlocks
open OrbitCosetFiniteness BlockPropertyStatements BlockPropertyCongruence

theorem coe_integer_mem_coeffField {l : ℕ} [Fact l.Prime] {E : Cf l} (o : OE E) : (o : Ql l) ∈ E :=
  (Subring.mem_inf.mp o.2).1

theorem localFamilyAtConjugatePrime_of (hOne : ExistsInterpolatingBlock) (hDu : DualInterpolatingBlock) : LocalFamilyAtConjugatePrime := by
  intro l _ m pol L L' k a r r' R R' S S' C c c' E B B' ι t x b b' bt bt' sR sS P₀ P h δ a₀ r₀ r'₀
    fE hL hL' hLL' fk hm hcc hc' hg hg' hE hE' hB hR hR' hS hS' hred hInv hTr hent hx hdB hdB' ht hbt hbt0
    hbt' hbtx hPm hPl hkpP hh hγ hPw hK hres ha hr hr' hBR hBS
  have hLL : Gal L' ≤ Gal L := GenericAtPFamily.gal_anti hLL'
  have hkp : Gal L' ≤ Gal (kp L') := GenericAtPFamily.gal_anti inf_le_left
  have hkpL : Gal L ≤ Gal (kp L) := GenericAtPFamily.gal_anti inf_le_left
  have e11 : ∀ g ∈ Gal L', ∀ i j, (gen R g).val i j ∈ E ∧ (gen R' g).val i j ∈ E := fun g hg i j => by
    rw [← hE g (hLL hg), ← hr g (hkp hg), ← hE' g (hLL hg), ← hr' g (hkp hg)]
    exact ⟨coe_integer_mem_coeffField (r₀ g (.inl i) (.inl j)), coe_integer_mem_coeffField (r'₀ g (.inl i) (.inl j))⟩
  have e22 : ∀ g ∈ Gal L', ∀ i j, (gen S g).val i j ∈ E ∧ (gen S' g).val i j ∈ E := fun g hg i j => by
    rw [← (hB g (hLL hg)).1, ← hr g (hkp hg), ← (hB g (hLL hg)).2, ← hr' g (hkp hg)]
    exact ⟨coe_integer_mem_coeffField (r₀ g (.inr i) (.inr j)), coe_integer_mem_coeffField (r'₀ g (.inr i) (.inr j))⟩
  have hentR : ∀ g ∈ ({h, δ, h⁻¹, δ⁻¹} : Set G), ∀ i j, (gen R g).val i j ∈ E ∧ (gen R' g).val i j ∈ E := by
    intro g hg i j
    rcases hg with rfl | rfl | rfl | rfl
    · exact e11 _ hh i j
    · exact ⟨(hent R (by simp) i j).1, (hent R' (by simp) i j).1⟩
    · exact e11 _ (inv_mem hh) i j
    · exact ⟨(hent R (by simp) i j).2, (hent R' (by simp) i j).2⟩
  have hentS : ∀ g ∈ ({h, δ, h⁻¹, δ⁻¹} : Set G), ∀ i j, (gen S g).val i j ∈ E ∧ (gen S' g).val i j ∈ E := by
    intro g hg i j
    rcases hg with rfl | rfl | rfl | rfl
    · exact e22 _ hh i j
    · exact ⟨(hent S (by simp) i j).1, (hent S' (by simp) i j).1⟩
    · exact e22 _ (inv_mem hh) i j
    · exact ⟨(hent S (by simp) i j).2, (hent S' (by simp) i j).2⟩
  obtain ⟨X, hX, hXz⟩ := hOne l m L L' k C c' E B B' ι t x b b' bt bt' sR P₀ P h δ R' R fE hL' hLL' fk hc'
    hInv hTr hR hR' (fun g hg => (hred g hg).1) hentR hx ht hbt hbt0 hbt' hbtx hPm hh hγ hPw hK hBR
  have hH : ∀ g ∈ AutomorphyLiftingStatement.loc L' P, g ∈ Gal L := fun g hg => hLL hg.2
  have hX' : IsInterpolatingLiftBlock B' (AutomorphyLiftingStatement.loc L' P) X bt bt' (fun g => (r' g).toBlocks₁₁) (fun g => (r g).toBlocks₁₁) c' :=
    isInterpolatingLiftBlock_congr (fun g hg => (hE' g (hH g hg)).symm) (fun g hg => (hE g (hH g hg)).symm) hX
  have hev : ∀ g ∈ AutomorphyLiftingStatement.loc L' P, (r g).toBlocks₁₂ = 0 ∧ (r g).toBlocks₂₁ = 0 ∧ (r' g).toBlocks₁₂ = 0 ∧
      (r' g).toBlocks₂₁ = 0 := fun g hq =>
    ⟨(hg.ev g (hkpL (hH g hq)) (hH g hq)).1, (hg.ev g (hkpL (hH g hq)) (hH g hq)).2,
      (hg'.ev g (hkpL (hH g hq)) (hH g hq)).1, (hg'.ev g (hkpL (hH g hq)) (hH g hq)).2⟩
  have hrH : AgreesOn₂ (AutomorphyLiftingStatement.loc L' P) r₀ r := fun g hg => hr g (hkp hg.2)
  have hr'H : AgreesOn₂ (AutomorphyLiftingStatement.loc L' P) r'₀ r' := fun g hg => hr' g (hkp hg.2)
  have hres' : ∀ g ∈ AutomorphyLiftingStatement.loc L' P, ∀ s u, ‖(r' g - 1) s u‖ < 1 := fun g hg s u => (hres g hg s u).2
  by_cases hp : pol
  · obtain ⟨Y, hY, hXY⟩ := hDu l m pol L L' a r r' R R' S S' c' E B' bt bt' P a₀ X hp fE hL hL' hLL' hm hc'
      hg hg' hE hE' hB hR hR' hS hS' hres ha hX
    obtain ⟨h1, h2, h3⟩ := blocks (pol := pol) X Y hX' hY (fun _ => hXY) hev hrH hr'H hres' hcc hc'
    refine ⟨_, h1, h2, h3, fun z => ?_⟩
    rw [if_pos hp]
    obtain ⟨ρz, hρz, hCz⟩ := hXz z
    exact ⟨ρz, fun g hg => (hρz g hg).trans rfl, hCz⟩
  · obtain ⟨Y, hY, hYz⟩ := hOne l m L L' k C c' E B B' ι t x b b' bt bt' sS P₀ P h δ S' S fE hL' hLL' fk hc'
      hInv hTr hS hS' (fun g hg => (hred g hg).2) hentS hx ht hbt hbt0 hbt' hbtx hPm hh hγ hPw hK (hBS hp)
    have hY' : IsInterpolatingLiftBlock B' (AutomorphyLiftingStatement.loc L' P) Y bt bt' (fun g => (r' g).toBlocks₂₂) (fun g => (r g).toBlocks₂₂) c' :=
      isInterpolatingLiftBlock_congr (fun g hg => ((hB g (hH g hg)).2).symm) (fun g hg => ((hB g (hH g hg)).1).symm) hY
    obtain ⟨h1, h2, h3⟩ := blocks (pol := pol) X Y hX' hY' (fun h => absurd h hp) hev hrH hr'H hres' hcc hc'
    refine ⟨_, h1, h2, h3, fun z => ?_⟩
    rw [if_neg hp]
    obtain ⟨ρz, hρz, hCz⟩ := hXz z
    obtain ⟨ρz', hρz', hCz'⟩ := hYz z
    exact ⟨⟨ρz, fun g hg => (hρz g hg).trans rfl, hCz⟩, ρz', fun g hg => (hρz' g hg).trans rfl, hCz'⟩

end LocalStepOfBlocks
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace MaximalIdealLiftMaps
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem map_max {B B' : CompleteNoetherianLocalAlgebra E} (φ : B.R →ₐ[OE E] B'.R) {r : B.R} (hr : r ∈ maximalIdeal B.R) :
    φ r ∈ maximalIdeal B'.R := by
  obtain ⟨o, ho⟩ := B'.res (φ r)
  by_cases h : ‖(o : Ql l)‖ < 1
  · have := add_mem ho (B'.lam o h)
    simpa using this
  · have hu : IsUnit o := unit_iff.2 h
    have h1 : IsUnit (r - algebraMap (OE E) B.R o) := by
      by_contra h3
      have h4 := (maximalIdeal B.R).sub_mem hr ((mem_maximalIdeal _).2 h3)
      rw [sub_sub_cancel] at h4
      exact (mem_maximalIdeal _).1 h4 (hu.map _)
    have h5 := h1.map φ
    rw [map_sub, AlgHom.commutes] at h5
    exact absurd h5 ((mem_maximalIdeal _).1 ho)

theorem map_maxpow {B B' : CompleteNoetherianLocalAlgebra E} (φ : B.R →ₐ[OE E] B'.R) (K : ℕ) {r : B.R}
    (hr : r ∈ maximalIdeal B.R ^ K) : φ r ∈ maximalIdeal B'.R ^ K := by
  have h1 : Ideal.map (φ : B.R →+* B'.R) (maximalIdeal B.R) ≤ maximalIdeal B'.R :=
    Ideal.map_le_iff_le_comap.2 fun y hy => map_max φ hy
  have h2 := Ideal.mem_map_of_mem (φ : B.R →+* B'.R) hr
  rw [Ideal.map_pow] at h2
  exact pow_le_pow_left' h1 K h2

theorem map_span {B B' : CompleteNoetherianLocalAlgebra E} (φ : B.R →ₐ[OE E] B'.R) (c : ℕ) {r : B.R}
    (hr : r ∈ Ideal.span {(l : B.R) ^ c}) : φ r ∈ Ideal.span {(l : B'.R) ^ c} := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
  exact Ideal.mem_span_singleton'.2 ⟨φ a, by simp⟩

theorem conj_mem {R : Type} [CommRing R] (I : Ideal R) (A : GL (Fin m) R)
    (M : Matrix (Fin m) (Fin m) R) (h : ∀ i j, (M - 1) i j ∈ I) (i j : Fin m) :
    ((A : Matrix (Fin m) (Fin m) R) * M * ((A⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) - 1) i j ∈ I := by
  have e : (A : Matrix (Fin m) (Fin m) R) * M * ((A⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) - 1 =
      A * (M - 1) * ((A⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.mul_inv]
  rw [e, Matrix.mul_apply]
  refine Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ ?_
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun k' _ => Ideal.mul_mem_left _ _ (h _ _)

theorem gen_val (ρ : Rep m (Ol l)) (g : G) (i j : Fin m) :
    (gen ρ g).val i j = (((ρ g).val i j : Ol l) : Ql l) := rfl

theorem gen_le (ρ : Rep m (Ol l)) (g : G) (i j : Fin m) : ‖(gen ρ g).val i j‖ ≤ 1 :=
  mem_padicClosureIntegers_iff_norm_le_one₂.1 ((ρ g).val i j).2

theorem hom_gen {H : Subgroup G} {ρ : Rep m (Ol l)} (h : IsHom H ρ) : IsHom H (gen ρ) :=
  IsHom.push _ h

theorem ent_mul {H : Subgroup G} {ρ : Rep m (Ol l)} (hρ : IsHom H ρ) {a b : G} (ha : a ∈ H) (hb : b ∈ H)
    (ea : ∀ i j, (gen ρ a).val i j ∈ E) (eb : ∀ i j, (gen ρ b).val i j ∈ E) (i j : Fin m) :
    (gen ρ (a * b)).val i j ∈ OE E := by
  refine mem_coefficientRing_iff.2 ⟨?_, gen_le ρ _ i j⟩
  rw [hom_gen hρ a ha b hb, Units.val_mul, Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (ea i k) (eb k j)

def lift (M : Matrix (Fin m) (Fin m) (Ql l)) (h : ∀ i j, M i j ∈ OE E) : Matrix (Fin m) (Fin m) (OE E) :=
  Matrix.of fun i j => ⟨M i j, h i j⟩

theorem lift_map (M : Matrix (Fin m) (Fin m) (Ql l)) (h : ∀ i j, M i j ∈ OE E) :
    (lift M h).map (OE E).subtype = M := by
  ext i j; rfl

theorem mul_one_of {M N : Matrix (Fin m) (Fin m) (OE E)}
    (h : M.map (OE E).subtype * N.map (OE E).subtype = 1) : M * N = 1 :=
  Matrix.map_injective (f := (OE E).subtype) Subtype.val_injective (by
    show (M * N).map (OE E).subtype = (1 : Matrix (Fin m) (Fin m) (OE E)).map (OE E).subtype
    rw [Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)])

end MaximalIdealLiftMaps
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace ResidualCongruenceQuotient
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem exU {L : Fld} {ρ : Rep m (Ol l)} (hρ : IsHom (Gal L) ρ) {h δ : G} (hh : h ∈ Gal L)
    (hd : δ ∈ Gal L) (e : ∀ g ∈ ({h, δ, h⁻¹, δ⁻¹} : Set G), ∀ i j, (gen ρ g).val i j ∈ E) :
    ∃ U : GL (Fin m) (OE E),
      (U : Matrix (Fin m) (Fin m) (OE E)).map (OE E).subtype = (gen ρ (h * δ)).val := by
  have hi : δ⁻¹ * h⁻¹ ∈ Gal L := (Gal L).mul_mem ((Gal L).inv_mem hd) ((Gal L).inv_mem hh)
  have hγ : h * δ ∈ Gal L := (Gal L).mul_mem hh hd
  have e1 := MaximalIdealLiftMaps.ent_mul hρ hh hd (e h (by simp)) (e δ (by simp))
  have e2 := MaximalIdealLiftMaps.ent_mul hρ ((Gal L).inv_mem hd) ((Gal L).inv_mem hh) (e δ⁻¹ (by simp)) (e h⁻¹ (by simp))
  have k1 : (gen ρ (h * δ)).val * (gen ρ (δ⁻¹ * h⁻¹)).val = 1 := by
    rw [← Units.val_mul, ← MaximalIdealLiftMaps.hom_gen hρ _ hγ _ hi]
    have : h * δ * (δ⁻¹ * h⁻¹) = 1 := by group
    rw [this, LocalLiftingRing.IsHom.one (MaximalIdealLiftMaps.hom_gen hρ), Units.val_one]
  have k2 : (gen ρ (δ⁻¹ * h⁻¹)).val * (gen ρ (h * δ)).val = 1 := by
    rw [← Units.val_mul, ← MaximalIdealLiftMaps.hom_gen hρ _ hi _ hγ]
    have : δ⁻¹ * h⁻¹ * (h * δ) = 1 := by group
    rw [this, LocalLiftingRing.IsHom.one (MaximalIdealLiftMaps.hom_gen hρ), Units.val_one]
  refine ⟨⟨MaximalIdealLiftMaps.lift _ e1, MaximalIdealLiftMaps.lift _ e2, MaximalIdealLiftMaps.mul_one_of (by rw [MaximalIdealLiftMaps.lift_map, MaximalIdealLiftMaps.lift_map, k1]),
    MaximalIdealLiftMaps.mul_one_of (by rw [MaximalIdealLiftMaps.lift_map, MaximalIdealLiftMaps.lift_map, k2])⟩, MaximalIdealLiftMaps.lift_map _ _⟩

theorem red_max {ρ ρ' : Rep m (Ol l)} {g : G} (hr : red ρ g = red ρ' g) {U W : GL (Fin m) (OE E)}
    (hU : (U : Matrix (Fin m) (Fin m) (OE E)).map (OE E).subtype = (gen ρ' g).val)
    (hW : (W : Matrix (Fin m) (Fin m) (OE E)).map (OE E).subtype = (gen ρ g).val) (i j : Fin m) :
    ((W : Matrix (Fin m) (Fin m) (OE E)) - (U : Matrix (Fin m) (Fin m) (OE E))) i j ∈ maximalIdeal (OE E) := by
  rw [mem_lam]
  have a : (((W : Matrix (Fin m) (Fin m) (OE E)) i j : OE E) : Ql l) = (gen ρ g).val i j :=
    congrFun (congrFun hW i) j
  have b : (((U : Matrix (Fin m) (Fin m) (OE E)) i j : OE E) : Ql l) = (gen ρ' g).val i j :=
    congrFun (congrFun hU i) j
  have hr2 : residue (Ol l) ((ρ g).val i j) = residue (Ol l) ((ρ' g).val i j) :=
by
    have := congrArg (fun M : GL (Fin m) (kl l) => (M : Matrix (Fin m) (Fin m) (kl l)) i j) hr
    simpa [red] using this
  have h2 := (res_iff (x := (ρ g).val i j - (ρ' g).val i j)).1 (by rw [map_sub, sub_eq_zero]; exact hr2)
  rw [AddSubgroupClass.coe_sub] at h2
  rw [Matrix.sub_apply, AddSubgroupClass.coe_sub, a, b]
  exact h2

theorem exD {U W : GL (Fin m) (OE E)} {x : OE E} (hx : Unif x)
    (hW : ∀ i j, ((W : Matrix (Fin m) (Fin m) (OE E)) - (U : Matrix (Fin m) (Fin m) (OE E))) i j ∈ maximalIdeal (OE E)) :
    ∃ D : Matrix (Fin m) (Fin m) (OE E),
      (W : Matrix (Fin m) (Fin m) (OE E)) * ((U⁻¹ : GL (Fin m) (OE E)) : Matrix (Fin m) (Fin m) (OE E))
        = 1 + x • D := by
  have e : (W : Matrix (Fin m) (Fin m) (OE E)) * ((U⁻¹ : GL (Fin m) (OE E)) : Matrix (Fin m) (Fin m) (OE E)) - 1 =
      ((W : Matrix (Fin m) (Fin m) (OE E)) - (U : Matrix (Fin m) (Fin m) (OE E))) * ((U⁻¹ : GL (Fin m) (OE E)) : Matrix (Fin m) (Fin m) (OE E)) := by
    rw [Matrix.sub_mul, Units.mul_inv]
  have hm : ∀ i j, ((W : Matrix (Fin m) (Fin m) (OE E)) * ((U⁻¹ : GL (Fin m) (OE E)) : Matrix (Fin m) (Fin m) (OE E))
      - 1) i j ∈ maximalIdeal (OE E) := by
    intro i j; rw [e, Matrix.mul_apply]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (hW i k)
  choose D hD using fun i j => hx.2 _ (mem_lam.1 (hm i j))
  refine ⟨Matrix.of D, (sub_eq_iff_eq_add').1 ?_⟩
  ext i j
  rw [hD i j]; rfl

end ResidualCongruenceQuotient
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace ConjugationPushforward
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem gal_anti {L L' : Fld} (h : L ≤ L') : Gal L' ≤ Gal L :=
  IntermediateField.fixingSubgroup_le h

theorem mem_conj {k L' : Fld} {P P₀ : Ideal Zb} {γ g : G} (hP : P = γ • P₀)
    (hk : ∀ g, g ∈ Gal k ↔ γ * g * γ⁻¹ ∈ Gal L') (hg : g ∈ AutomorphyLiftingStatement.loc L' P) :
    γ⁻¹ * g * γ ∈ AutomorphyLiftingStatement.loc k P₀ := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hg
  refine Subgroup.mem_inf.2 ⟨?_, (hk _).2 (by simpa [mul_assoc] using h2)⟩
  have h3 : g • P = P := MulAction.mem_stabilizer_iff.1 h1
  show (γ⁻¹ * g * γ) • P₀ = P₀
  rw [mul_smul, mul_smul, ← hP, h3, hP, inv_smul_smul]

theorem krull_conj (γ : G) {U : Set G} (hU : U ∈ nhds (1 : G)) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal N, γ⁻¹ * g * γ ∈ U := by
  have hc : Continuous fun g : G => γ⁻¹ * g * γ := by fun_prop
  have h1 : (fun g : G => γ⁻¹ * g * γ) ⁻¹' U ∈ nhds (1 : G) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨N, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 h1
  exact ⟨N, hN, fun g hg => hs hg⟩

theorem push_sub_one {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (s : Rep m R) (g : G)
    (i j : Fin m) : ((push f s g).val - 1) i j = f (((s g).val - 1) i j) := by
  rw [Matrix.sub_apply, Matrix.sub_apply, push_val, map_sub, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem map_conj {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A M : GL (Fin m) R) :
    ((A * M * A⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R).map φ =
      ((Matrix.GeneralLinearGroup.map φ A * Matrix.GeneralLinearGroup.map φ M *
        (Matrix.GeneralLinearGroup.map φ A)⁻¹ : GL (Fin m) S) : Matrix (Fin m) (Fin m) S) := by
  rw [← map_inv, ← map_mul, ← map_mul]; rfl

theorem map_push {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (φ : S →+* T)
    (s : Rep m R) (g : G) :
    Matrix.GeneralLinearGroup.map φ (push f s g) = push (φ.comp f) s g := by
  ext i j; rfl

end ConjugationPushforward
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace ConjugationIdentities
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem exK {B' : CompleteNoetherianLocalAlgebra E} (D : Matrix (Fin m) (Fin m) (OE E)) {t : B'.R} (ht : t ∈ maximalIdeal B'.R) :
    ∃ K : GL (Fin m) B'.R,
      (K : Matrix (Fin m) (Fin m) B'.R) = 1 + t • D.map (algebraMap (OE E) B'.R) := by
  have h1 : (1 + t • D.map (algebraMap (OE E) B'.R)).map (residue B'.R) = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply, (residue_eq_zero_iff t).2 ht]
  have h2 : IsUnit (1 + t • D.map (algebraMap (OE E) B'.R)).det := by
    rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, RingHom.map_det, RingHom.mapMatrix_apply, h1,
      Matrix.det_one]
    exact one_ne_zero
  exact ⟨((Matrix.isUnit_iff_isUnit_det _).2 h2).unit, rfl⟩

theorem map_A {B' : CompleteNoetherianLocalAlgebra E} (y : OPt B') (D : Matrix (Fin m) (Fin m) (OE E)) (U : GL (Fin m) (OE E))
    (t : B'.R) (Kt : GL (Fin m) B'.R)
    (hK : (Kt : Matrix (Fin m) (Fin m) B'.R) = 1 + t • D.map (algebraMap (OE E) B'.R)) :
    ((Matrix.GeneralLinearGroup.map (((OE E).subtype).comp (y : B'.R →+* OE E))
      (Kt * Matrix.GeneralLinearGroup.map (algebraMap (OE E) B'.R) U) : GL (Fin m) (Ql l)) :
        Matrix (Fin m) (Fin m) (Ql l)) =
      (1 + ((y t : OE E) : Ql l) • D.map (OE E).subtype) *
        (U : Matrix (Fin m) (Fin m) (OE E)).map (OE E).subtype := by
  rw [map_mul, Units.val_mul]
  congr 1
  · show (Kt : Matrix (Fin m) (Fin m) B'.R).map _ = _
    rw [hK]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  · ext i j
    simp

theorem conj_back {L : Fld} {σ : Rep m (Ql l)} (hσ : IsHom (Gal L) σ) {γ g : G} (hγ : γ ∈ Gal L)
    (hg : g ∈ Gal L) : σ γ * σ (γ⁻¹ * g * γ) * (σ γ)⁻¹ = σ g := by
  have h1 : γ⁻¹ * g * γ ∈ Gal L := mul_mem (mul_mem (inv_mem hγ) hg) hγ
  rw [← LocalLiftingRing.IsHom.inv hσ hγ, ← hσ _ hγ _ h1, ← hσ _ (mul_mem hγ h1) _ (inv_mem hγ)]
  congr 1; group

end ConjugationIdentities
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace ConjugateLiftAssembly

theorem core : BlockPropertyStatements.ExistsInterpolatingBlock := by
  intro l _ m L L' k C c' E B B' ι t x b b' bt bt' s P₀ P h δ ρ' ρ hE hL' hLL hk hc hInv hTr hρ hρ'
    hred hent hx ht hb hb0 hb' hbx hPm hh hγ hP hkk hBlk
  obtain ⟨hsH, hsC, hsl, hpt', hpt, hC⟩ := hBlk
  have hhL : h ∈ Gal L := ConjugationPushforward.gal_anti hLL hh
  have hdL : δ ∈ Gal L := by simpa using (Gal L).mul_mem ((Gal L).inv_mem hhL) hγ
  obtain ⟨U, hU⟩ := ResidualCongruenceQuotient.exU (E := E) hρ'.1 hhL hdL (fun g hg i j => (hent g hg i j).2)
  obtain ⟨W, hW⟩ := ResidualCongruenceQuotient.exU (E := E) hρ.1 hhL hdL (fun g hg i j => (hent g hg i j).1)
  obtain ⟨D, hD⟩ := ResidualCongruenceQuotient.exD hx (ResidualCongruenceQuotient.red_max (hred _ hγ) hU hW)
  obtain ⟨Kt, hK⟩ := ConjugationIdentities.exK (B' := B') D ht
  generalize h * δ = γ at hU hW hγ hP hkk
  have hmem : ∀ g ∈ AutomorphyLiftingStatement.loc L' P, γ⁻¹ * g * γ ∈ AutomorphyLiftingStatement.loc k P₀ := fun g hg => ConjugationPushforward.mem_conj hP hkk hg
  have hgL : ∀ g ∈ AutomorphyLiftingStatement.loc L' P, g ∈ Gal L := fun g hg => ConjugationPushforward.gal_anti hLL (Subgroup.mem_inf.1 hg).2
  refine ⟨fun g => ((Kt * Matrix.GeneralLinearGroup.map (algebraMap (OE E) B'.R) U) *
      push (ι : B.R →+* B'.R) s (γ⁻¹ * g * γ) *
      (Kt * Matrix.GeneralLinearGroup.map (algebraMap (OE E) B'.R) U)⁻¹ : GL (Fin m) B'.R),
    ⟨?_, fun g _ => Units.isUnit _, ?_, ?_, ?_⟩, ?_⟩
  · intro g hg g' hg'
    have e : γ⁻¹ * (g * g') * γ = (γ⁻¹ * g * γ) * (γ⁻¹ * g' * γ) := by group
    simp only []
    rw [e, LocalLiftingRing.IsHom.push _ hsH _ (hmem g hg) _ (hmem g' hg'), ← Units.val_mul]
    congr 1; group
  · intro K
    obtain ⟨U0, hU0, hs0⟩ := hsC K
    obtain ⟨N, hN, hN'⟩ := ConjugationPushforward.krull_conj γ hU0
    refine ⟨N, hN, fun g hg hgN i j => ?_⟩
    simp only []
    rw [Units.val_mul, Units.val_mul]
    refine MaximalIdealLiftMaps.conj_mem _ _ _ (fun i j => ?_) i j
    rw [ConjugationPushforward.push_sub_one]
    exact MaximalIdealLiftMaps.map_maxpow ι K (hs0 _ (hN' g hgN) (hmem g hg) i j)
  · have key : ∀ (y : OPt B') (bs : OPt B) (σ : Rep m (Ol l)), y.comp ι = bs →
        IsPt (AutomorphyLiftingStatement.loc k P₀) s (bs.pt : B.R →+* Ql l) σ → IsHom (Gal L) (gen σ) →
        (1 + ((y t : OE E) : Ql l) • D.map (OE E).subtype) *
          (U : Matrix (Fin m) (Fin m) (OE E)).map (OE E).subtype = (gen σ γ).val →
        ∀ g ∈ AutomorphyLiftingStatement.loc L' P, ((Kt * Matrix.GeneralLinearGroup.map (algebraMap (OE E) B'.R) U *
          push (ι : B.R →+* B'.R) s (γ⁻¹ * g * γ) *
          (Kt * Matrix.GeneralLinearGroup.map (algebraMap (OE E) B'.R) U)⁻¹ : GL (Fin m) B'.R) :
            Matrix (Fin m) (Fin m) B'.R).map (fun y' => ((y y' : OE E) : Ql l)) = (gen σ g).val := by
      intro y bs σ hy hσ hσh hA g hg
      subst hy
      have hA' : Matrix.GeneralLinearGroup.map (((OE E).subtype).comp (y : B'.R →+* OE E))
          (Kt * Matrix.GeneralLinearGroup.map (algebraMap (OE E) B'.R) U) = gen σ γ :=
        Units.ext (by rw [ConjugationIdentities.map_A y D U t Kt hK]; exact hA)
      have hS : push ((((OE E).subtype).comp (y : B'.R →+* OE E)).comp (ι : B.R →+* B'.R)) s
          (γ⁻¹ * g * γ) = gen σ (γ⁻¹ * g * γ) := by
        rw [← hσ _ (hmem g hg)]; rfl
      have := ConjugationPushforward.map_conj (((OE E).subtype).comp (y : B'.R →+* OE E))
        (Kt * Matrix.GeneralLinearGroup.map (algebraMap (OE E) B'.R) U)
        (push (ι : B.R →+* B'.R) s (γ⁻¹ * g * γ))
      rw [ConjugationPushforward.map_push, hA', hS, ConjugationIdentities.conj_back hσh hγ (hgL g hg)] at this
      exact this
    intro g hg
    refine ⟨key bt b ρ' hb hpt' (MaximalIdealLiftMaps.hom_gen hρ'.1) ?_ g hg, key bt' b' ρ hb' hpt (MaximalIdealLiftMaps.hom_gen hρ.1) ?_ g hg⟩
    · rw [hb0]; simpa using hU
    · have e : (1 + ((x : OE E) : Ql l) • D.map (OE E).subtype) = (1 + x • D).map (OE E).subtype := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hbx, e, ← Matrix.map_mul, ← hD, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, hW]
  · intro g hg i j
    simp only []
    rw [Units.val_mul, Units.val_mul]
    refine MaximalIdealLiftMaps.conj_mem _ _ _ (fun i j => ?_) i j
    rw [ConjugationPushforward.push_sub_one]
    exact MaximalIdealLiftMaps.map_span ι c' (hsl _ (hmem g hg) i j)
  · intro z
    let zO : B'.R →+* Ol l := (z : B'.R →+* Ql l).codRestrict (Ol l) fun r => mem_padicClosureIntegers_iff_norm_le_one₂.2 (pt_le B' z r)
    let A := Kt * Matrix.GeneralLinearGroup.map (algebraMap (OE E) B'.R) U
    let σ : Rep m (Ol l) := push (zO.comp (ι : B.R →+* B'.R)) s
    have hσ : C k P₀ σ := hC (z.comp ι) σ (fun g _ => by ext i j; rfl)
    obtain ⟨hcm, -⟩ := hL'
    have hσ2 : C L' (γ • P₀) (fun g => σ (γ⁻¹ * g * γ)) :=
      hTr γ k L' P₀ σ _ hk hcm.fd hkk (fun g _ => by
        show σ (γ⁻¹ * (γ * g * γ⁻¹) * γ) = σ g
        congr 1; group) hσ
    rw [← hP] at hσ2
    refine ⟨fun g => Matrix.GeneralLinearGroup.map zO (A * push (ι : B.R →+* B'.R) s (γ⁻¹ * g * γ) * A⁻¹),
      fun g _ => by ext i j; rfl, ?_⟩
    refine hInv L' P _ _ ⟨Matrix.GeneralLinearGroup.map (z : B'.R →+* Ql l) A, fun g _ => ?_⟩ hσ2
    have e1 : ∀ M : GL (Fin m) B'.R, Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l))
        (Matrix.GeneralLinearGroup.map zO M) = Matrix.GeneralLinearGroup.map (z : B'.R →+* Ql l) M :=
      fun M => by ext i j; rfl
    show Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (Matrix.GeneralLinearGroup.map zO
      (A * push (ι : B.R →+* B'.R) s (γ⁻¹ * g * γ) * A⁻¹)) = _
    rw [e1, map_mul, map_mul, map_inv]
    congr 2

end ConjugateLiftAssembly
end FramedDeformation
end
end
section

namespace FramedDeformation

theorem BlockPropertyStatements.existsInterpolatingBlock_holds : BlockPropertyStatements.ExistsInterpolatingBlock := ConjugateLiftAssembly.core

end FramedDeformation

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace CosetFinitenessProof

def resInv (K : Fld) (γ : G) : K →ₐ[ℚ] Qb := ((γ⁻¹ : G) : Qb →ₐ[ℚ] Qb).comp K.val

theorem fin_emb (K : Fld) (hK : FiniteDimensional ℚ K) : Finite (K →ₐ[ℚ] Qb) := inferInstance

theorem coset_of (K : Fld) {γ δ : G} (h1 : resInv K δ = resInv K γ) : ∃ h ∈ Gal K, γ = h * δ := by
  refine ⟨γ * δ⁻¹, ?_, by group⟩
  have h2 : δ * γ⁻¹ ∈ Gal K := by
    show δ * γ⁻¹ ∈ K.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h3 : (γ⁻¹ : G) x = (δ⁻¹ : G) x := (DFunLike.congr_fun h1 ⟨x, hx⟩).symm
    show δ ((γ⁻¹ : G) x) = x
    rw [h3]
    exact AlgEquiv.apply_symm_apply δ x
  have := inv_mem h2
  simpa using this

theorem cosFin_holds : OrbitCosetFiniteness.CosFin := by
  intro K hK
  have := fin_emb K hK
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range (resInv K))
  refine ⟨n, fun j => Classical.choose (e.symm j).2, fun γ => ⟨e ⟨resInv K γ, γ, rfl⟩, ?_⟩⟩
  apply coset_of
  have := Classical.choose_spec (e.symm (e ⟨resInv K γ, γ, rfl⟩)).2
  rw [this, Equiv.symm_apply_apply]

end CosetFinitenessProof
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace ResidualNearness

open scoped Topology

theorem ev_near {m l : ℕ} [Fact l.Prime] (L : Fld) (R : Rep m (Ol l)) (hR : IsRep (Gal L) R) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ g in 𝓝[(Gal L : Set G)] (1 : G), ∀ i j,
      ‖(gen R g).val i j - (1 : Matrix (Fin m) (Fin m) (Ql l)) i j‖ < ε := by
  have h1 : R 1 = 1 := by
    have := hR.1 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at this
    exact mul_left_cancel (a := R 1) (by rw [mul_one]; exact this.symm)
  have hg1 : (gen R 1).val = 1 := by simp [gen, h1]
  have hc : ContinuousWithinAt (fun g => ((gen R g).val : Matrix (Fin m) (Fin m) (Ql l))) (Gal L) 1 :=
    hR.2 1 (one_mem _)
  rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
  have := (((continuous_apply j).comp (continuous_apply i)).continuousAt.comp_continuousWithinAt
    hc).tendsto
  simp only [Function.comp_def, hg1] at this
  filter_upwards [Metric.tendsto_nhds.1 this ε hε] with g hg
  rwa [dist_eq_norm] at hg

theorem congruentOneOnOpenSubgroup_holds : OrbitCosetFiniteness.CongruentOneOnOpenSubgroup := by
  intro l _ m pol L a r' R' S' c hFd hgh hext h22 hR hS hc
  have hε : 0 < ‖(l : Ql l)‖ ^ c := pow_pos (norm_pos_iff.2 l_ne) c
  have hε1 : ‖(l : Ql l)‖ ^ c < 1 := pow_lt_one₀ (norm_nonneg _) norm_l hc.ne'
  have hev := (ev_near L R' hR hε).and (ev_near L S' hS hε)
  obtain ⟨u, hu, h1u, hsub⟩ := mem_nhdsWithin.1 hev
  obtain ⟨N, fN, hN⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb u).1 (hu.mem_nhds h1u)
  refine ⟨N, fN, fun g hg s v => ?_⟩
  obtain ⟨h1, h2⟩ := hsub ⟨hN hg.2, hg.1⟩
  have hkp : g ∈ Gal (kp L) := IntermediateField.fixingSubgroup_antitone inf_le_left hg.1
  obtain ⟨h12, h21⟩ := hgh.ev g hkp hg.1
  have hb : r' g = Matrix.fromBlocks (gen R' g).val 0 0 (gen S' g).val := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (r' g)]
    rw [hext g hg.1, h22 g hg.1, h12, h21]
  have key : ‖(r' g - 1) s v‖ < ‖(l : Ql l)‖ ^ c := by
    rw [Matrix.sub_apply, hb]
    rcases s with i | i <;> rcases v with j | j
    · simpa [Matrix.one_apply] using h1 i j
    · simpa [Matrix.one_apply] using hε
    · simpa [Matrix.one_apply] using hε
    · simpa [Matrix.one_apply] using h2 i j
  exact ⟨key.le, key.trans hε1⟩

end ResidualNearness
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace OrbitFinitenessProof

def dtop : TopologicalSpace Zb := ⊥

theorem cont_smul : @ContinuousSMul G Zb _ _ dtop := by
  letI := dtop
  haveI : DiscreteTopology Zb := ⟨rfl⟩
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro x
  have h := stabilizer_isOpen_of_isIntegral (K := ℚ) (L := Qb) (x : Qb)
  have e : (MulAction.stabilizer G x : Set G) = MulAction.stabilizer G (x : Qb) := by
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    constructor
    · intro hg; exact congrArg (fun y : Zb => (y : Qb)) hg
    · intro hg; exact NumberField.RingOfIntegers.ext hg
  rw [e]; exact h

theorem invariant : Algebra.IsInvariant ℤ Zb G := by
  constructor
  intro x hx
  have h1 : (x : Qb) ∈ (⊥ : IntermediateField ℚ Qb) :=
    (InfiniteGalois.mem_bot_iff_fixed (x : Qb)).2 fun f => congrArg (fun y : Zb => (y : Qb)) (hx f)
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 h1
  have h2 : IsIntegral ℤ q := by
    rw [← CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ Qb).injective, hq]
    exact x.2
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  refine ⟨n, NumberField.RingOfIntegers.ext ?_⟩
  rw [← hq, ← hn]
  simp

theorem under_l {l : ℕ} [Fact l.Prime] (P : Ideal Zb) [hP : P.IsMaximal] (hl : (l : Zb) ∈ P) :
    P.under ℤ = Ideal.span {(l : ℤ)} := by
  refine ((Int.ideal_span_isMaximal_of_prime l).eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_).symm
  rw [Ideal.span_le, Set.singleton_subset_iff]
  show algebraMap ℤ Zb (l : ℤ) ∈ P
  simpa using hl

theorem exists_max (l : ℕ) [Fact l.Prime] : ∃ Q : Ideal Zb, Q.IsMaximal ∧ (l : Zb) ∈ Q := by
  obtain ⟨Q, hQ, hQc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb)
    (Ideal.span {(l : ℤ)}) (by
      intro z hz
      rw [RingHom.mem_ker] at hz
      have : z = 0 := by
        have := congrArg (fun y : Zb => (y : Qb)) hz
        simpa using this
      simp [this])
  refine ⟨Q, hQ, ?_⟩
  have : (l : ℤ) ∈ Q.comap (algebraMap ℤ Zb) := hQc ▸ Ideal.subset_span rfl
  simpa using this

theorem trans {l : ℕ} [Fact l.Prime] (P Q : Ideal Zb) [P.IsMaximal] [Q.IsMaximal] (hP : (l : Zb) ∈ P)
    (hQ : (l : Zb) ∈ Q) : ∃ γ : G, Q = γ • P := by
  letI := dtop
  haveI : DiscreteTopology Zb := ⟨rfl⟩
  haveI := cont_smul
  haveI := invariant
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := ℤ) (G := G) P Q
    ((under_l P hP).trans (under_l Q hQ).symm)

theorem smul_max (γ : G) (Q : Ideal Zb) [hQ : Q.IsMaximal] : (γ • Q).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)

theorem smul_l {l : ℕ} (γ : G) (Q : Ideal Zb) (h : (l : Zb) ∈ Q) : (l : Zb) ∈ γ • Q := by
  have e : γ • (l : Zb) = l := NumberField.RingOfIntegers.ext (by
    show γ ((l : Zb) : Qb) = ((l : Zb) : Qb); simp)
  have := Ideal.smul_mem_pointwise_smul γ (l : Zb) Q h
  rwa [e] at this

theorem orbFin_holds : OrbitCosetFiniteness.OrbFin := by
  intro l _ L hL
  obtain ⟨n, δ, hδ⟩ := CosetFinitenessProof.cosFin_holds L hL
  obtain ⟨Q₀, hQ₀, hlQ₀⟩ := exists_max l
  refine ⟨n, fun w => δ w • Q₀, fun w => ⟨smul_max _ _, smul_l _ _ hlQ₀⟩, fun P hP hlP => ?_⟩
  obtain ⟨γ, hγ⟩ := trans Q₀ P hlQ₀ hlP
  obtain ⟨w, h, hh, rfl⟩ := hδ γ
  exact ⟨w, h, hh, by rw [hγ, mul_smul]⟩

end OrbitFinitenessProof
end FramedDeformation
end
end
