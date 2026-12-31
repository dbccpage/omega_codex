import Gln.Reciprocity.RegularWeight.RepresentationTheory.HighestWeight.AdjointCompatibility
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.IntegralModelLattice
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.LevelsAndLattices
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.SatakeHeckeRoots
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.InteriorBoundaryClasses
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
section
open Matrix
open scoped ComplexConjugate Kronecker
noncomputable section
namespace NonPolarizableAndCovers.J
namespace RationalRepDecomposition
open AutomorphicCohomology.AlgebraicSchurLemma AutomorphicCohomology.IsotypicTensorDecomposition AutomorphicCohomology.HighestWeightReduction AutomorphicCohomology.DecompositionBaseCase AutomorphicCohomology.DecompositionConsStep AutomorphicCohomology.DecompositionInduction AutomorphicCohomology.RationalRepDecomposition₂
variable {n d m : ℕ} {T T' : Type} [Fintype T] [Fintype T']

def IsPieceQ (R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ) (M : WeilDeligneTheory.Mat d ℂ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (X : T → HighestWeightModel n) (ε : κ ≃ ∀ τ, Fin (X τ).e) (p : Matrix κ (Fin d) ℂ)
    (s : Matrix (Fin d) κ ℂ), (∀ x, p * R x = tt X ε x * p) ∧ (∀ x, R x * s = s * tt X ε x) ∧ s * p = M ∧ p * s = 1

def PieceSumSubmonoid (R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ) : AddSubmonoid (WeilDeligneTheory.Mat d ℂ) := AddSubmonoid.closure {M | IsPieceQ R M}

theorem map_mem_pieceSumSubmonoid {R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ} {R' : (T' → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat m ℂ} (f : WeilDeligneTheory.Mat d ℂ →+ WeilDeligneTheory.Mat m ℂ)
    (hf : ∀ M, IsPieceQ R M → IsPieceQ R' (f M)) {M} (h : M ∈ PieceSumSubmonoid R) : f M ∈ PieceSumSubmonoid R' := by
  induction h using AddSubmonoid.closure_induction with
  | mem x hx => exact AddSubmonoid.subset_closure (hf x hx)
  | zero => simpa using (PieceSumSubmonoid R').zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (PieceSumSubmonoid R').add_mem hx hy

theorem mul_conjTranspose_mem_pieceSumSubmonoid {R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ} {R1 : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat m ℂ} {B : Matrix (Fin d) (Fin m) ℂ}
    (hB : Bᴴ * B = 1) (hr : ∀ x, R x * B = B * R1 x) (hl : ∀ x, Bᴴ * R x = R1 x * Bᴴ) (h : 1 ∈ PieceSumSubmonoid R1) : B * Bᴴ ∈ PieceSumSubmonoid R := by
  let f : WeilDeligneTheory.Mat m ℂ →+ WeilDeligneTheory.Mat d ℂ := { toFun := fun M => B * M * Bᴴ, map_zero' := by simp,
                                                                      map_add' := fun x y => by simp [Matrix.mul_add, Matrix.add_mul] }
  have := map_mem_pieceSumSubmonoid (R' := R) f ?_ h
  · simpa [f] using this
  rintro M ⟨κ, fi, de, X, ε, p, s, hp, hs, rfl, h1⟩
  refine ⟨κ, fi, de, X, ε, p * Bᴴ, B * s, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hl, ← Matrix.mul_assoc, hp, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, hr, Matrix.mul_assoc, hs, Matrix.mul_assoc]
  · simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, hB, Matrix.one_mul, h1]

theorem one_mem_pieceSumSubmonoid_of_irreducible_case (hirr : ∀ (d : ℕ) (R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ), Gd R → WeilDeligneTheory.Irred R → 1 ∈ PieceSumSubmonoid R) (d : ℕ) :
    ∀ R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ, Gd R → 1 ∈ PieceSumSubmonoid R := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro R hR
  by_cases i : WeilDeligneTheory.Irred R
  · exact hirr d R hR i
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : (1 : WeilDeligneTheory.Mat 0 ℂ) = 0 := Subsingleton.elim _ _
    rw [this]; exact (PieceSumSubmonoid R).zero_mem
  have : ∃ V : Submodule ℂ (Fin d → ℂ), (∀ g, ∀ v ∈ V, R g *ᵥ v ∈ V) ∧ V ≠ ⊥ ∧ V ≠ ⊤ := by
    by_contra hn
    push Not at hn
    exact i ⟨hd, fun V hV => by
      by_cases b : V = ⊥
      · exact .inl b
      · exact .inr (hn V hV b)⟩
  obtain ⟨V, hV, v0, vt⟩ := this
  obtain ⟨B, hB, hv⟩ := frame V
  obtain ⟨B2, hB2, hv2⟩ := frame (LinearMap.ker Bᴴ.mulVecLin)
  have hs : ∀ g u, ∃ w, R g *ᵥ (B *ᵥ u) = B *ᵥ w := fun g u => (hv _).1 (hV g _ ((hv _).2 ⟨u, rfl⟩))
  have hc := col_of R hB hs
  have hs2 : ∀ g u, ∃ w, R g *ᵥ (B2 *ᵥ u) = B2 *ᵥ w := fun g u => (hv2 _).1 (by
    have m : B2 *ᵥ u ∈ LinearMap.ker Bᴴ.mulVecLin := (hv2 _).2 ⟨u, rfl⟩
    simp only [LinearMap.mem_ker, mulVecLin_apply] at m ⊢
    rw [mulVec_mulVec, cmp_l hB hc hR.2, ← mulVec_mulVec, m, mulVec_zero])
  have hc2 := col_of R hB2 hs2
  have m1 : Module.finrank ℂ V < d := by simpa using Submodule.finrank_lt vt
  have m2 : Module.finrank ℂ (LinearMap.ker Bᴴ.mulVecLin) < d := by
    have : LinearMap.ker Bᴴ.mulVecLin ≠ ⊤ := fun z => v0 (by
      rw [Submodule.eq_bot_iff]
      intro v hv'
      obtain ⟨u, rfl⟩ := (hv v).1 hv'
      have : B *ᵥ u ∈ LinearMap.ker Bᴴ.mulVecLin := z ▸ Submodule.mem_top
      simp only [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, hB, one_mulVec] at this
      simp [this])
    simpa using Submodule.finrank_lt this
  have a1 := mul_conjTranspose_mem_pieceSumSubmonoid hB (cmp_r hB hc) (cmp_l hB hc hR.2) (ih _ m1 (cmp R hB hc) (good_compression hR hB hc))
  have a2 := mul_conjTranspose_mem_pieceSumSubmonoid hB2 (cmp_r hB2 hc2) (cmp_l hB2 hc2 hR.2) (ih _ m2 (cmp R hB2 hc2) (good_compression hR hB2 hc2))
  have z : B2ᴴ * B = 0 := by
    have : Bᴴ * B2 = 0 := Matrix.mulVec_injective (funext fun u => by
      have m : B2 *ᵥ u ∈ LinearMap.ker Bᴴ.mulVecLin := (hv2 _).2 ⟨u, rfl⟩
      simp only [LinearMap.mem_ker, mulVecLin_apply] at m
      rw [← mulVec_mulVec, m, zero_mulVec])
    simpa [conjTranspose_mul] using congrArg conjTranspose this
  have sum : B * Bᴴ + B2 * B2ᴴ = 1 := Matrix.mulVec_injective (funext fun v => by
    have w : v - B *ᵥ (Bᴴ *ᵥ v) ∈ LinearMap.ker Bᴴ.mulVecLin := by
      simp only [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub]
      rw [mulVec_mulVec (Bᴴ *ᵥ v) Bᴴ B, hB, one_mulVec, sub_self]
    obtain ⟨u, hu⟩ := (hv2 _).1 w
    have e : v = B *ᵥ (Bᴴ *ᵥ v) + B2 *ᵥ u := by rw [← hu]; abel
    have e2 : B2ᴴ *ᵥ v = u := by
      conv_lhs => rw [e]
      rw [mulVec_add, mulVec_mulVec (Bᴴ *ᵥ v) B2ᴴ B, z, zero_mulVec, mulVec_mulVec u B2ᴴ B2, hB2, one_mulVec, zero_add]
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e2, one_mulVec, ← e])
  rw [← sum]
  exact (PieceSumSubmonoid R).add_mem a1 a2

theorem one_mem_pieceSumSubmonoid_of_isEmpty [IsEmpty T] (R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ) : 1 ∈ PieceSumSubmonoid R := by
  have r1 : ∀ x, R x = 1 := fun x => by rw [Subsingleton.elim x 1, map_one]
  have e : (1 : WeilDeligneTheory.Mat d ℂ) = ∑ i, Matrix.single i i (1 : ℂ) := by
    ext a b
    rw [Matrix.sum_apply, Finset.sum_eq_single a]
    · by_cases h : a = b <;> simp [Matrix.one_apply, Matrix.single_apply, h]
    · intro c _ hc
      simp [Matrix.single_apply, hc]
    · simp
  rw [e]
  refine AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.subset_closure ?_
  let X : T → HighestWeightModel n := fun τ => isEmptyElim τ
  have tt1 : ∀ (ε : Unit ≃ ∀ τ, Fin (X τ).e) x, tt X ε x = 1 := fun ε x => by
    ext a b
    simp [tt]
  refine ⟨Unit, inferInstance, inferInstance, X, Equiv.ofUnique _ _, of fun _ j => if j = i then 1 else 0,
    of fun j _ => if j = i then 1 else 0, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · rw [r1, tt1, Matrix.mul_one, Matrix.one_mul]
  · rw [r1, tt1, Matrix.mul_one, Matrix.one_mul]
  · ext a b
    rw [Matrix.mul_apply]
    by_cases h : a = i <;> by_cases h' : b = i <;> simp [Matrix.single_apply, h, h', eq_comm (a := i)]
  · ext a b
    simp [Matrix.mul_apply]

end RationalRepDecomposition
end NonPolarizableAndCovers.J
end
end
section
open Matrix
open scoped ComplexConjugate Kronecker
noncomputable section
namespace NonPolarizableAndCovers.J
namespace DecompositionFactorInduction
open AutomorphicCohomology.AlgebraicSchurLemma AutomorphicCohomology.IsotypicTensorDecomposition AutomorphicCohomology.HighestWeightReduction AutomorphicCohomology.DecompositionBaseCase AutomorphicCohomology.DecompositionConsStep AutomorphicCohomology.DecompositionInduction AutomorphicCohomology.RationalRepDecomposition₂ NonPolarizableAndCovers.J.RationalRepDecomposition
variable {n d m : ℕ} {T T' : Type} [Fintype T] [Fintype T']

theorem one_mem_decomp_of_equiv (e : T ≃ T') (ih : ∀ (d : ℕ) (R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ), Gd R → 1 ∈ PieceSumSubmonoid R) (d : ℕ)
    (R : (T' → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ) (hR : Gd R) : 1 ∈ PieceSumSubmonoid R := by
  let pl : (T → GL (Fin n) ℂ) →* (T' → GL (Fin n) ℂ) :=
    { toFun := fun x τ => x (e.symm τ), map_one' := rfl, map_mul' := fun _ _ => rfl }
  have ps : ∀ τ g, pl (sg τ g) = sg (e τ) g := fun τ g => by
    funext τ'
    by_cases h : τ' = e τ
    · subst h
      simp [pl, singleFactor_same]
    · rw [factorEmbedding_apply_of_ne h, show pl (sg τ g) τ' = sg τ g (e.symm τ') from rfl, factorEmbedding_apply_of_ne]
      exact fun z => h (by rw [← z]; simp)
  have gd : Gd (R.comp pl) := ⟨fun τ => by
    have : (R.comp pl).comp (sg τ) = R.comp (sg (e τ)) := MonoidHom.ext fun g => by
      simp only [MonoidHom.comp_apply, ps]
    rw [this]; exact hR.1 _, fun x => hR.2 (pl x)⟩
  have := map_mem_pieceSumSubmonoid (R' := R) (AddMonoidHom.id _) ?_ (ih d _ gd)
  · simpa using this
  rintro M ⟨κ, fi, de, X, ε, p, s, hp, hs, rfl, h1⟩
  have px : ∀ x : T' → GL (Fin n) ℂ, pl (fun τ => x (e τ)) = x := fun x => by
    funext τ
    simp [pl]
  have te : ∀ x : T' → GL (Fin n) ℂ, tt X ε (fun τ => x (e τ)) =
      tt (fun τ' => X (e.symm τ')) (ε.trans (Equiv.piCongrLeft (fun τ => Fin (X τ).e) e.symm).symm) x := fun x => by
    ext a b
    simp only [tt, of_apply]
    rw [← Equiv.prod_comp e.symm]
    refine Finset.prod_congr rfl fun τ' _ => ?_
    simp [Equiv.piCongrLeft_symm_apply]
  refine ⟨κ, fi, de, _, ε.trans (Equiv.piCongrLeft (fun τ => Fin (X τ).e) e.symm).symm, p, s, fun x => ?_, fun x => ?_, rfl, h1⟩
  · have := hp fun τ => x (e τ)
    rwa [MonoidHom.comp_apply, px, te] at this
  · have := hs fun τ => x (e τ)
    rwa [MonoidHom.comp_apply, px, te] at this

theorem one_mem_pieceSumSubmonoid_option (ih : ∀ (d : ℕ) (R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ), Gd R → 1 ∈ PieceSumSubmonoid R) (d : ℕ)
    (R : (Option T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ) (hR : Gd R) (hI : WeilDeligneTheory.Irred R) : 1 ∈ PieceSumSubmonoid R := by
  have h0 : ∀ g, (R.comp (sg none)) (UnitaryTraceComparison.dgI g) = ((R.comp (sg none)) g)ᴴ := fun g => by
    simp only [MonoidHom.comp_apply, ← star_singleFactor_none]
    exact hR.2 _
  have hr : ∀ y, (R.comp ex) (st y) = ((R.comp ex) y)ᴴ := fun y => by
    simp only [MonoidHom.comp_apply, ← st_ex]
    exact hR.2 _
  have hcm : ∀ g y, (R.comp (sg none)) g * (R.comp ex) y = (R.comp ex) y * (R.comp (sg none)) g := fun g y => by
    simp only [MonoidHom.comp_apply, ← map_mul, comm_x]
  have hRx : ∀ x, R x = (R.comp (sg none)) (x none) * (R.comp ex) fun t => x (some t) := fun x => by
    simp only [MonoidHom.comp_apply, ← map_mul, ← dec_x]
  obtain ⟨e, m, a, ξ, Q, Z, an, hw, q1, q2, hZ, hZc, hQ0, hQr⟩ := iso (Rr := R.comp ex) hI.1 (hR.1 none) h0 hcm fun V h1 h2 =>
    hI.2 V fun x v hv => by
      rw [hRx x, ← mulVec_mulVec]
      exact h1 _ _ (h2 _ _ hv)
  let S := cmp (R.comp ex) hZ hZc
  have gS : Gd S := ⟨fun t => alg_cmp (ξ := R.comp (sg (some t))) (ξ' := S.comp (sg t)) Zᴴ Z (fun g => by
    show Zᴴ * R (ex (sg t g)) * Z = _
    rw [extend_singleFactor]; rfl) (hR.1 (some t)), fun x => cmp_st (st := st) hZ hZc hr x⟩
  have hS := ih m S gS
  have kx : ∀ g y, ((ξ g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ S y)) = ξ g ⊗ₖ S y := fun g y => by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hQx : ∀ x, R x * Q = Q * (ξ (x none) ⊗ₖ (S fun t => x (some t)) : Matrix (Fin e × Fin m) (Fin e × Fin m) ℂ) := fun x => by
    rw [hRx, Matrix.mul_assoc, hQr, ← Matrix.mul_assoc, hQ0, Matrix.mul_assoc]
    congr 1
    exact kx _ _
  have hQl : ∀ x, Qᴴ * R x = (ξ (x none) ⊗ₖ (S fun t => x (some t)) : Matrix (Fin e × Fin m) (Fin e × Fin m) ℂ) * Qᴴ := fun x => by
    calc Qᴴ * R x = Qᴴ * R x * (Q * Qᴴ) := by rw [q2, Matrix.mul_one]
      _ = Qᴴ * (R x * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQx, ← Matrix.mul_assoc, q1, Matrix.one_mul]
  let f : WeilDeligneTheory.Mat m ℂ →+ WeilDeligneTheory.Mat d ℂ :=
    { toFun := fun M => Q * ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ M) * Qᴴ
      map_zero' := by simp
      map_add' := fun x y => by simp [Matrix.mul_add, Matrix.add_mul, Matrix.kronecker_add] }
  have f1 : f 1 = 1 := by
    show Q * ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Qᴴ = 1
    rw [one_kronecker_one, Matrix.mul_one]
    exact q2
  rw [← f1]
  refine map_mem_pieceSumSubmonoid (R' := R) f ?_ hS
  rintro M ⟨κ, fi, de, X, ε, p, s, hp, hs, rfl, h1⟩
  let Y : HighestWeightModel n := ⟨a, e, ξ, an, hw⟩
  refine ⟨Fin e × κ, inferInstance, inferInstance, cons Y X, consIndexEquiv Y X ε, ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ p) * Qᴴ,
    Q * ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ s), fun x => ?_, fun x => ?_, ?_, ?_⟩
  · rw [tt_cons, Matrix.mul_assoc, hQl, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    show ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ p) * (ξ (x none) ⊗ₖ S _) = (ξ (x none) ⊗ₖ tt X ε _) * ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ p)
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hp, Matrix.one_mul, Matrix.mul_one]
  · rw [tt_cons, ← Matrix.mul_assoc, hQx, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    show (ξ (x none) ⊗ₖ S _) * ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ s) = ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ s) * (ξ (x none) ⊗ₖ tt X ε _)
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hs, Matrix.one_mul, Matrix.mul_one]
  · show Q * ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ s) * (((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ p) * Qᴴ) = Q * ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ (s * p)) * Qᴴ
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Q, ← mul_kronecker_mul, Matrix.one_mul]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, q1, Matrix.one_mul, ← mul_kronecker_mul, Matrix.one_mul, h1, one_kronecker_one]

theorem one_mem_pieceSumSubmonoid_of_gd (T : Type) [Fintype T] : ∀ (d : ℕ) (R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ), Gd R → 1 ∈ PieceSumSubmonoid R := by
  refine Fintype.induction_empty_option (P := fun T _ => ∀ (d : ℕ) (R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ), Gd R → 1 ∈ PieceSumSubmonoid R) ?_ ?_ ?_ T
  · intro α β _ e h
    letI : Fintype α := Fintype.ofEquiv β e.symm
    exact one_mem_decomp_of_equiv e h
  · exact fun d R _ => one_mem_pieceSumSubmonoid_of_isEmpty R
  · intro α _ ih d
    exact one_mem_pieceSumSubmonoid_of_irreducible_case (fun d R h i => one_mem_pieceSumSubmonoid_option ih d R h i) d

theorem one_mem_pieceSumSubmonoid_of_rational {R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ} (h : IsRationalProductRep R) : 1 ∈ PieceSumSubmonoid R := by
  let ρ : (T → LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n) →* WeilDeligneTheory.Mat d ℂ :=
    { toFun := fun k => R fun τ => (k τ).1, map_one' := map_one R, map_mul' := fun x y => by rw [← map_mul]; rfl }
  obtain ⟨C, C', h1, h2, hu⟩ := AutomorphicCohomology.WeylUnitaryTrick.ex_P (ρ := ρ) (continuous_rationalRep_on_compact h)
  let R1 := conjugateRepresentation₂ R h1 h2
  have a1 : ∀ τ, UnitaryTraceComparison.Wt.Alg (R1.comp (sg τ)) := fun τ =>
    alg_cmp (ξ := R.comp (sg τ)) (ξ' := R1.comp (sg τ)) C C' (fun g => rfl) (algebraic_comp_singleFactor h τ)
  have u1 : ∀ τ, ∀ k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n), ((R1.comp (sg τ)) k)ᴴ * (R1.comp (sg τ)) k = 1 := fun τ k hk => by
    classical
    have := hu (Pi.mulSingle τ ⟨k, hk⟩)
    have e : ρ (Pi.mulSingle τ ⟨k, hk⟩) = R (sg τ k) := by
      show R _ = R _
      congr 1
      funext t
      by_cases ht : t = τ
      · subst ht; simp [singleFactor_same]
      · simp [factorEmbedding_apply_of_ne ht, ht]
    rwa [e] at this
  have g1 : Gd R1 := ⟨a1, st_all fun τ g => AutomorphicCohomology.UnitaryStarCompatibility.star_of_unit (ξ := R1.comp (sg τ)) (a1 τ) (u1 τ) g⟩
  have hD := one_mem_pieceSumSubmonoid_of_gd T d R1 g1
  let f : WeilDeligneTheory.Mat d ℂ →+ WeilDeligneTheory.Mat d ℂ := { toFun := fun M => C' * M * C, map_zero' := by simp,
                                                                      map_add' := fun x y => by simp [Matrix.mul_add, Matrix.add_mul] }
  have f1 : f 1 = 1 := by
    show C' * 1 * C = 1
    rw [Matrix.mul_one, h2]
  rw [← f1]
  refine map_mem_pieceSumSubmonoid (R' := R) f ?_ hD
  rintro M ⟨κ, fi, de, X, ε, p, s, hp, hs, rfl, hps⟩
  have r1 : ∀ x, R1 x * C = C * R x := fun x => by
    show C * R x * C' * C = _
    rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  have r2 : ∀ x, C' * R1 x = R x * C' := fun x => by
    show C' * (C * R x * C') = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  refine ⟨κ, fi, de, X, ε, p * C, C' * s, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← r1, ← Matrix.mul_assoc, hp, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, ← r2, Matrix.mul_assoc, hs, Matrix.mul_assoc]
  · show C' * s * (p * C) = C' * (s * p) * C
    simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, h1, Matrix.one_mul, hps]

end DecompositionFactorInduction
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Kronecker Classical
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace HighestWeightSplitting
open AutomorphicCohomology.HighestWeightReduction AutomorphicCohomology.RationalRepDecomposition₂ AutomorphicCohomology.TensorUniformDenominator AutomorphicCohomology.TensorEntries AutomorphicCohomology.EmbeddingBijection NonPolarizableAndCovers.J.RationalRepDecomposition NonPolarizableAndCovers.J.DecompositionFactorInduction
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ}

theorem tt_eq_Rl (X : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → HighestWeightModel N) {κ : Type} (ε : κ ≃ ∀ t, Fin (X t).e) (x : (E →+* ℂ) → GL (Fin N) ℂ) (a b : κ) :
    tt X ε (fun t => x (eT E t)) a b = EmbeddingProductRep (wOf X) x (eta X (ε a)) (eta X (ε b)) := by
  simp only [tt, of_apply, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  rfl

theorem pieceQ {δ : Type} [Fintype δ] [DecidableEq δ] {d : ℕ} (ν : δ ≃ Fin d) (R0 : ((E →+* ℂ) → GL (Fin N) ℂ) →* Matrix δ δ ℂ)
    (Rf : (AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) →* WeilDeligneTheory.Mat d ℂ)
    (hRf : ∀ x : (E →+* ℂ) → GL (Fin N) ℂ, Rf (fun t => x (eT E t)) = (R0 x).submatrix ν.symm ν.symm) {M : WeilDeligneTheory.Mat d ℂ}
    (hM : IsPieceQ Rf M) : ∃ (l : AutomorphicCohomology.GeneralLinearWeight E N) (p : Matrix l.δ δ ℂ) (s : Matrix δ l.δ ℂ), s * p = M.submatrix ν ν ∧ p * s = 1 ∧
      (∀ x, p * R0 x = EmbeddingProductRep l x * p) ∧ ∀ x, R0 x * s = s * EmbeddingProductRep l x := by
  obtain ⟨κ, fi, de, X, ε, p, s, hp, hs, rfl, h1⟩ := hM
  let ε' : κ ≃ (wOf X).δ := ε.trans (eta X)
  have ea : ∀ c, eta X (ε (ε'.symm c)) = c := fun c => ε'.apply_symm_apply c
  have te : ∀ x, EmbeddingProductRep (wOf X) x = (tt X ε (fun t => x (eT E t))).submatrix ε'.symm ε'.symm := fun x => by
    ext a b
    rw [submatrix_apply, tt_eq_Rl, ea, ea]
  have eR : ∀ x, R0 x = ((R0 x).submatrix ν.symm ν.symm).submatrix ν ν := fun x => by
    rw [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  refine ⟨wOf X, p.submatrix ε'.symm ν, s.submatrix ν ε'.symm, ?_, ?_, fun x => ?_, fun x => ?_⟩
  · rw [submatrix_mul_equiv]
  · rw [submatrix_mul_equiv, h1, submatrix_one_equiv]
  · rw [eR x, submatrix_mul_equiv, ← hRf, hp, te, submatrix_mul_equiv]
  · rw [eR x, submatrix_mul_equiv, ← hRf, hs, te, submatrix_mul_equiv]

theorem exists_highestWeight_splitting {δ : Type} [Fintype δ] [DecidableEq δ] (R0 : ((E →+* ℂ) → GL (Fin N) ℂ) →* Matrix δ δ ℂ) (m : ℕ)
    (P : δ → δ → MvPolynomial ((E →+* ℂ) × Fin N × Fin N) ℂ)
    (hP : ∀ x i j, R0 x i j * (∏ τ, (x τ).val.det) ^ m = MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) (P i j)) :
    ∃ (r : ℕ) (l : Fin r → AutomorphicCohomology.GeneralLinearWeight E N) (p : ∀ j, Matrix (l j).δ δ ℂ) (s : ∀ j, Matrix δ (l j).δ ℂ), ∑ j, s j * p j = 1 ∧
      ∀ j, p j * s j = 1 ∧ (∀ x, p j * R0 x = EmbeddingProductRep (l j) x * p j) ∧ ∀ x, R0 x * s j = s j * EmbeddingProductRep (l j) x := by
  let ν := Fintype.equivFin δ
  let pl : (AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) →* ((E →+* ℂ) → GL (Fin N) ℂ) :=
    { toFun := fun x τ => x ((eT E).symm τ), map_one' := rfl, map_mul' := fun _ _ => rfl }
  let Rf : (AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) →* WeilDeligneTheory.Mat (Fintype.card δ) ℂ :=
    { toFun := fun x => (R0 (pl x)).submatrix ν.symm ν.symm
      map_one' := by rw [map_one, map_one, Matrix.submatrix_one_equiv]
      map_mul' := fun x y => by rw [map_mul, map_mul, Matrix.submatrix_mul_equiv] }
  have pR : IsRationalProductRep Rf := ⟨m, fun p q => MvPolynomial.rename (fun z => ((eT E).symm z.1, z.2)) (P (ν.symm p) (ν.symm q)), fun x p q => by
    have := hP (pl x) (ν.symm p) (ν.symm q)
    rw [MvPolynomial.eval_rename]
    rw [show ∏ τ, (pl x τ).val.det = ∏ t, (x t).val.det from Equiv.prod_comp (eT E).symm fun t => (x t).val.det] at this
    exact this⟩
  have hRf : ∀ x : (E →+* ℂ) → GL (Fin N) ℂ, Rf (fun t => x (eT E t)) = (R0 x).submatrix ν.symm ν.symm := fun x => by
    have : pl (fun t => x (eT E t)) = x := by
      funext τ
      show x (eT E ((eT E).symm τ)) = x τ
      rw [Equiv.apply_symm_apply]
    show (R0 (pl _)).submatrix _ _ = _
    rw [this]
  obtain ⟨L, hL, hsum⟩ := AddSubmonoid.exists_list_of_mem_closure (one_mem_pieceSumSubmonoid_of_rational pR)
  have hj : ∀ j : Fin L.length, IsPieceQ Rf (L.get j) := fun j => hL _ (List.get_mem _ _)
  choose l p s h1 h2 h3 h4 using fun j => pieceQ ν R0 Rf hRf (hj j)
  refine ⟨L.length, l, p, s, ?_, fun j => ⟨h2 j, h3 j, h4 j⟩⟩
  have e1 : ∑ j, L.get j = 1 := by rw [← List.sum_ofFn, List.ofFn_get, hsum]
  simp only [h1]
  ext a b
  have := congrFun (congrFun e1 (ν a)) (ν b)
  rw [Matrix.sum_apply] at this ⊢
  simpa [Matrix.one_apply] using this

end HighestWeightSplitting
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Kronecker Classical
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace ZeroHighestWeight
open AutomorphicCohomology.TensorUniformDenominator AutomorphicCohomology.TensorEntries AutomorphicCohomology.EmbeddingBijection
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ}

def diagonalTwoAt (k : Fin N) : GL (Fin N) ℂ :=
  ⟨diagonal (Function.update 1 k 2), diagonal (Function.update 1 k (1 / 2)), by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext j
    by_cases h : j = k
    · subst h; simp
    · simp [Function.update_of_ne h], by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext j
    by_cases h : j = k
    · subst h; simp
    · simp [Function.update_of_ne h]⟩

theorem highestWeight_eq_zero_of_trivial {a : Fin N → ℤ} {d : ℕ} {ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ} (hw : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (h : ∀ g, ξ g = 1) : a = 0 := by
  obtain ⟨v, hv, hb⟩ := hw.2.2
  funext k
  have e := hb (diagonalTwoAt k) (blockTriangular_diagonal _)
  rw [h, one_mulVec] at e
  have hc : (∏ i, (diagonalTwoAt k).val i i ^ a i) = 1 := by
    by_contra hne
    have : (1 - ∏ i, (diagonalTwoAt k).val i i ^ a i) • v = 0 := by rw [sub_smul, one_smul, ← e, sub_self]
    exact hv ((smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hne)))
  have hp : (∏ i, (diagonalTwoAt k).val i i ^ a i) = (2 : ℂ) ^ a k := by
    rw [Finset.prod_eq_single k]
    · simp [diagonalTwoAt]
    · intro j _ hj; simp [diagonalTwoAt, Function.update_of_ne hj]
    · simp
  rw [hp] at hc
  have h3 : (2 : ℝ) ^ a k = 1 := by
    have := congrArg norm hc
    rw [norm_zpow, norm_one] at this
    simpa using this
  exact (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).1 h3

theorem update_eq_update_iff_eq {α : Type} [DecidableEq α] {β : α → Type} [∀ i, DecidableEq (β i)] (z : ∀ i, β i) (i : α) (c c' : β i) :
    Function.update z i c = Function.update z i c' ↔ c = c' := (Function.update_injective z i).eq_iff

theorem xi_triv (l : AutomorphicCohomology.GeneralLinearWeight E N) (i : AutomorphicRepresentationsGL.CP E) (h : ∀ g, EmbeddingProductRep l (Pi.mulSingle (AutomorphicRepresentationsGL.coE i) g) = 1) (g : GL (Fin N) ℂ) :
    l.ξ i g = 1 := by
  have ne1 : ∀ i', ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i') ≠ AutomorphicRepresentationsGL.coE i := fun i' e => by
    have := (eT E).injective (a₁ := .inr i') (a₂ := .inl i) e
    cases this
  have ne2 : ∀ i', i' ≠ i → AutomorphicRepresentationsGL.coE i' ≠ AutomorphicRepresentationsGL.coE i := fun i' hi e =>
    hi (Sum.inl_injective ((eT E).injective (a₁ := .inl i') (a₂ := .inl i) e))
  have z1 : ∀ i', Nonempty (Fin (l.d i')) := fun i' => ⟨⟨0, (l.hw i').2.1.1⟩⟩
  have z2 : ∀ i', Nonempty (Fin (l.d' i')) := fun i' => ⟨⟨0, (l.hw' i').2.1.1⟩⟩
  let z : l.δ := fun i' => (Classical.arbitrary _, Classical.arbitrary _)
  ext c c'
  have := congrFun (congrFun (h g) (Function.update z i (c, (z i).2))) (Function.update z i (c', (z i).2))
  simp only [EmbeddingProductRep, MonoidHom.coe_mk, OneHom.coe_mk, tn, of_apply] at this
  rw [Finset.prod_eq_single i] at this
  · rw [Function.update_self, Function.update_self, kroneckerMap_apply, Pi.mulSingle_eq_same,
      Pi.mulSingle_eq_of_ne (ne1 i), map_one, one_apply_eq, mul_one] at this
    rw [this, one_apply, one_apply]
    simp only [update_eq_update_iff_eq, Prod.mk.injEq, and_true]
  · intro j _ hj
    rw [Function.update_of_ne hj, Function.update_of_ne hj, kroneckerMap_apply, Pi.mulSingle_eq_of_ne (ne2 j hj),
      Pi.mulSingle_eq_of_ne (ne1 j), map_one, map_one, one_apply_eq, one_apply_eq, mul_one]
  · simp

theorem xi'_triv (l : AutomorphicCohomology.GeneralLinearWeight E N) (i : AutomorphicRepresentationsGL.CP E) (h : ∀ g, EmbeddingProductRep l (Pi.mulSingle (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) g) = 1)
    (g : GL (Fin N) ℂ) : l.ξ' i g = 1 := by
  have ne1 : ∀ i', AutomorphicRepresentationsGL.coE i' ≠ ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) := fun i' e => by
    have := (eT E).injective (a₁ := .inl i') (a₂ := .inr i) e
    cases this
  have ne2 : ∀ i', i' ≠ i → ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i') ≠ ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) := fun i' hi e =>
    hi (Sum.inr_injective ((eT E).injective (a₁ := .inr i') (a₂ := .inr i) e))
  have z1 : ∀ i', Nonempty (Fin (l.d i')) := fun i' => ⟨⟨0, (l.hw i').2.1.1⟩⟩
  have z2 : ∀ i', Nonempty (Fin (l.d' i')) := fun i' => ⟨⟨0, (l.hw' i').2.1.1⟩⟩
  let z : l.δ := fun i' => (Classical.arbitrary _, Classical.arbitrary _)
  ext c c'
  have := congrFun (congrFun (h g) (Function.update z i ((z i).1, c))) (Function.update z i ((z i).1, c'))
  simp only [EmbeddingProductRep, MonoidHom.coe_mk, OneHom.coe_mk, tn, of_apply] at this
  rw [Finset.prod_eq_single i] at this
  · rw [Function.update_self, Function.update_self, kroneckerMap_apply, Pi.mulSingle_eq_same,
      Pi.mulSingle_eq_of_ne (ne1 i), map_one, one_apply_eq, one_mul] at this
    rw [this, one_apply, one_apply]
    simp only [update_eq_update_iff_eq, Prod.mk.injEq, true_and]
  · intro j _ hj
    rw [Function.update_of_ne hj, Function.update_of_ne hj, kroneckerMap_apply, Pi.mulSingle_eq_of_ne (ne1 j),
      Pi.mulSingle_eq_of_ne (ne2 j hj), map_one, map_one, one_apply_eq, one_apply_eq, mul_one]
  · simp

theorem wt_zero (l : AutomorphicCohomology.GeneralLinearWeight E N) (τ : E →+* ℂ) (h : ∀ g, EmbeddingProductRep l (Pi.mulSingle τ g) = 1) : l.a τ = 0 := by
  obtain ⟨t, rfl⟩ := (eT E).surjective τ
  cases t with
  | inl i => exact highestWeight_eq_zero_of_trivial (l.hw i) (xi_triv l i h)
  | inr i => exact highestWeight_eq_zero_of_trivial (l.hw' i) (xi'_triv l i h)

end ZeroHighestWeight
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Kronecker Classical
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace RationalMatrixCoefficients
open AutomorphicCohomology.TensorUniformDenominator AutomorphicCohomology.TensorEntries AutomorphicCohomology.EmbeddingBijection
variable {T : Type} [Fintype T] {n : ℕ}

theorem rat_add {f g : (T → GL (Fin n) ℂ) → ℂ} (hf : Rat f) (hg : Rat g) : Rat fun x => f x + g x := by
  obtain ⟨m, P, e⟩ := hf
  obtain ⟨m', P', e'⟩ := hg
  refine ⟨m + m', P * (∏ τ, DeterminantPolynomialAt τ) ^ m' + P' * (∏ τ, DeterminantPolynomialAt τ) ^ m, fun x => ?_⟩
  have a1 := Rat.bump e m' x
  have a2 := Rat.bump e' m x
  rw [add_comm m' m] at a2
  rw [map_add, ← a1, ← a2]; ring

theorem rational_const_mul (c : ℂ) {f : (T → GL (Fin n) ℂ) → ℂ} (hf : Rat f) : Rat fun x => c * f x := by
  obtain ⟨m, P, e⟩ := hf
  refine ⟨m, MvPolynomial.C c * P, fun x => ?_⟩
  rw [map_mul, MvPolynomial.eval_C, ← e]; ring

theorem rat_sum {J : Type} (s : Finset J) {f : J → (T → GL (Fin n) ℂ) → ℂ} (h : ∀ j ∈ s, Rat (f j)) :
    Rat fun x => ∑ j ∈ s, f j x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, fun x => by simp⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact rat_add (h a (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem rat_conj {κ ν : Type} [Fintype κ] (R : (T → GL (Fin n) ℂ) → Matrix κ κ ℂ) (hR : ∀ a b, Rat fun x => R x a b)
    (A : Matrix ν κ ℂ) (B : Matrix κ ν ℂ) (i j : ν) : Rat fun x => (A * R x * B) i j := by
  simp only [Matrix.mul_apply]
  refine rat_sum _ fun b _ => ?_
  have : Rat fun x => ∑ a, A i a * R x a b := rat_sum _ fun a _ => rational_const_mul _ (hR a b)
  simpa [mul_comm] using rational_const_mul (B b j) this

end RationalMatrixCoefficients
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Kronecker Classical
open NumberField Matrix
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLq)
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace ComplexPointsLatticePiece
open AutomorphicCohomology.TensorUniformDenominator AutomorphicCohomology.TensorEntries AutomorphicCohomology.EmbeddingBijection NonPolarizableAndCovers.J.IntegralModelStableLattice NonPolarizableAndCovers.J.IntegralModelOfSummand NonPolarizableAndCovers.J.ZeroHighestWeight NonPolarizableAndCovers.J.RationalMatrixCoefficients
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {n : ℕ}

def complexPointsHomOf (F : CharactersWithLocalConditions.Fld) [NumberField F] (n : ℕ) : GLq F n →* ((F →+* ℂ) → GL (Fin n) ℂ) :=
  MonoidHom.pi fun τ => Matrix.GeneralLinearGroup.map τ

theorem complexPointsHomOf_apply (γ : GLq F n) : complexPointsHomOf F n γ = cpt γ := rfl

theorem Rl_cpt_eq_ent (l : AutomorphicCohomology.GeneralLinearWeight F n) (γ : GLq F n) :
    EmbeddingProductRep l (cpt γ) = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) := by
  rw [weight_entries_eq_piKronecker]
  show tn _ = tn _
  congr 1

theorem map_lift {α β : Type} (M : Matrix α β (Ol p)) (ι : Ql p ≃+* ℂ) :
    M.map (fun o => ι (o : Ql p)) = (liftQ M).map ι := by
  rw [liftQ, Matrix.map_map]; rfl

theorem back_lift {α β : Type} (M : Matrix α β (Ol p)) (ι : Ql p ≃+* ℂ) :
    (M.map (fun o => ι (o : Ql p))).map ι.symm = liftQ M := by
  rw [Matrix.map_map]
  ext a b
  simp [liftQ]

def matrixMapIotaSymm (ι : Ql p ≃+* ℂ) {α β : Type} (M : Matrix α β ℂ) : Matrix α β (Ql p) := M.map ι.symm

theorem matrixMapIotaSymm_mul (ι : Ql p ≃+* ℂ) {α β γ : Type} [Fintype β] (M : Matrix α β ℂ) (N : Matrix β γ ℂ) :
    matrixMapIotaSymm ι (M * N) = matrixMapIotaSymm ι M * matrixMapIotaSymm ι N := Matrix.map_mul (f := ι.symm.toRingHom)

theorem matrixMapIotaSymm_one (ι : Ql p ≃+* ℂ) {α : Type} [DecidableEq α] : matrixMapIotaSymm ι (1 : Matrix α α ℂ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem fwd_mul (ι : Ql p ≃+* ℂ) {α β γ : Type} [Fintype β] (M : Matrix α β (Ql p)) (N : Matrix β γ (Ql p)) :
    (M * N).map ι = M.map ι * N.map ι := Matrix.map_mul (f := ι.toRingHom)

theorem fwd_back (ι : Ql p ≃+* ℂ) {α β : Type} (M : Matrix α β ℂ) : (matrixMapIotaSymm ι M).map ι = M := by
  ext a b; simp [matrixMapIotaSymm]

theorem Rl_eq_mul_mul_of_intertwining {δ : Type} [Fintype δ] {R0 : ((F →+* ℂ) → GL (Fin n) ℂ) →* Matrix δ δ ℂ} {l : AutomorphicCohomology.GeneralLinearWeight F n}
    {ps : Matrix l.δ δ ℂ} {ss : Matrix δ l.δ ℂ} (h1 : ps * ss = 1) (hp : ∀ x, ps * R0 x = EmbeddingProductRep l x * ps) (x) :
    EmbeddingProductRep l x = ps * R0 x * ss := by
  rw [hp, Matrix.mul_assoc, h1, Matrix.mul_one]

theorem lat_piece (ι : Ql p ≃+* ℂ) {Γ : Subgroup (GLq F n)} {δ : Type} [Fintype δ] [DecidableEq δ]
    (W : Γ →* Matrix δ δ (Ol p)) (R0 : ((F →+* ℂ) → GL (Fin n) ℂ) →* Matrix δ δ ℂ)
    (hW : ∀ γ : Γ, (W γ).map (fun o => ι (o : Ql p)) = R0 (cpt γ.1))
    (l : AutomorphicCohomology.GeneralLinearWeight F n) (ps : Matrix l.δ δ ℂ) (ss : Matrix δ l.δ ℂ) (h1 : ps * ss = 1)
    (hp : ∀ x, ps * R0 x = EmbeddingProductRep l x * ps) (hs : ∀ x, R0 x * ss = ss * EmbeddingProductRep l x) :
    ∃ (V : Γ →* Matrix (Fin (Fintype.card l.δ)) (Fin (Fintype.card l.δ)) (Ol p)) (X : Matrix (Fin (Fintype.card l.δ)) δ (Ol p))
      (Bm : Matrix l.δ (Fin (Fintype.card l.δ)) (Ql p)) (Bi : Matrix (Fin (Fintype.card l.δ)) l.δ (Ql p)),
      Bm * Bi = 1 ∧ Bi * Bm = 1 ∧ (∀ γ, liftQ (V γ) = Bi * matrixMapIotaSymm ι (EmbeddingProductRep l (cpt γ.1)) * Bm) ∧ (∀ γ, X * W γ = V γ * X) ∧
      (∀ γ, liftQ (W γ) * (matrixMapIotaSymm ι ss * Bm) = matrixMapIotaSymm ι ss * Bm * liftQ (V γ)) ∧
      matrixMapIotaSymm ι ss * Bm * liftQ X = matrixMapIotaSymm ι (ss * ps) := by
  let T : Γ →* Matrix l.δ l.δ (Ql p) :=
    ((ι.symm.toRingHom.mapMatrix : Matrix l.δ l.δ ℂ →+* _).toMonoidHom.comp (EmbeddingProductRep l)).comp ((complexPointsHomOf F n).comp Γ.subtype)
  have hT : ∀ γ, T γ = matrixMapIotaSymm ι (EmbeddingProductRep l (cpt γ.1)) := fun γ => rfl
  have eW : ∀ γ : Γ, liftQ (W γ) = matrixMapIotaSymm ι (R0 (cpt γ.1)) := fun γ => by
    rw [← hW, matrixMapIotaSymm, back_lift]
  have hP : ∀ γ, matrixMapIotaSymm ι ps * liftQ (W γ) = T γ * matrixMapIotaSymm ι ps := fun γ => by
    rw [eW, hT, ← matrixMapIotaSymm_mul, ← matrixMapIotaSymm_mul, hp]
  obtain ⟨V, X, Bm, Bi, hBB, hBi, hX, hV, hXW⟩ := core W T (matrixMapIotaSymm ι ps) (matrixMapIotaSymm ι ss) (by rw [← matrixMapIotaSymm_mul, h1, matrixMapIotaSymm_one]) hP
  refine ⟨V, X, Bm, Bi, hBB, hBi, fun γ => by rw [hV, hT], hXW, fun γ => ?_, ?_⟩
  · rw [hV, eW, ← Matrix.mul_assoc, ← matrixMapIotaSymm_mul, hs, matrixMapIotaSymm_mul, ← hT]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Bm Bi, hBB, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hX, matrixMapIotaSymm_mul]

end ComplexPointsLatticePiece
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Kronecker Classical
open NumberField Matrix
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLq)
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace IntegralTensorPiece
open AutomorphicCohomology.TensorUniformDenominator AutomorphicCohomology.TensorEntries AutomorphicCohomology.EmbeddingBijection NonPolarizableAndCovers.J.IntegralModelStableLattice NonPolarizableAndCovers.J.IntegralModelOfSummand NonPolarizableAndCovers.J.ZeroHighestWeight NonPolarizableAndCovers.J.RationalMatrixCoefficients NonPolarizableAndCovers.J.ComplexPointsLatticePiece
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem pieceW (ι : Ql p ≃+* ℂ) (a : Pl F) {Γ : Subgroup (GLq F n)} {δ : Type} [Fintype δ] [DecidableEq δ]
    (W : Γ →* Matrix δ δ (Ol p)) (R0 : ((F →+* ℂ) → GL (Fin n) ℂ) →* Matrix δ δ ℂ)
    (htr : ∀ x, (∀ τ, OvB ι a τ → x τ = 1) → R0 x = 1) (hW : ∀ γ : Γ, (W γ).map (fun o => ι (o : Ql p)) = R0 (cpt γ.1))
    (l : AutomorphicCohomology.GeneralLinearWeight F n) (ps : Matrix l.δ δ ℂ) (ss : Matrix δ l.δ ℂ) (h1 : ps * ss = 1)
    (hp : ∀ x, ps * R0 x = EmbeddingProductRep l x * ps) (hs : ∀ x, R0 x * ss = ss * EmbeddingProductRep l x) :
    ∃ (d : ℕ) (V : Γ →* Matrix (Fin d) (Fin d) (Ol p)) (X : Matrix (Fin d) δ (Ol p)) (Z : Matrix δ (Fin d) (Ql p)),
      WeightedShifting.IsLatticeOfWeight ι a l.a Γ V ∧ IsAlgebraicLatticeAt ι a V ∧ (∀ γ, X * W γ = V γ * X) ∧ (∀ γ, liftQ (W γ) * Z = Z * liftQ (V γ)) ∧
      Z * liftQ X = matrixMapIotaSymm ι (ss * ps) := by
  obtain ⟨V, X, Bm, Bi, hBB, hBi, hV, hXW, hWZ, hZX⟩ := lat_piece ι W R0 hW l ps ss h1 hp hs
  have c1 : Bi.map ι * Bm.map ι = 1 := by rw [← fwd_mul, hBi]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have c2 : Bm.map ι * Bi.map ι = 1 := by rw [← fwd_mul, hBB]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have trivR : ∀ x, (∀ τ, OvB ι a τ → x τ = 1) → EmbeddingProductRep l x = 1 := fun x hx => by
    have e : EmbeddingProductRep l x = ps * R0 x * ss := by rw [hp x, Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [e, htr x hx, Matrix.mul_one, h1]
  have hVc : ∀ γ : Γ, (V γ).map (fun o => ι (o : Ql p)) = Bi.map ι * EmbeddingProductRep l (cpt γ.1) * Bm.map ι := fun γ => by
    rw [map_lift, hV, fwd_mul, fwd_mul, fwd_back]
  let RV : ((F →+* ℂ) → GL (Fin n) ℂ) →* Matrix (Fin (Fintype.card l.δ)) (Fin (Fintype.card l.δ)) ℂ :=
    { toFun := fun x => Bi.map ι * EmbeddingProductRep l x * Bm.map ι
      map_one' := by rw [map_one, Matrix.mul_one, c1]
      map_mul' := fun x y => by
        rw [map_mul]
        calc Bi.map ι * (EmbeddingProductRep l x * EmbeddingProductRep l y) * Bm.map ι = Bi.map ι * EmbeddingProductRep l x * (1 : Matrix l.δ l.δ ℂ) * EmbeddingProductRep l y * Bm.map ι := by
              rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [← c2]; simp only [Matrix.mul_assoc] }
  obtain ⟨m, P, eP⟩ := uni_den (F := fun i j x => RV x i j) fun i j => rat_conj (fun x => EmbeddingProductRep l x) (rational_embeddingProductRep l) _ _ i j
  have alg : IsAlgebraicLatticeAt ι a V := ⟨RV, m, P, fun x i j => eP x i j, fun x hx => by
    show Bi.map ι * EmbeddingProductRep l x * Bm.map ι = 1
    rw [trivR x hx, Matrix.mul_one, c1], fun γ => hVc γ⟩
  refine ⟨_, V, X, matrixMapIotaSymm ι ss * Bm, ?_, alg, hXW, hWZ, hZX⟩
  have c3 : ∀ v, Bi.map ι *ᵥ (Bm.map ι *ᵥ v) = v := fun v => by rw [mulVec_mulVec, c1, one_mulVec]
  have c4 : ∀ v, Bm.map ι *ᵥ (Bi.map ι *ᵥ v) = v := fun v => by rw [mulVec_mulVec, c2, one_mulVec]
  let ρC : Representation ℂ (GLq F n) (l.δ → ℂ) :=
    { toFun := fun γ => Matrix.toLin' (EmbeddingProductRep l (complexPointsHomOf F n γ))
      map_one' := by rw [map_one, map_one, Matrix.toLin'_one]; rfl
      map_mul' := fun x y => by rw [map_mul, map_mul, Matrix.toLin'_mul]; rfl }
  let e : (l.δ → ℂ) ≃ₗ[ℂ] (Fin (Fintype.card l.δ) → ℂ) :=
    { toFun := fun v => Bi.map ι *ᵥ v, invFun := fun v => Bm.map ι *ᵥ v, map_add' := fun u v => mulVec_add _ u v,
      map_smul' := fun c v => mulVec_smul _ c v, left_inv := c4, right_inv := c3 }
  refine ⟨l.δ → ℂ, inferInstance, inferInstance, ρC, e, ⟨l, LinearEquiv.refl ℂ _, ?_, fun γ v q => ?_⟩, fun γ v => ?_⟩
  · funext τ
    split_ifs with h
    · rfl
    · exact wt_zero l τ fun g => trivR _ fun τ' h' => by
        rw [Pi.mulSingle_apply, if_neg]
        intro e; subst e; exact h h'
  · show (EmbeddingProductRep l (complexPointsHomOf F n γ) *ᵥ v) q = _
    rw [complexPointsHomOf_apply, Rl_cpt_eq_ent]; rfl
  · show Bi.map ι *ᵥ (EmbeddingProductRep l (complexPointsHomOf F n γ) *ᵥ v) = _ *ᵥ (Bi.map ι *ᵥ v)
    rw [hVc, complexPointsHomOf_apply, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (Bi.map ι * _), c2, Matrix.mul_one]

end IntegralTensorPiece
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Kronecker Classical
open NumberField Matrix
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open ArithmeticGroupCohomology (GLq)
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace IntegralWeightDecomposition
open NonPolarizableAndCovers.J.IntegralModelStableLattice NonPolarizableAndCovers.J.HighestWeightSplitting NonPolarizableAndCovers.J.ComplexPointsLatticePiece NonPolarizableAndCovers.J.IntegralTensorPiece

theorem liftQ_sq {p : ℕ} [Fact p.Prime] {δ : Type} [Fintype δ] [DecidableEq δ] (M : Matrix δ δ (Ol p)) :
    liftQ M = (algebraMap (Ol p) (Ql p)).mapMatrix M := rfl

theorem matrixMapIotaSymm_eq_mapMatrix {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {δ : Type} [Fintype δ] [DecidableEq δ] (M : Matrix δ δ ℂ) :
    matrixMapIotaSymm ι M = ι.symm.toRingHom.mapMatrix M := rfl

theorem irreducibleWeightDecomposition_holds : IrreducibleWeightDecomposition := fun F _ _ p _ ι S a _ _ _ n o δ _ _ W hW => by
  obtain ⟨R0, m, P, hP, htr, hWc⟩ := hW
  obtain ⟨r, l, ps, ss, hsum, hj⟩ := exists_highestWeight_splitting R0 m P hP
  choose d V X Z hwt halg hXW hWZ hZX using fun j =>
    pieceW ι a W R0 htr hWc (l j) (ps j) (ss j) (hj j).1 (hj j).2.1 (hj j).2.2
  have hc : ∀ j u v, ∃ c : ℕ, (p : Ql p) ^ c * Z j u v ∈ Ol p := fun j u v => pow_mem _
  choose c hc using hc
  let e := ∑ j, ∑ u, ∑ v, c j u v
  have hle : ∀ j u v, c j u v ≤ e := fun j u v =>
    ((Finset.single_le_sum (f := fun v => c j u v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans
      (Finset.single_le_sum (f := fun u => ∑ v, c j u v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u))).trans
      (Finset.single_le_sum (f := fun j => ∑ u, ∑ v, c j u v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  let Y : ∀ j, Matrix δ (Fin (d j)) (Ol p) := fun j => Matrix.of fun u v => ⟨(p : Ql p) ^ e * Z j u v, pow_mem' (hc j u v) (hle j u v)⟩
  have hY : ∀ j, liftQ (Y j) = (p : Ql p) ^ e • Z j := fun j => by ext u v; rfl
  refine ⟨r, d, fun j => (l j).a, V, X, Y, e, fun j => ⟨(l j).anti, hwt j, halg j, fun γ => ⟨hXW j γ, liftQ_inj ?_⟩⟩, liftQ_inj ?_⟩
  · rw [liftQ_mul, liftQ_mul, hY, Matrix.mul_smul, hWZ, Matrix.smul_mul]
  · have h1 : ∑ j, liftQ (Y j) * liftQ (X j) = (p : Ql p) ^ e • matrixMapIotaSymm ι (∑ j, ss j * ps j) := by
      rw [matrixMapIotaSymm_eq_mapMatrix, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hY, Matrix.smul_mul, hZX, matrixMapIotaSymm_eq_mapMatrix]
    rw [liftQ_sq, map_sum]
    simp only [← liftQ_sq, liftQ_mul]
    rw [h1, hsum, matrixMapIotaSymm_one]
    ext u v
    simp [liftQ, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp

end IntegralWeightDecomposition

theorem decompositionOfHighestWeight_holds : DecompositionOfHighestWeight := fun _ => IntegralWeightDecomposition.irreducibleWeightDecomposition_holds

end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open WeightedShifting (HeckeRingGLAwayS HeckeRingUnitaryAwayS LeviHeckeRing Spl IxG Kills hyperspecialAwayLevel cong IsSphG Ok GPt)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace ControlMonotonicity
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)}
theorem kills_mono {T : Type} [CommRing T] {I J : Ideal T} {M : Type} [AddCommGroup M] [Module T M]
    (h : Kills I M) (hJ : J ≤ I) : Kills J M := fun t ht x => h t (hJ ht) x
theorem familyVanishingIdeal_sumElim_le_left {X J₁ J₂ : Type} (z₁ : J₁ → X → Ol p) (z₂ : J₂ → X → Ol p) :
    familyVanishingIdeal (Sum.elim z₁ z₂) ≤ familyVanishingIdeal z₁ :=
  le_iInf fun i => iInf_le (fun j => RingHom.ker (eval (Sum.elim z₁ z₂ j))) (Sum.inl i)
theorem familyVanishingIdeal_sumElim_le_right {X J₁ J₂ : Type} (z₁ : J₁ → X → Ol p) (z₂ : J₂ → X → Ol p) :
    familyVanishingIdeal (Sum.elim z₁ z₂) ≤ familyVanishingIdeal z₂ :=
  le_iInf fun i => iInf_le (fun j => RingHom.ker (eval (Sum.elim z₁ z₂ j))) (Sum.inr i)
theorem control_mono (E : Eta p S) (n : ℕ) (h : HeckeRingGLAwayS p n S) {N N' : ℕ} {J J' : Type} (z : J → E.W → Ol p)
    (z' : J' → E.W → Ol p) (hz : familyVanishingIdeal z ≤ familyVanishingIdeal z') (hN : N' ≤ N) : vanishingIdealPower E n h N z ≤ vanishingIdealPower E n h N' z' := by
  unfold vanishingIdealPower
  exact le_trans (Ideal.pow_right_mono (Ideal.mul_mono_right (Ideal.map_mono hz)) N) (Ideal.pow_le_pow_right hN)
theorem vBr_mono_bounds {ι : Ql p ≃+* ℂ} {s : Prop} (E : Eta p S) {B B' M M' : ℕ} (a : Pl F) (z : E.W → Ol p)
    (h : VBr ι s E B M a z) (hB : B ≤ B') (hM : M ≤ M') : VBr ι s E B' M' a z := by
  obtain ⟨I, hI, n, Q, wt, e, f, c, h1, h2⟩ := h
  refine ⟨I, hI, n, Q, wt, e, f, c, fun i => ?_, h2⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1 i
  have hB' : (B : ℤ) ≤ B' := by exact_mod_cast hB
  exact ⟨a1, a2, a3, a4, a5.trans hB', a6.trans hM, fun τ hτ j => (a7 τ hτ j).trans hB'⟩
end ControlMonotonicity
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open WeightedShifting (HeckeRingGLAwayS HeckeRingUnitaryAwayS LeviHeckeRing Spl IxG Kills hyperspecialAwayLevel cong IsSphG Ok GPt)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace ControlUnionSubobject
open ControlMonotonicity
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)}
theorem ctl_or_of_ctl {s : Prop} {ι : Ql p ≃+* ℂ} {E : Eta p S} {a : Pl F} {n M : ℕ} {o : Pl F → Fin n → ℕ} {δ : Type}
    [Fintype δ] [DecidableEq δ] {W : maximalLevel n S a o →* Matrix δ δ (Ol p)} {D : ℕ} {Q₁ Q₂ : Finset ℕ → Prop}
    (h₁ : FaceControl s ι E a n M o W D Q₁) (h₂ : FaceControl s ι E a n M o W D Q₂) : FaceControl s ι E a n M o W D (fun σ => Q₁ σ ∨ Q₂ σ) := by
  obtain ⟨j₁, h₁⟩ := h₁
  obtain ⟨j₂, h₂⟩ := h₂
  refine ⟨max j₁ j₂, fun j hj => ?_⟩
  obtain ⟨B₁, h₁⟩ := h₁ j (le_of_max_le_left hj)
  obtain ⟨B₂, h₂⟩ := h₂ j (le_of_max_le_right hj)
  refine ⟨max B₁ B₂, fun m₀ hm₀ => ?_⟩
  obtain ⟨b₁, h₁⟩ := h₁ m₀ hm₀
  obtain ⟨b₂, h₂⟩ := h₂ m₀ hm₀
  refine ⟨b₁ ∪ b₂, fun ℓ hℓ hE h hg => ?_⟩
  obtain ⟨N₁, h₁⟩ := h₁ ℓ (fun x => hℓ (Finset.mem_union_left _ x)) hE h hg
  obtain ⟨N₂, h₂⟩ := h₂ ℓ (fun x => hℓ (Finset.mem_union_right _ x)) hE h hg
  refine ⟨max N₁ N₂, fun k m hk hm A hA => ?_⟩
  obtain ⟨J₁, _, z₁, hz₁, h₁⟩ := h₁ k m hk hm A hA
  obtain ⟨J₂, _, z₂, hz₂, h₂⟩ := h₂ k m hk hm A hA
  refine ⟨J₁ ⊕ J₂, inferInstance, Sum.elim z₁ z₂, ?_, ?_⟩
  · rintro (i | i)
    · exact vBr_mono_bounds E a _ (hz₁ i) (le_max_left _ _) le_rfl
    · exact vBr_mono_bounds E a _ (hz₂ i) (le_max_right _ _) le_rfl
  · rintro σ (hq | hq) hσ hl q hqD
    · exact kills_mono (h₁ σ hq hσ hl q hqD) (control_mono E n h _ _ (familyVanishingIdeal_sumElim_le_left z₁ z₂) (le_max_left _ _))
    · exact kills_mono (h₂ σ hq hσ hl q hqD) (control_mono E n h _ _ (familyVanishingIdeal_sumElim_le_right z₁ z₂) (le_max_right _ _))
theorem ctl_of_parS_eq {s : Prop} {ι : Ql p ≃+* ℂ} {E : Eta p S} {a : Pl F} {n M : ℕ} {o : Pl F → Fin n → ℕ} {δ : Type}
    [Fintype δ] [DecidableEq δ] {W : maximalLevel n S a o →* Matrix δ δ (Ol p)} {D : ℕ} {Q Q' : Finset ℕ → Prop}
    (h₁ : FaceControl s ι E a n M o W D Q)
    (hQ : ∀ σ, Q' σ → σ ⊆ Finset.range n → ∃ σ', Q σ' ∧ σ' ⊆ Finset.range n ∧ AutomorphicCohomology.standardParabolic F n σ' = AutomorphicCohomology.standardParabolic F n σ) :
    FaceControl s ι E a n M o W D Q' := by
  obtain ⟨j₁, h₁⟩ := h₁
  refine ⟨j₁, fun j hj => ?_⟩
  obtain ⟨B₁, h₁⟩ := h₁ j hj
  refine ⟨B₁, fun m₀ hm₀ => ?_⟩
  obtain ⟨b₁, h₁⟩ := h₁ m₀ hm₀
  refine ⟨b₁, fun ℓ hℓ hE h hg => ?_⟩
  obtain ⟨N₁, h₁⟩ := h₁ ℓ hℓ hE h hg
  refine ⟨N₁, fun k m hk hm A hA => ?_⟩
  obtain ⟨J₁, hJ, z₁, hz₁, h₁⟩ := h₁ k m hk hm A hA
  refine ⟨J₁, hJ, z₁, hz₁, fun σ hq hσ => ?_⟩
  obtain ⟨σ', hq', hσ', e⟩ := hQ σ hq hσ
  rw [← e]
  exact h₁ σ' hq' hσ'
end ControlUnionSubobject
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open WeightedShifting (HeckeRingGLAwayS Kills hyperspecialAwayLevel IsSphG)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace ParabolicRankInduction
open ControlUnionSubobject
theorem parJ_zero_eq_top (R : Type) [CommRing R] (N : ℕ) : AutomorphicCohomology.parJ R N 0 = ⊤ := by
  have hb : ∀ M : Matrix (Fin N) (Fin N) R, M.BlockTriangular (fun x : Fin N => decide (0 ≤ x.val)) := by
    intro M u v huv
    simp at huv
  exact eq_top_iff.2 fun g _ => ⟨hb _, hb _⟩
theorem parS_empty_eq_of_forall_eq_zero (R : Type) [CommRing R] (N : ℕ) (σ : Finset ℕ) (h : ∀ j ∈ σ, j = 0) :
    AutomorphicCohomology.standardParabolic R N ∅ = AutomorphicCohomology.standardParabolic R N σ := by
  unfold AutomorphicCohomology.standardParabolic
  refine le_antisymm (le_iInf₂ fun j hj => ?_) (by simp)
  rw [h j hj, parJ_zero_eq_top]
  exact le_top
theorem virtualTrace_all_ranks_of_induction (s : Prop) (hf : ∀ n, (∀ n' < n, 0 < n' → TGw s n') → TGf s n) (h0 : ∀ n, 0 < n → TGf s n → EmptyFaceVirtualTrace s n) :
    ∀ n, 0 < n → TGw s n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  have hF := hf n (fun n' h h' => ih n' h h')
  have h0' := h0 n hn hF
  intro F _ _ p _ ι E₀ S a E o δ _ _ W D hSit hL hA
  have c := ctl_or_of_ctl (hF F p ι E₀ S a E o δ W D hSit hL hA) (h0' F p ι E₀ S a E o δ W D hSit hL hA)
  refine ctl_of_parS_eq c fun σ _ hσ => ?_
  by_cases hp : ∃ j ∈ σ, 0 < j
  · exact ⟨σ, Or.inl hp, hσ, rfl⟩
  · simp only [not_exists, not_and, not_lt] at hp
    exact ⟨∅, Or.inr rfl, Finset.empty_subset _, parS_empty_eq_of_forall_eq_zero F n σ fun j hj => Nat.le_zero.1 (hp j hj)⟩
end ParabolicRankInduction
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open WeightedShifting (HeckeRingGLAwayS LeviHeckeRing IxG)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace FaceLevelDivisibility
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)}
theorem bs_two_mul_of_le (F : Fld) [NumberField F] [IsCMField F] {a n : ℕ} (h : a ≤ n) (hB : UnitaryTraceFormula.IsLargeCMField F (2 * n)) : UnitaryTraceFormula.IsLargeCMField F (2 * a) := by
  unfold UnitaryTraceFormula.IsLargeCMField UnitaryTraceFormula.Big at *
  obtain ⟨⟨hu, hq⟩, h2, h3⟩ := hB
  refine ⟨⟨hu, fun w hw => le_trans ?_ (hq w hw)⟩, le_trans ?_ h2, h3⟩
  · exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 2 * a ≤ 2 * n)) 2
  · exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
theorem standingHypotheses_of_le {ι : Ql p ≃+* ℂ} {E₀ : Fld} {n b : ℕ} {a : Pl F} (hb : b ≤ n) (h : StandingHypotheses ι E₀ n S a) :
    StandingHypotheses ι E₀ b S a :=
  ⟨h.base, bs_two_mul_of_le F hb h.bs, h.spl, h.ov, h.mem, h.half⟩
theorem levO_left {s : Prop} {b c : ℕ} {a : Pl F} {o : Pl F → Fin (b + c) → ℕ} (h : IsLevelOrder s a o) : IsLevelOrder s a (firstBlockOrders o) :=
  fun w hw => ⟨fun hs i => (h w hw).1 hs _, fun hs => ((h w hw).2 hs).comp (Fin.castAdd_injective _ _)⟩
theorem levO_right {s : Prop} {b c : ℕ} {a : Pl F} {o : Pl F → Fin (b + c) → ℕ} (h : IsLevelOrder s a o) : IsLevelOrder s a (oR o) :=
  fun w hw => ⟨fun hs i => (h w hw).1 hs _, fun hs => ((h w hw).2 hs).comp (Fin.natAdd_injective _ _)⟩
theorem exists_dvd_pow_mul_satL_pow (hN : NSt) (b c j ℓ : ℕ)
    (hsplit : ∀ φ : LeviHeckeRing p b c S →ₐ[Ol p] Ql p, Gen (b + c) j ℓ (φ.comp (WeightedShifting.parabolicSatake p b c S)) →
      Gen b j ℓ (φ.comp (rename Sum.inl)) ∧ Gen c j ℓ (φ.comp (rename Sum.inr)))
    (h : HeckeRingGLAwayS p (b + c) S) (h₁ : HeckeRingGLAwayS p b S) (h₂ : HeckeRingGLAwayS p c S) (hg : IsGen (b + c) j ℓ h) (hg₁ : IsGen b j ℓ h₁)
    (hg₂ : IsGen c j ℓ h₂) : ∃ c₀ M : ℕ, (rename Sum.inl h₁ * rename Sum.inr h₂ : LeviHeckeRing p b c S) ∣
      (p : LeviHeckeRing p b c S) ^ c₀ * (WeightedShifting.parabolicSatake p b c S h) ^ M := by
  obtain ⟨M, c₀, -, hd⟩ := hN p (IxG b S ⊕ IxG c S) (WeightedShifting.parabolicSatake p b c S h) (rename Sum.inl h₁ * rename Sum.inr h₂) (by
    intro φ hφ
    by_contra hne
    obtain ⟨g1, g2⟩ := hsplit φ ((hg (φ.comp (WeightedShifting.parabolicSatake p b c S))).1 hne)
    have e1 : φ (rename Sum.inl h₁) ≠ 0 := (hg₁ _).2 g1
    have e2 : φ (rename Sum.inr h₂) ≠ 0 := (hg₂ _).2 g2
    rw [map_mul] at hφ
    exact mul_ne_zero e1 e2 hφ)
  exact ⟨c₀, M, hd⟩
end FaceLevelDivisibility
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open WeightedShifting (HeckeRingGLAwayS LeviHeckeRing IxG Kills hyperspecialAwayLevel IsSphG)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace FaceControlBound
open ControlMonotonicity
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)}
theorem lev_inf_le_lev0 {n : ℕ} (m : Pl F → ℕ) (a : Pl F) (o : Pl F → Fin n → ℕ) (X : Subgroup (GLq F n)) :
    lev n S m a o ⊓ X ≤ maximalLevel n S a o :=
  inf_le_left.trans (inf_le_inf_right _ (ParahoricLevelNormality.cong_anti fun w => Nat.zero_le _))
theorem familyVanishingIdeal_sigma_le {X I : Type} {K : I → Type} (z : ∀ i, K i → X → Ol p) (i : I) :
    familyVanishingIdeal (fun x : Σ i, K i => z x.1 x.2) ≤ familyVanishingIdeal (z i) :=
  le_iInf fun t => iInf_le (fun x : Σ i, K i => RingHom.ker (eval (z x.1 x.2))) ⟨i, t⟩
theorem ctl_insert_image_add (s : Prop) (hAct : WeightedShifting.SphericalOperatorsAct) (hN : NSt) (hG : GenericLocusProperties) (hV : VirtualTracesFromGaloisPoints s) (hP : FaceFromLeviFactors) (b c : ℕ) (hb : 0 < b)
    (hc : 0 < c) (hwb : TGw s b) (hwc : TGw s c) {ι : Ql p ≃+* ℂ} (E₀ : Fld) (a : Pl F) (E : Eta p S)
    (o : Pl F → Fin (b + c) → ℕ) {δ : Type} [Fintype δ] [DecidableEq δ] (W : maximalLevel (b + c) S a o →* Matrix δ δ (Ol p)) (D : ℕ)
    (hSit : StandingHypotheses ι E₀ (b + c) S a) (hL : IsLevelOrder s a o) (hA : IsAlgebraicLatticeAt ι a W) :
    FaceControl s ι E a (b + c) (2 * (b + c)) o W D (fun σ => ∃ σ' : Finset ℕ, σ = insert b (σ'.image (b + ·))) := by
  obtain ⟨J₀, hJ₀, ε, hεF, hεD, V₁, V₂, e, r, hVA, hK⟩ := hP F p ι S a hSit.spl hSit.ov hSit.mem b c o δ W D hb hc hA
  have hSb := FaceLevelDivisibility.standingHypotheses_of_le (show b ≤ b + c by omega) hSit
  have hSc := FaceLevelDivisibility.standingHypotheses_of_le (show c ≤ b + c by omega) hSit
  have C₁ : ∀ i, FaceControl s ι E a b (2 * b) (firstBlockOrders o) (V₁ i) D (fun _ => True) := fun i =>
    hwb F p ι E₀ S a E (firstBlockOrders o) (ε i) (V₁ i) D hSb (FaceLevelDivisibility.levO_left hL) (hVA i).1
  have C₂ : ∀ i, FaceControl s ι E a c (2 * c) (oR o) (V₂ i) D (fun _ => True) := fun i =>
    hwc F p ι E₀ S a E (oR o) (ε i) (V₂ i) D hSc (FaceLevelDivisibility.levO_right hL) (hVA i).2
  have hGA := hG F p ι S E hSit.spl hSit.ov
  have hVS := (hV F p ι S E hSit.spl hSit.ov a).2
  unfold FaceControl at C₁ C₂
  choose j₁ C₁ using C₁
  choose j₂ C₂ using C₂
  refine ⟨Finset.univ.sup j₁ ⊔ Finset.univ.sup j₂, fun j hj => ?_⟩
  have C₁ := fun i => C₁ i j ((Finset.le_sup (Finset.mem_univ i)).trans (le_sup_left.trans hj))
  have C₂ := fun i => C₂ i j ((Finset.le_sup (Finset.mem_univ i)).trans (le_sup_right.trans hj))
  choose B₁ C₁ using C₁
  choose B₂ C₂ using C₂
  refine ⟨(Finset.univ.sup B₁ ⊔ Finset.univ.sup B₂) + c, fun m₀ hm₀ => ?_⟩
  choose bad₁ C₁ using fun i => C₁ i m₀ hm₀
  choose bad₂ C₂ using fun i => C₂ i m₀ hm₀
  refine ⟨Finset.univ.biUnion bad₁ ∪ Finset.univ.biUnion bad₂, fun ℓ hℓ hE h hg => ?_⟩
  obtain ⟨hgen, -, hsplit⟩ := hGA.2 ℓ j hE
  obtain ⟨h₁, hg₁⟩ := hgen b
  obtain ⟨h₂, hg₂⟩ := hgen c
  choose N₁ C₁ using fun i => C₁ i ℓ (fun x => hℓ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, x⟩)))
    hE h₁ hg₁
  choose N₂ C₂ using fun i => C₂ i ℓ (fun x => hℓ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, x⟩)))
    hE h₂ hg₂
  obtain ⟨c₀, M, hd⟩ := FaceLevelDivisibility.exists_dvd_pow_mul_satL_pow hN b c j ℓ (fun φ => hsplit b c φ hb hc) h h₁ h₂ hg hg₁ hg₂
  refine ⟨e + r * ((c₀ + M + 1) * (Finset.univ.sup N₁ + Finset.univ.sup N₂)), fun k m hk hm A hA' => ?_⟩
  obtain ⟨A₁, hA₁⟩ := hAct F p b S
  obtain ⟨A₂, hA₂⟩ := hAct F p c S
  choose K₁ hK₁ z₁ hz₁ C₁ using fun i => C₁ i k m hk hm A₁ hA₁
  choose K₂ hK₂ z₂ hz₂ C₂ using fun i => C₂ i k m hk hm A₂ hA₂
  obtain ⟨J', hJ', z, hzV, hsum⟩ := hVS b c (Finset.univ.sup B₁ ⊔ Finset.univ.sup B₂) (2 * (b + c)) (Σ i, K₁ i) (Σ i, K₂ i)
    (fun x => z₁ x.1 x.2) (fun x => z₂ x.1 x.2) hb hc
    (fun x => vBr_mono_bounds E a _ (hz₁ x.1 x.2) ((Finset.le_sup (Finset.mem_univ x.1)).trans le_sup_left) (by omega))
    (fun x => vBr_mono_bounds E a _ (hz₂ x.1 x.2) ((Finset.le_sup (Finset.mem_univ x.1)).trans le_sup_right) (by omega))
  refine ⟨J', hJ', z, hzV, ?_⟩
  rintro σ ⟨σ', rfl⟩ hσ hl q hq
  have hσ' : σ' ⊆ Finset.range c := fun j hj => by
    have := hσ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj))
    simp only [Finset.mem_range] at this ⊢; omega
  have hkill := hK k m₀ m σ' A A₁ A₂ (vanishingIdealPower E b h₁ (Finset.univ.sup N₁) (fun x : Σ i, K₁ i => z₁ x.1 x.2))
    (vanishingIdealPower E c h₂ (Finset.univ.sup N₂) (fun x : Σ i, K₂ i => z₂ x.1 x.2)) hl (lev_inf_le_lev0 m a _ _) (lev_inf_le_lev0 m a _ _) hk hm hA'
    hA₁ hA₂ (fun i j hj => ⟨kills_mono (C₁ i ∅ trivial (Finset.empty_subset _) _ j hj)
      (control_mono E b h₁ _ _ (familyVanishingIdeal_sigma_le z₁ i) (Finset.le_sup (Finset.mem_univ i))),
      kills_mono (C₂ i σ' trivial hσ' _ j hj) (control_mono E c h₂ _ _ (familyVanishingIdeal_sigma_le z₂ i) (Finset.le_sup (Finset.mem_univ i)))⟩) q hq
  refine kills_mono hkill ?_
  exact FaceIdealControl.face_ideal p (WeightedShifting.parabolicSatake p b c S) (rename Sum.inl) (rename Sum.inr) h h₁ h₂ c₀ M hd _ _ _ hsum _ _ e r
end FaceControlBound
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open WeightedShifting (HeckeRingGLAwayS Kills hyperspecialAwayLevel IsSphG)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace FiniteFaceControl
open ControlUnionSubobject
theorem parJ_eq_top_of_not_between (R : Type) [CommRing R] (N j : ℕ) (h : ¬ (0 < j ∧ j < N)) : AutomorphicCohomology.parJ R N j = ⊤ := by
  have hb : ∀ M : Matrix (Fin N) (Fin N) R, M.BlockTriangular (fun x : Fin N => decide (j ≤ x.val)) := by
    intro M u v huv
    exfalso
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; simp at huv
    · have h1 := u.isLt
      have h2 := v.isLt
      simp [show ¬ j ≤ u.val by omega, show ¬ j ≤ v.val by omega] at huv
  refine eq_top_iff.2 fun g _ => ?_
  exact ⟨hb _, hb _⟩
theorem parS_eq_parS_filter (R : Type) [CommRing R] (N : ℕ) (σ : Finset ℕ) :
    AutomorphicCohomology.standardParabolic R N σ = AutomorphicCohomology.standardParabolic R N (σ.filter fun j => 0 < j ∧ j < N) := by
  unfold AutomorphicCohomology.standardParabolic
  apply le_antisymm
  · exact le_iInf₂ fun j hj => iInf₂_le j (Finset.mem_filter.1 hj).1
  · refine le_iInf₂ fun j hj => ?_
    by_cases h : 0 < j ∧ j < N
    · exact iInf₂_le j (Finset.mem_filter.2 ⟨hj, h⟩)
    · rw [parJ_eq_top_of_not_between R N j h]; exact le_top
theorem decomp (σ₀ : Finset ℕ) (hne : σ₀.Nonempty) :
    insert (σ₀.min' hne) (((σ₀.erase (σ₀.min' hne)).image (· - σ₀.min' hne)).image (σ₀.min' hne + ·)) = σ₀ := by
  rw [Finset.image_image]
  have e : (σ₀.erase (σ₀.min' hne)).image ((σ₀.min' hne + ·) ∘ (· - σ₀.min' hne)) = σ₀.erase (σ₀.min' hne) := by
    conv_rhs => rw [← Finset.image_id (s := σ₀.erase (σ₀.min' hne))]
    apply Finset.image_congr
    intro j hj
    have := Finset.min'_le σ₀ j (Finset.mem_of_mem_erase hj)
    simp only [Function.comp_apply, id]
    omega
  rw [e, Finset.insert_erase (Finset.min'_mem _ _)]
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)}
section fin
variable {s : Prop} {ι : Ql p ≃+* ℂ} {E : Eta p S} {a : Pl F} {n M : ℕ} {o : Pl F → Fin n → ℕ} {δ : Type}
    [Fintype δ] [DecidableEq δ] {W : maximalLevel n S a o →* Matrix δ δ (Ol p)} {D : ℕ}
theorem ctl_const_false : FaceControl s ι E a n M o W D (fun _ => False) :=
  ⟨0, fun j _ => ⟨0, fun m₀ _ => ⟨∅, fun ℓ _ _ h _ => ⟨0, fun k m _ _ A _ =>
    ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, fun σ hf => hf.elim⟩⟩⟩⟩⟩
theorem faceControl_finset_exists (L : Finset ℕ) (Qb : ℕ → Finset ℕ → Prop) (h : ∀ b ∈ L, FaceControl s ι E a n M o W D (Qb b)) :
    FaceControl s ι E a n M o W D (fun σ => ∃ b ∈ L, Qb b σ) := by
  revert h
  refine Finset.induction_on L ?_ ?_
  · intro _
    exact ctl_of_parS_eq ctl_const_false fun σ hq _ => by obtain ⟨b, hb, _⟩ := hq; simp at hb
  · intro x L hx ih h
    have c := ctl_or_of_ctl (h x (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
    refine ctl_of_parS_eq c fun σ hq hσ => ⟨σ, ?_, hσ, rfl⟩
    obtain ⟨b, hb, hq⟩ := hq
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact Or.inl hq
    · exact Or.inr ⟨b, hb, hq⟩
end fin
theorem boundaryVirtualTraceInduction_of : BoundaryVirtualTraceInduction := by
  intro s n hAct hN hG hV hP hT F _ _ p _ ι E₀ S a E o δ _ _ W D hSit hL hA
  have hb : ∀ b ∈ Finset.Ioo 0 n, FaceControl s ι E a n (2 * n) o W D
      (fun σ => ∃ σ' : Finset ℕ, σ = insert b (σ'.image (b + ·))) := by
    intro b hbm
    obtain ⟨h0, hn⟩ := Finset.mem_Ioo.1 hbm
    obtain ⟨c, rfl⟩ : ∃ c, n = b + c := ⟨n - b, by omega⟩
    exact FaceControlBound.ctl_insert_image_add s hAct hN hG hV hP b c h0 (by omega) (hT b (by omega) h0) (hT c (by omega) (by omega))
      E₀ a E o W D hSit hL hA
  refine ctl_of_parS_eq (faceControl_finset_exists (Finset.Ioo 0 n) _ hb) fun σ hq hσ => ?_
  have hne : (σ.filter fun j => 0 < j ∧ j < n).Nonempty := by
    obtain ⟨j, hj, h⟩ := hq
    exact ⟨j, Finset.mem_filter.2 ⟨hj, h, Finset.mem_range.1 (hσ hj)⟩⟩
  have hm := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
  exact ⟨_, ⟨_, Finset.mem_Ioo.2 hm, _, (decomp _ hne).symm⟩, (Finset.filter_subset _ _).trans hσ, (parS_eq_parS_filter F n σ).symm⟩
end FiniteFaceControl
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open WeightedShifting (HeckeRingGLAwayS IxG Kills hyperspecialAwayLevel IsSphG)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace WholeGroupControl
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)}
def IsWholeGroupControlled (s : Prop) (ι : Ql p ≃+* ℂ) (E : Eta p S) (a : Pl F) (n M : ℕ) (o : Pl F → Fin n → ℕ) {δ : Type} [Fintype δ]
    [DecidableEq δ] (W : maximalLevel n S a o →* Matrix δ δ (Ol p)) (D : ℕ) : Prop :=
  ∃ j₀ : ℕ, ∀ j ≥ j₀, ∃ B : ℕ, ∀ m₀ : Pl F → ℕ, E.IsDeepLevel m₀ → ∃ bad : Finset ℕ, ∀ ℓ, ℓ ∉ bad → Ell E ℓ →
    ∀ h : HeckeRingGLAwayS p n S, IsGen n j ℓ h → ∃ N : ℕ, ∀ (k : ℕ) (m : Pl F → ℕ), 0 < k → Deep p a k m₀ m →
      ∀ A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S), IsSphG p A → ∃ (J : Type) (_ : Fintype J) (z : J → E.W → Ol p),
        (∀ i, VBr ι s E B M a (z i)) ∧ ∀ (hl : lev n S m a o ≤ maximalLevel n S a o), ∀ q ≤ D, Kills (vanishingIdealPower E n h N z) (TorsionLatticeCohomology A hl W k q)
theorem parS_empty (R : Type) [CommRing R] (N : ℕ) : AutomorphicCohomology.standardParabolic R N ∅ = ⊤ := by simp [AutomorphicCohomology.standardParabolic]
theorem ctl_empty_of_isWholeGroupControlled {s : Prop} {ι : Ql p ≃+* ℂ} {E : Eta p S} {a : Pl F} {n M : ℕ} {o : Pl F → Fin n → ℕ} {δ : Type}
    [Fintype δ] [DecidableEq δ] {W : maximalLevel n S a o →* Matrix δ δ (Ol p)} {D : ℕ} (h₀ : IsWholeGroupControlled s ι E a n M o W D) :
    FaceControl s ι E a n M o W D (fun σ => σ = ∅) := by
  obtain ⟨j₁, h₁⟩ := h₀
  refine ⟨j₁, fun j hj => ?_⟩
  obtain ⟨B₁, h₁⟩ := h₁ j hj
  refine ⟨B₁, fun m₀ hm₀ => ?_⟩
  obtain ⟨b₁, h₁⟩ := h₁ m₀ hm₀
  refine ⟨b₁, fun ℓ hℓ hE h hg => ?_⟩
  obtain ⟨N₁, h₁⟩ := h₁ ℓ hℓ hE h hg
  refine ⟨N₁, fun k m hk hm A hA => ?_⟩
  obtain ⟨J₁, hJ, z₁, hz₁, h₁⟩ := h₁ k m hk hm A hA
  refine ⟨J₁, hJ, z₁, hz₁, ?_⟩
  rintro σ rfl hσ
  rw [parS_empty, inf_top_eq]
  exact h₁
theorem dvd_lift {R : Type} [CommRing R] (P c₀ M : ℕ) (h z : R) (hz : z ∣ (P : R) ^ c₀ * h ^ M) :
    (P : R) * z ∣ ((P : R) * h) ^ (c₀ + M + 1) := by
  have e : ((P : R) * h) ^ (c₀ + M + 1) = ((P : R) * ((P : R) ^ c₀ * h ^ M)) * ((P : R) ^ M * h ^ (c₀ + 1)) := by ring
  rw [e]
  exact Dvd.dvd.mul_right (mul_dvd_mul_left _ hz) _
theorem pow_split {R : Type} [CommRing R] (I₀ I₁ I₂ : Ideal R) (a b c e g : ℕ) (h₁ : I₀ ^ a ≤ I₁) (h₂ : I₀ ^ b ≤ I₂)
    (hg : g ≤ e) : I₀ ^ ((a + b * c) * e * e) ≤ ((I₁ * I₂ ^ c) ^ e) ^ g := by
  rw [pow_mul, pow_mul, pow_add, pow_mul]
  exact le_trans (Ideal.pow_right_mono (Ideal.pow_right_mono (Ideal.mul_mono h₁ (Ideal.pow_right_mono h₂ c)) e) e)
    (Ideal.pow_le_pow_right hg)
theorem twE_satU_gen_dvd_pow_mul_pow (hN : NSt) (E : Eta p S) (j ℓ n : ℕ) (hn : 0 < n)
    (hGA2 : ∀ (u : ℤ) i (φ : HeckeRingGLAwayS p n S →ₐ[Ol p] Ql p), (j : ℤ) ≤ |u| → |u| ≤ j + n → Gen n j ℓ φ →
      φ (twE E n i (WeightedShifting.siegelSatake p n S u (WeightedShifting.gen p (2 * n) S ℓ))) ≠ 0)
    (h : HeckeRingGLAwayS p n S) (hg : IsGen n j ℓ h) : ∃ c₀ M : ℕ, ∀ u : ℤ, (j : ℤ) ≤ |u| → |u| ≤ j + n → ∀ i ∈ Finset.range E.l,
      twE E n i (WeightedShifting.siegelSatake p n S u (WeightedShifting.gen p (2 * n) S ℓ)) ∣ (p : HeckeRingGLAwayS p n S) ^ c₀ * h ^ M := by
  set U := (Finset.Icc (-((j : ℤ) + n)) ((j : ℤ) + n)).filter (fun u => (j : ℤ) ≤ |u|)
  obtain ⟨M, c₀, -, hd⟩ := hN p (IxG n S) h
    (∏ u ∈ U, ∏ i ∈ Finset.range E.l, twE E n i (WeightedShifting.siegelSatake p n S u (WeightedShifting.gen p (2 * n) S ℓ))) (by
      intro φ hφ
      by_contra hne
      have hG := (hg φ).1 hne
      rw [map_prod, Finset.prod_eq_zero_iff] at hφ
      obtain ⟨u, hu, hφ⟩ := hφ
      rw [map_prod, Finset.prod_eq_zero_iff] at hφ
      obtain ⟨i, hi, hφ⟩ := hφ
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
      exact hGA2 u i φ hu2 (abs_le.2 (Finset.mem_Icc.1 hu1)) hG hφ)
  refine ⟨c₀, M, fun u hu1 hu2 i hi => dvd_trans ?_ hd⟩
  have hU : u ∈ U := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 (abs_le.1 hu2), hu1⟩
  have h1 : twE E n i (WeightedShifting.siegelSatake p n S u (WeightedShifting.gen p (2 * n) S ℓ)) ∣
      ∏ i ∈ Finset.range E.l, twE E n i (WeightedShifting.siegelSatake p n S u (WeightedShifting.gen p (2 * n) S ℓ)) :=
    Finset.dvd_prod_of_mem (fun i => twE E n i (WeightedShifting.siegelSatake p n S u (WeightedShifting.gen p (2 * n) S ℓ))) hi
  have h2 : (∏ i ∈ Finset.range E.l, twE E n i (WeightedShifting.siegelSatake p n S u (WeightedShifting.gen p (2 * n) S ℓ))) ∣
      ∏ u ∈ U, ∏ i ∈ Finset.range E.l, twE E n i (WeightedShifting.siegelSatake p n S u (WeightedShifting.gen p (2 * n) S ℓ)) :=
    Finset.dvd_prod_of_mem (fun u => ∏ i ∈ Finset.range E.l, twE E n i (WeightedShifting.siegelSatake p n S u (WeightedShifting.gen p (2 * n) S ℓ))) hU
  exact h1.trans h2
theorem nil_step (hNil : WeightedShifting.HochschildSerreIdealPower) {n : ℕ} {a : Pl F} {o : Pl F → Fin n → ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
    (V : maximalLevel n S a o →* Matrix δ δ (Ol p)) (Γ C : Subgroup (GLq F n)) (hΓ : Γ ≤ maximalLevel n S a o) (hC : C ≤ maximalLevel n S a o)
    (hΓC : Γ ≤ C) (hN : (Γ.subgroupOf C).Normal) (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (k q : ℕ) (I : Ideal (HeckeRingGLAwayS p n S))
    (h : ∀ b ≤ q, Kills I (TorsionLatticeCohomology A hΓ V k b)) : Kills (I ^ (q + 1)) (TorsionLatticeCohomology A hC V k q) := by
  have := hN
  exact hNil _ _ (Γ.subgroupOf C)
    (AutomorphicCohomology.coefficientModule A (mRep p k (V.comp (Subgroup.inclusion hC))) ((rationalToAdelicGL₅ F n).comp C.subtype)) _ q
    (fun b hb => InteriorBoundaryAnnihilation.kills_iso (groupCohomology.mapIso (Subgroup.subgroupOfEquivOfLe hΓC) (LinearEquiv.refl _ _)
      (fun g => rfl) b).symm _ (h b hb))
end WholeGroupControl
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open WeightedShifting (HeckeRingGLAwayS HeckeRingUnitaryAwayS IxG Kills hyperspecialAwayLevel cong IsSphG GPt)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace InteriorAnnihilation₂
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)}
theorem int_kill (hTw : TwI) (ι : Ql p ≃+* ℂ) (E : Eta p S) (hspl : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S)
    (hov : UnitaryTraceFormula.ovP F p ⊆ S) (n : ℕ) (m : Pl F → ℕ) (Γ : Subgroup (GLq F n)) {Nm : Type} [AddCommGroup Nm]
    [Module (Ol p) Nm] (ρ : Representation (Ol p) Γ Nm) (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (q : ℕ) (hLv : E.IsDeepLevel m)
    (hΓ : Γ ≤ cong n S m) (hA : IsSphG p A) {E₀ : Fld} {J J' : Type} (x : J → GPt p ι E₀ (2 * n) S) (ℓ NI : ℕ) (u : ℤ)
    (hkill : ∀ t ∈ ((WeightedShifting.gI p ℓ (WeightedShifting.galoisPointVanishingIdeal p ι x)) ^ NI).map (WeightedShifting.siegelSatake p n S u),
      ∀ y ∈ IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily (AutomorphicCohomology.coefficientModule A ρ ((rationalToAdelicGL₅ F n).comp Γ.subtype)) q,
        t • y = 0)
    (z' : J' → E.W → Ol p)
    (hz : (familyVanishingIdeal z').map (incV E n) ≤ ⨆ i ∈ Finset.range E.l, ((WeightedShifting.galoisPointVanishingIdeal p ι x).map (WeightedShifting.siegelSatake p n S u)).map (twE E n i))
    (h : HeckeRingGLAwayS p n S) (c₀ M : ℕ) (hdiv : ∀ i ∈ Finset.range E.l,
      twE E n i (WeightedShifting.siegelSatake p n S u (WeightedShifting.gen p (2 * n) S ℓ)) ∣ (p : HeckeRingGLAwayS p n S) ^ c₀ * h ^ M) :
    ∀ t ∈ vanishingIdealPower E n h ((c₀ + M + 1) * (E.l * NI + 1)) z',
      ∀ y ∈ IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily (AutomorphicCohomology.coefficientModule A ρ ((rationalToAdelicGL₅ F n).comp Γ.subtype)) q,
        t • y = 0 := by
  have hK : ∀ i ∈ Finset.range E.l, (Ideal.span {(p : HeckeRingGLAwayS p n S) * twE E n i (WeightedShifting.siegelSatake p n S u (WeightedShifting.gen p (2 * n) S ℓ))} *
      ((WeightedShifting.galoisPointVanishingIdeal p ι x).map (WeightedShifting.siegelSatake p n S u)).map (twE E n i)) ^ NI ≤
      Submodule.annihilator (IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily
        (AutomorphicCohomology.coefficientModule A ρ ((rationalToAdelicGL₅ F n).comp Γ.subtype)) q) := by
    intro i hi
    rw [← FaceIdealControl.map_span_mul_pow (twE E n i) p (WeightedShifting.siegelSatake p n S u (WeightedShifting.gen p (2 * n) S ℓ)) ((WeightedShifting.galoisPointVanishingIdeal p ι x).map (WeightedShifting.siegelSatake p n S u)) NI,
      ← FaceIdealControl.map_span_mul_pow (WeightedShifting.siegelSatake p n S u) p (WeightedShifting.gen p (2 * n) S ℓ) (WeightedShifting.galoisPointVanishingIdeal p ι x) NI, Ideal.map_le_iff_le_comap]
    intro t ht
    rw [Ideal.mem_comap, Submodule.mem_annihilator]
    exact hTw F p ι S E hspl hov n m Γ Nm ρ A q i t hLv hΓ hA (fun y hy => hkill t ht y hy)
  have hle := InteriorIdealPowers.int_ideal p h _ ((familyVanishingIdeal z').map (incV E n)) E.l NI (c₀ + M + 1) E.pos (by omega)
    (fun i => twE E n i (WeightedShifting.siegelSatake p n S u (WeightedShifting.gen p (2 * n) S ℓ))) (fun i => ((WeightedShifting.galoisPointVanishingIdeal p ι x).map (WeightedShifting.siegelSatake p n S u)).map (twE E n i))
    hK hz (fun i hi => WholeGroupControl.dvd_lift p c₀ M h _ (hdiv i hi))
  intro t ht y hy
  exact (Submodule.mem_annihilator.1 (hle ht)) y hy
end InteriorAnnihilation₂
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open WeightedShifting (HeckeRingGLAwayS HeckeRingUnitaryAwayS IxG Kills hyperspecialAwayLevel cong IsSphG GPt)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace WholeGroupControlCore
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)}
set_option maxHeartbeats 1000000 in
theorem exists_blkL_points_and_shift {s : Prop} {n : ℕ} (hn : 0 < n) (hBd : IntegralDuality.BdK) (hNil : WeightedShifting.HochschildSerreIdealPower) (hNSt : NSt) (hGA : GenericLocusProperties) (hVir : VirtualTracesFromGaloisPoints s)
    (hLevB : LevelBasicProperties₂) (hFl : OrderChangeAndFlagStabilisers s) (hTw : TwI) (hTf : TGf s n) {ι : Ql p ≃+* ℂ} {E₀ : Fld} {a : Pl F} (E : Eta p S)
    (hSit : StandingHypotheses ι E₀ n S a) (o : Pl F → Fin n → ℕ) (hLo : IsLevelOrder s a o) (d : ℕ)
    (V : maximalLevel n S a o →* Matrix (Fin d) (Fin d) (Ol p)) (D : ℕ) (hVA : IsAlgebraicLatticeAt ι a V)
    (hI : ∃ j₀ : ℕ, ∀ j ≥ j₀, ∃ B : ℕ, ∀ m₀ : Pl F → ℕ, (∀ w, m₀ (cP w) = m₀ w) → ∃ bad : Finset ℕ,
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ → ∃ N : ℕ, ∀ (k : ℕ) (m : Pl F → ℕ), Deep p a k m₀ m →
      ∃ (Γ : Subgroup (GLq F n)) (m' : Pl F → ℕ) (h : Γ ≤ maximalLevel n S a o), Γ ≤ lev n S m a o ∧
        (Γ.subgroupOf (lev n S m a o)).Normal ∧ lev n S m' a o ≤ Γ ∧ Deep p a k m₀ m' ∧
        ∀ A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S), IsSphG p A → ∃ (J : Type) (_ : Fintype J) (x : J → GPt p ι E₀ (2 * n) S),
          (∀ i, IsSumOfPolarisedTwists ι s B a (x i).lam (2 * n)) ∧ ∀ q ≤ D, ∃ u : ℤ, (j : ℤ) ≤ |u| ∧ |u| ≤ j + n ∧
            ∀ t ∈ ((WeightedShifting.gI p ℓ (WeightedShifting.galoisPointVanishingIdeal p ι x)) ^ N).map (WeightedShifting.siegelSatake p n S u),
              ∀ y ∈ IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily
                (AutomorphicCohomology.coefficientModule A (mRep p k (V.comp (Subgroup.inclusion h))) ((rationalToAdelicGL₅ F n).comp Γ.subtype)) q, t • y = 0) :
    WholeGroupControl.IsWholeGroupControlled s ι E a n (2 * n) o V D := by
  obtain ⟨jI, hI⟩ := hI
  obtain ⟨Jf, hJf, o', W', hW'A, hflag⟩ := (hFl F p ι S a hSit.spl hSit.ov hSit.mem n o (Fin d) V hLo hVA).2
  have Cf : ∀ i, FaceControl s ι E a n (2 * n) (o' i) (W' i) D (fun σ => ∃ j ∈ σ, 0 < j) := fun i =>
    hTf F p ι E₀ S a E (o' i) (Fin d) (W' i) D hSit (hW'A i).1 (hW'A i).2
  have hGA' := hGA F p ι S E hSit.spl hSit.ov
  have hVir1 := (hVir F p ι S E hSit.spl hSit.ov a).1
  unfold FaceControl at Cf
  choose jf Cf using Cf
  refine ⟨jI ⊔ Finset.univ.sup jf, fun j hj => ?_⟩
  obtain ⟨BI, hI⟩ := hI j (le_sup_left.trans hj)
  choose Bf Cf using fun i => Cf i j ((Finset.le_sup (Finset.mem_univ i)).trans (le_sup_right.trans hj))
  refine ⟨(BI + 2 * n + j) ⊔ Finset.univ.sup Bf, fun m₀ hm₀ => ?_⟩
  set m0s : Pl F → ℕ := fun w => max (m₀ w) (m₀ (cP w)) with hm0s
  have hsym : ∀ w, m0s (cP w) = m0s w := fun w => by simp only [hm0s, UnitaryLift.conjPlace_conjPlace₆, max_comm]
  have hLv : E.IsDeepLevel m0s := fun w hw => (hm₀ w hw).trans (le_max_left _ _)
  obtain ⟨badI, hI⟩ := hI m0s hsym
  choose badf Cf using fun i => Cf i m0s hLv
  refine ⟨badI ∪ Finset.univ.biUnion badf, fun ℓ hℓ hE h hg => ?_⟩
  obtain ⟨NI, hI⟩ := hI ℓ hE.1 (fun x => hℓ (Finset.mem_union_left _ x)) hE.2.1
  choose Nf Cf using fun i => Cf i ℓ
    (fun x => hℓ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, x⟩))) hE h hg
  obtain ⟨c₀, M, hdiv⟩ := WholeGroupControl.twE_satU_gen_dvd_pow_mul_pow hNSt E j ℓ n hn
    (fun u i φ h1 h2 hG => (hGA'.2 ℓ j hE).2.1 n u i φ hn h1 h2 hG) h hg
  refine ⟨((c₀ + M + 1) * (E.l * NI + 1) + Finset.univ.sup Nf * (D + 1) * 2 ^ n) * (D + 1) * (D + 1),
    fun k m hk hm A hA => ?_⟩
  set ms : Pl F → ℕ := fun w => if w ∈ UnitaryTraceFormula.ovP F p then m w else m0s w with hms
  have hcPa : cP a ∈ UnitaryTraceFormula.ovP F p := (UnitarySimilitudeShimura.E.nat_mem_cPl a p).2 hSit.mem
  have hDs : Deep p a k m0s ms := by
    refine ⟨fun w hw => ?_, ?_, ?_, fun w hw h1 h2 => ?_⟩
    · show (if w ∈ UnitaryTraceFormula.ovP F p then m w else m0s w) = m0s w
      rw [if_neg hw]
    · show (if a ∈ UnitaryTraceFormula.ovP F p then m a else m0s a) = 0
      rw [if_pos hSit.mem]; exact hm.2.1
    · show (if cP a ∈ UnitaryTraceFormula.ovP F p then m (cP a) else m0s (cP a)) = 0
      rw [if_pos hcPa]; exact hm.2.2.1
    · show k * Module.finrank ℚ F ≤ (if w ∈ UnitaryTraceFormula.ovP F p then m w else m0s w)
      rw [if_pos hw]; exact hm.2.2.2 w hw h1 h2
  have hmms : ∀ w, m w ≤ ms w := fun w => by
    show m w ≤ (if w ∈ UnitaryTraceFormula.ovP F p then m w else m0s w)
    by_cases hw : w ∈ UnitaryTraceFormula.ovP F p
    · rw [if_pos hw]
    · rw [if_neg hw, hm.1 w hw]; exact le_max_left _ _
  have hLvs : E.IsDeepLevel ms := fun w hw => by
    have hw' : w ∉ UnitaryTraceFormula.ovP F p := fun h' => InteriorBoundaryAnnihilation.ovP_disjoint_of_prime_ne E.prime E.ne w h' hw
    show Module.finrank ℚ F ≤ (if w ∈ UnitaryTraceFormula.ovP F p then m w else m0s w)
    rw [if_neg hw']; exact hLv w hw
  obtain ⟨Γ, m', hΓ, hΓs, hnorm, hm'Γ, hDm', hAx⟩ := hI k ms hDs
  obtain ⟨JI, hJI, x, hxB, hxI⟩ := hAx A hA
  obtain ⟨Jz, hJz, z', hz'V, hz'⟩ := hVir1 E₀ n BI j JI x hn hxB
  choose Kf hKf zf hzf Cf using fun i => Cf i k m' hk hDm' A hA
  refine ⟨Jz ⊕ (Σ i, Kf i), inferInstance, Sum.elim z' (fun y => zf y.1 y.2), ?_, ?_⟩
  · rintro (i | ⟨i, y⟩)
    · exact ControlMonotonicity.vBr_mono_bounds E a _ (hz'V i) le_sup_left le_rfl
    · exact ControlMonotonicity.vBr_mono_bounds E a _ (hzf i y) ((Finset.le_sup (Finset.mem_univ i)).trans le_sup_right) le_rfl
  · intro hl q hq
    have hlev0 := hLevB F p ι S a hSit.spl hSit.ov hSit.mem n o (fun _ => 0) ms (fun w => Nat.zero_le _)
    have hCs : lev n S ms a o ≤ maximalLevel n S a o := hlev0.1
    have hΓcong : Γ ≤ cong n S ms := hΓs.trans inf_le_left
    have hcore := InteriorBoundaryAnnihilation.core_fix hBd hNil a o d V ms Γ hΓ hCs hΓs hnorm A k D
      (vanishingIdealPower E n h ((c₀ + M + 1) * (E.l * NI + 1)) z')
      ((vanishingIdealPower E n h (Finset.univ.sup Nf) (fun y : Σ i, Kf i => zf y.1 y.2)) ^ (D + 1))
      (fun q hq => by
        obtain ⟨u, hu1, hu2, hkill⟩ := hxI q hq
        exact InteriorAnnihilation₂.int_kill hTw ι E hSit.spl hSit.ov n ms Γ _ A q hLvs hΓcong hA x ℓ NI u hkill z' (hz' u hu2) h c₀ M
          (hdiv u hu1 hu2))
      (fun q hq Fl hne hU hch => by
        obtain ⟨i, σ, hσne, hσ, hk'⟩ := hflag m' Γ hΓ A k q Fl hDm'.2.1 hDm'.2.2.1 hm'Γ hne hU hch
        obtain ⟨j', hj'⟩ := hσne
        have := hk' (FaceControlBound.lev_inf_le_lev0 m' a (o' i) _) _ (fun j hj => ControlMonotonicity.kills_mono
          (Cf i σ ⟨j', hj', (hσ j' hj').1⟩ (fun j hj => Finset.mem_range.2 (hσ j hj).2) _ j (hj.trans hq))
          (ControlMonotonicity.control_mono E n h _ _ (FaceControlBound.familyVanishingIdeal_sigma_le zf i) (Finset.le_sup (Finset.mem_univ i))))
        exact ControlMonotonicity.kills_mono this (Ideal.pow_le_pow_right (by omega)))
    have hlev := hLevB F p ι S a hSit.spl hSit.ov hSit.mem n o m ms hmms
    have hnil := WholeGroupControl.nil_step hNil V (lev n S ms a o) (lev n S m a o) hCs hl hlev.1 hlev.2 A k q _
      (fun b hb => ControlMonotonicity.kills_mono (hcore b (hb.trans hq)) (Ideal.pow_le_pow_right (by omega : b + 1 ≤ D + 1)))
    refine ControlMonotonicity.kills_mono hnil ?_
    have h1 := ControlMonotonicity.control_mono E n h (Sum.elim z' (fun y : Σ i, Kf i => zf y.1 y.2)) z' (ControlMonotonicity.familyVanishingIdeal_sumElim_le_left _ _)
      (le_refl ((c₀ + M + 1) * (E.l * NI + 1)))
    have h2 : vanishingIdealPower E n h (Finset.univ.sup Nf * (D + 1)) (Sum.elim z' (fun y : Σ i, Kf i => zf y.1 y.2)) ≤
        (vanishingIdealPower E n h (Finset.univ.sup Nf) (fun y : Σ i, Kf i => zf y.1 y.2)) ^ (D + 1) := by
      unfold vanishingIdealPower
      rw [pow_mul]
      exact Ideal.pow_right_mono (Ideal.pow_right_mono (Ideal.mul_mono_right (Ideal.map_mono (ControlMonotonicity.familyVanishingIdeal_sumElim_le_right _ _))) _) _
    exact WholeGroupControl.pow_split _ _ _ _ _ (2 ^ n) (D + 1) (q + 1) h1 h2 (by omega)
end WholeGroupControlCore
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open WeightedShifting (HeckeRingGLAwayS Kills hyperspecialAwayLevel IsSphG)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace BaseLevelComparison
open ControlMonotonicity
theorem lev_le_lev0₂ {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)} {n : ℕ} (m : Pl F → ℕ) (a : Pl F)
    (o : Pl F → Fin n → ℕ) : lev n S m a o ≤ maximalLevel n S a o := by
  have := FaceControlBound.lev_inf_le_lev0 (S := S) m a o ⊤
  rwa [inf_top_eq] at this
set_option maxHeartbeats 1000000 in
theorem fullLevelVirtualTraceOfIntegral_proof : FullLevelVirtualTraceOfInputs := by
  intro s n hn hBd hNil hCoh hNSt hGA hVir devissage_on_support_dimension hLevB hDec hFl hTw hIS hTf F _ _ p _ ι E₀ S a E o δ _ _ W D hSit hL hA
  obtain ⟨o0, hLo0, hInt⟩ := hIS F p ι E₀ S a hSit
  obtain ⟨W0, hW0A, htr⟩ := (hFl F p ι S a hSit.spl hSit.ov hSit.mem n o δ W hL hA).1 o0 hLo0
  obtain ⟨r, d, lam, V, X, Y, e, hVi, hsum⟩ := hDec F p ι S a hSit.spl hSit.ov hSit.mem n o0 δ W0 hW0A
  have C : ∀ i, WholeGroupControl.IsWholeGroupControlled s ι E a n (2 * n) o0 (V i) D := fun i =>
    WholeGroupControlCore.exists_blkL_points_and_shift hn hBd hNil hNSt hGA hVir hLevB hFl hTw hTf E hSit o0 hLo0 (d i) (V i) D (hVi i).2.2.1
      (hInt (lam i) (d i) (V i) D (hVi i).1 (hVi i).2.1)
  apply WholeGroupControl.ctl_empty_of_isWholeGroupControlled
  unfold WholeGroupControl.IsWholeGroupControlled at C
  choose j₁ C using C
  refine ⟨Finset.univ.sup j₁, fun j hj => ?_⟩
  choose B₁ C using fun i => C i j ((Finset.le_sup (Finset.mem_univ i)).trans hj)
  refine ⟨Finset.univ.sup B₁, fun m₀ hm₀ => ?_⟩
  choose bad₁ C using fun i => C i m₀ hm₀
  refine ⟨Finset.univ.biUnion bad₁, fun ℓ hℓ hE h hg => ?_⟩
  choose N₁ C using fun i => C i ℓ (fun x => hℓ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, x⟩)) hE h hg
  refine ⟨Finset.univ.sup N₁ + e, fun k m hk hm A hA' => ?_⟩
  choose K₁ hK₁ z₁ hz₁ C using fun i => C i k m hk hm A hA'
  refine ⟨Σ i, K₁ i, inferInstance, fun y => z₁ y.1 y.2,
    fun y => vBr_mono_bounds E a _ (hz₁ y.1 y.2) (Finset.le_sup (Finset.mem_univ y.1)) le_rfl, fun hl q hq => ?_⟩
  have hC0 : lev n S m a o0 ≤ maximalLevel n S a o0 := lev_le_lev0₂ m a o0
  refine htr m hl hC0 A k q _ hm.2.1 hm.2.2.1 ?_
  have hdev := (devissage_on_support_dimension p (HeckeRingGLAwayS p n S) (GLa F n) (lev n S m a o0) δ (hyperspecialAwayLevel p n S) A ((rationalToAdelicGL₅ F n).comp (lev n S m a o0).subtype)
    (W0.comp (Subgroup.inclusion hC0)) (vanishingIdealPower E n h (Finset.univ.sup N₁) (fun y : Σ i, K₁ i => z₁ y.1 y.2)) k q).1
    (Fin r) (fun i => Fin (d i)) (fun i => (V i).comp (Subgroup.inclusion hC0)) X Y e
    (fun i γ => (hVi i).2.2.2 (Subgroup.inclusion hC0 γ)) hsum
    (fun i => kills_mono (C i hC0 q hq) (control_mono E n h _ _ (FaceControlBound.familyVanishingIdeal_sigma_le z₁ i) (Finset.le_sup (Finset.mem_univ i))))
  refine kills_mono hdev ?_
  unfold vanishingIdealPower
  rw [pow_add, mul_comm]
  exact Ideal.mul_mono_left (FaceIdealControl.span_mul_le_p p h _ e)
end BaseLevelComparison
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open WeightedShifting (HeckeRingGLAwayS Kills hyperspecialAwayLevel IsSphG)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace PadicNormEstimates₂
open ControlMonotonicity
theorem norm_p_lt (p : ℕ) [Fact p.Prime] : ‖(p : Ql p)‖ < 1 := by
  have : (p : Ql p) = ((p : ℚ_[p]) : Ql p) := by simp
  rw [this, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one
theorem norm_p_pos (p : ℕ) [Fact p.Prime] : 0 < ‖(p : Ql p)‖ :=
  norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
theorem le_pow_of_mul_pow_le_mul_pow (a b π : ℝ) (e m : ℕ) (he : 0 < e) (ha : 0 ≤ a) (hb : 0 < b) (hπ : 0 ≤ π)
    (h : (b * a) ^ e ≤ (π ^ m * b) ^ e) : a ≤ π ^ m := by
  have h1 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) he.ne').1 h
  rw [mul_comm (π ^ m)] at h1
  exact le_of_mul_le_mul_left h1 hb
theorem thP_incV_eq_aeval_satake {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {S : Finset (Pl F)}
    (E : Eta p S) {N : ℕ} (hN : 0 < N) (P : Cusp F (Fin N)) (t : MvPolynomial E.W (Ol p)) :
    WeightedShifting.thP p ι N S P (incV E N t) = aeval (fun w : E.W => ι.symm (UnitaryTraceFormula.ev w.1.1 N 1 (AutomorphicTensorProduct.sat (P.loc w.1.1)))) t := by
  have e : (WeightedShifting.thP p ι N S P).comp (incV E N) = aeval (fun w : E.W => ι.symm (UnitaryTraceFormula.ev w.1.1 N 1 (AutomorphicTensorProduct.sat (P.loc w.1.1)))) := by
    apply MvPolynomial.algHom_ext
    intro w
    simp only [AlgHom.comp_apply, incV, aeval_X]
    rw [WeightedShifting.tv, if_neg one_ne_zero, dif_pos ⟨w.1.2.1, w.1.2.2, hN⟩]
    simp [WeightedShifting.thP, aeval_X]
  exact DFunLike.congr_fun e t
end PadicNormEstimates₂
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open WeightedShifting (HeckeRingGLAwayS Kills hyperspecialAwayLevel IsSphG)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace HighestWeightAuxiliary
open ControlMonotonicity PadicNormEstimates₂
set_option maxHeartbeats 1000000 in
theorem auxiliary_statement_of : VirtualTraceConsequence := by
  intro s hAct hGA hGP hEig hTw F _ _ p _ ι E₀ N P wt S a E hN hSit hWt hSph hLev
  obtain ⟨o, δ, hδF, hδD, W, D, m₁, hLo, hWA, hE⟩ := hEig F p ι S a hSit.spl hSit.ov hSit.mem N P wt hN hWt hSph hLev
    ⟨E.q₀, E.prime, E.ne, E.mem⟩
  obtain ⟨j₀, C⟩ := hTw N hN F p ι E₀ S a E o δ W D hSit hLo hWA
  obtain ⟨j₁, hGen⟩ := hGP F p ι S E hSit.spl hSit.ov N P wt hN hWt hSph
  obtain ⟨B, C⟩ := C (max j₀ j₁) (le_max_left _ _)
  refine ⟨B, fun mm => ?_⟩
  have hLv : E.IsDeepLevel (fun w => max (m₁ w) (Module.finrank ℚ F)) := fun w _ => le_max_right _ _
  obtain ⟨bad, C⟩ := C _ hLv
  have hGA' := hGA F p ι S E hSit.spl hSit.ov
  obtain ⟨ℓ, hℓ, hEl⟩ := hGA'.1 bad
  obtain ⟨h, hg⟩ := (hGA'.2 ℓ (max j₀ j₁) hEl).1 N
  obtain ⟨N', C⟩ := C ℓ hℓ hEl h hg
  obtain ⟨c, k₀, hE'⟩ := hE (fun w => max (m₁ w) (Module.finrank ℚ F)) (fun w => le_max_left _ _)
  have hth : WeightedShifting.thP p ι N S P h ≠ 0 := (hg _).2 (hGen (max j₀ j₁) (le_max_right _ _) ℓ hEl)
  have hy : 0 < ‖(p : Ql p)‖ * ‖WeightedShifting.thP p ι N S P h‖ := mul_pos (norm_p_pos p) (norm_pos_iff.2 hth)
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one
    (show 0 < (‖(p : Ql p)‖ ^ mm * (‖(p : Ql p)‖ * ‖WeightedShifting.thP p ι N S P h‖)) ^ ((N' + 1) * (D + 1)) by
      have := norm_p_pos p; positivity) (norm_p_lt p)
  set k := n₀ + c + k₀ + 1 with hk
  set ml : Pl F → ℕ := fun w => if w ∈ UnitaryTraceFormula.ovP F p then (if w = a ∨ w = cP a then 0 else k * Module.finrank ℚ F)
    else max (m₁ w) (Module.finrank ℚ F) with hml
  have hcPa : cP a ∈ UnitaryTraceFormula.ovP F p := (UnitarySimilitudeShimura.E.nat_mem_cPl a p).2 hSit.mem
  have hD : Deep p a k (fun w => max (m₁ w) (Module.finrank ℚ F)) ml := by
    refine ⟨fun w hw => ?_, ?_, ?_, fun w hw h1 h2 => ?_⟩
    · simp only [hml, if_neg hw]
    · simp only [hml, if_pos hSit.mem, true_or, if_true]
    · simp only [hml, if_pos hcPa, or_true, if_true]
    · simp only [hml, if_pos hw, h1, h2, or_self, if_false, le_refl]
  obtain ⟨A, hA⟩ := hAct F p N S
  obtain ⟨J, hJ, z, hzV, hK⟩ := C k ml (by omega) hD A hA
  refine ⟨J, hJ, z, hzV, fun t ht => ?_⟩
  have hl := FaceControlBound.lev_inf_le_lev0 (S := S) ml a o (AutomorphicCohomology.standardParabolic F N ∅)
  have hkill : ∀ j ≤ D, Kills (vanishingIdealPower E N h (N' + 1) z) (TorsionLatticeCohomology A hl W k j) := fun q hq =>
    kills_mono (hK ∅ trivial (Finset.empty_subset _) hl q hq) (control_mono E N h z z le_rfl (Nat.le_succ _))
  have hmem : ((p : HeckeRingGLAwayS p N S) * h * incV E N t) ^ (N' + 1) ∈ vanishingIdealPower E N h (N' + 1) z :=
    Ideal.pow_mem_pow (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.mem_map_of_mem _ ht)) _
  have hb := hE' k (by omega) ml hD hl A hA _ hkill _ hmem
  simp only [map_pow, map_mul, map_natCast, norm_pow, norm_mul] at hb
  rw [← pow_mul] at hb
  rw [← thP_incV_eq_aeval_satake ι E hN P t]
  refine le_pow_of_mul_pow_le_mul_pow _ _ _ ((N' + 1) * (D + 1)) mm (by positivity) (norm_nonneg _) hy (norm_nonneg _) ?_
  refine le_trans hb (le_trans (pow_le_pow_of_le_one (norm_nonneg _) (norm_p_lt p).le (by omega : n₀ ≤ k - c)) hn₀.le)
end HighestWeightAuxiliary
end NonPolarizableAndCovers.J
end
end
section
namespace NonPolarizableAndCovers.J
theorem boundaryVirtualTraceInduction_holds : BoundaryVirtualTraceInduction := FiniteFaceControl.boundaryVirtualTraceInduction_of
theorem fullLevelVirtualTraceOfIntegral_holds : FullLevelVirtualTraceOfInputs := BaseLevelComparison.fullLevelVirtualTraceOfIntegral_proof
theorem virtualTraceRankInduction_holds : VirtualTraceRankInduction := ParabolicRankInduction.virtualTrace_all_ranks_of_induction
theorem auxiliary_statement_holds₈ : VirtualTraceConsequence := HighestWeightAuxiliary.auxiliary_statement_of
end NonPolarizableAndCovers.J
end
