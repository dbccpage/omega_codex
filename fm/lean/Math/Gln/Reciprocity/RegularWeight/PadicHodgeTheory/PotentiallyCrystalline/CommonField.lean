import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.InducedCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.BlockDiagonalBasis
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.WeilDeligneFrobenius
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.ResidueDegrees
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.Statement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.SecondLifting
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace NormFunctor
namespace CommonCrystallineField

theorem res_comp {l : ℕ} [Fact l.Prime] (j : Qb →+* Ql l) (s : G) (γ : PadicHodge.Γ l) :
    PadicHodge.res (j.comp (s : Qb →+* Qb)) γ = s⁻¹ * PadicHodge.res j γ * s := by
  ext x
  apply (j.comp (s : Qb →+* Qb)).injective
  rw [PadicHodge.res_spec]
  simp [PadicHodge.res_spec]

theorem dec_conj {P : Ideal Zb} {s g : G} (hg : g ∈ Dec (s • P)) : s⁻¹ * g * s ∈ Dec P := by
  simp only [Dec, MulAction.mem_stabilizer_iff] at hg ⊢
  rw [mul_smul, mul_smul, hg, inv_smul_smul]

theorem gen_mul {n l : ℕ} [Fact l.Prime] {H : Subgroup G} {R : Rep n (Ol l)} (h : IsRep H R) {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) : gen R (a * b) = gen R a * gen R b := by
  simp [gen, h.1 a ha b hb]

theorem gen_inv {n l : ℕ} [Fact l.Prime] {H : Subgroup G} {R : Rep n (Ol l)} (h : IsRep H R) {a : G}
    (ha : a ∈ H) : gen R a⁻¹ = (gen R a)⁻¹ := by
  have h1 : gen R 1 = 1 := by
    have := gen_mul h (one_mem H) (one_mem H)
    rw [one_mul] at this
    exact (mul_eq_left.1 this.symm)
  have := gen_mul h (inv_mem ha) ha
  rw [inv_mul_cancel, h1] at this
  exact eq_inv_of_mul_eq_one_left this.symm

theorem crys_N {p n : ℕ} [Fact p.Prime] {K : Fld} {μ' : HodgeTateWeightFamily p} {R' : Rep n (Ol p)} (fK : FiniteDimensional ℚ K)
    (rep : IsRep (Gal K) R') (pc : DeRhamReciprocity.IsPotCrystallineWithWeights K μ' R') :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ L' : Fld, K ≤ L' → FiniteDimensional ℚ L' →
      (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → AutomorphyLiftingStatement.loc L' P ≤ Gal N) →
      ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
        IsOpen (PadicHodge.localGaloisComap j L' P : Set (PadicHodge.Γ p)) ∧ PadicHodge.Crys (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j R') := by
  obtain ⟨T, hT1, -, hT3⟩ := AutomorphyLiftingStatement.reps fK (fun P => P.IsMaximal ∧ (p : Zb) ∈ P) {p}
    (fun P h => ⟨h.1, fun o => o p (Finset.mem_singleton_self p) Fact.out h.2⟩)
  have ex : ∀ P : T, ∃ k', K ≤ k' ∧ FiniteDimensional ℚ k' ∧ PadicHodge.D.cris n p k' P.1 R' :=
    fun P => (pc P.1 (hT1 P.1 P.2).1 (hT1 P.1 P.2).2).1
  choose kk hkK hkfd hkc using ex
  obtain ⟨N, fN, nN, hN⟩ := WeilDeligneTheory.exists_big kk hkfd
  refine ⟨N, fN, fun L' hKL fL' hloc P j hP hp hj => ?_⟩
  have op := ((PadicHodge.trans p).op P j L' hj fL').1
  refine ⟨op, ?_⟩
  obtain ⟨P0, hP0T, s, hs, rfl⟩ := hT3 P ⟨hP, hp⟩
  have hj0 : PadicHodge.Ind (j.comp (s : Qb →+* Qb)) P0 := by
    have := DworkFamily.CyclotomicCyclicStep.ind_comp hj s
    rwa [inv_smul_smul] at this
  have hc := (hkc ⟨P0, hP0T⟩).2 _ hj0
  have hLK : Gal L' ≤ Gal K := Gal_anti hKL
  refine ((PadicHodge.local_admissibility_laws p).res n _ _ _ _ (gen R' s) 1 op (fun γ hγ => ?_) (fun γ hγ => ?_)).1 hc
  · simp only [inv_one, one_mul, mul_one, PadicHodge.localGaloisComap, Subgroup.mem_comap] at hγ ⊢
    rw [res_comp]
    have hy := hγ
    simp only [AutomorphyLiftingStatement.loc, Subgroup.mem_inf] at hy ⊢
    have hyN : PadicHodge.res j γ ∈ Gal N := hloc _ hP hp hγ
    refine ⟨dec_conj hy.1, hN ⟨P0, hP0T⟩ ?_⟩
    have := nN.conj_mem _ hyN s⁻¹
    rwa [inv_inv] at this
  · simp only [inv_one, one_mul, mul_one, PadicHodge.localPullbackRep]
    have hy : PadicHodge.res j γ ∈ Gal K := hLK (inf_le_right (a := Dec (s • P0)) hγ)
    rw [res_comp, gen_mul rep (mul_mem (inv_mem hs) hy) hs, gen_mul rep (inv_mem hs) hy, gen_inv rep hs]
    group

end CommonCrystallineField
end NormFunctor
end
end
section

open scoped Matrix Classical
open PadicHodge Polynomial

noncomputable section
namespace NormFunctor
namespace WeilDeligneEigenvalues₂
variable {p : ℕ} [Fact p.Prime]

theorem inW {g : Γ p} {a b : ℕ} (h : Deg g a b) : SemistableCompatibility.InWeilGroup g := ⟨a, b, h⟩

theorem wd_res {n : ℕ} {H H' : Subgroup (Γ p)} {ρ : LRep p n} {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
    {N : Matrix (Fin n) (Fin n) (Qp p)} (h : IsWeilDeligneRepOf H ρ r N) (ho : IsOpen (H' : Set (Γ p))) (hle : H' ≤ H) :
    IsWeilDeligneRepOf H' ρ r N := by
  have := ((PadicHodge.local_admissibility_laws p).res n H H' ρ ρ 1 1 ho (fun g hg => by simpa using hle hg) (fun g hg => by simp)).2.2.2.2 r N h
  simpa using this

theorem eig_vec {n : ℕ} {M : Matrix (Fin n) (Fin n) (Qp p)} {a : Qp p} (h : M.charpoly.IsRoot a) :
    ∃ v ≠ 0, M *ᵥ v = a • v := by
  rw [IsRoot, Matrix.eval_charpoly] at h
  obtain ⟨v, hv, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at e
  rw [← e]; ext i; simp [Matrix.mulVec_diagonal]

theorem root_of_vec {n : ℕ} {M : Matrix (Fin n) (Fin n) (Qp p)} {a : Qp p} {v : Fin n → Qp p} (hv : v ≠ 0)
    (e : M *ᵥ v = a • v) : M.charpoly.IsRoot a := by
  rw [IsRoot, Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, e]; ext i; simp

theorem root_pow {n : ℕ} {M : Matrix (Fin n) (Fin n) (Qp p)} {a : Qp p} (h : M.charpoly.IsRoot a) (k : ℕ) :
    (M ^ k).charpoly.IsRoot (a ^ k) := by
  obtain ⟨v, hv, e⟩ := eig_vec h
  refine root_of_vec hv ?_
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']

theorem root_conj {n : ℕ} {M M' : Matrix (Fin n) (Fin n) (Qp p)} (Y : GL (Fin n) (Qp p)) (e : M' * Y.val = Y.val * M) :
    M'.charpoly = M.charpoly := by
  have : M' = Y.val * M * Y⁻¹.val := by
    rw [← e, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [this, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

theorem diag_ne {n : ℕ} {M : Matrix (Fin n) (Fin n) (Qp p)} (hT : M.BlockTriangular id) (hu : IsUnit M) (i : Fin n) :
    M i i ≠ 0 := by
  have hd : M.det = ∏ i, M i i := Matrix.det_of_isUpperTriangular hT
  have h0 : M.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det M).1 hu |>.ne_zero
  rw [hd] at h0
  exact Finset.prod_ne_zero_iff.1 h0 i (Finset.mem_univ i)

theorem adm_root {n f : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {α : Fin n → Qp p}
    {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)} {N : Matrix (Fin n) (Fin n) (Qp p)}
    (hA : SemistableCompatibility.IsStableFlagFrobeniusEigenvalues H f ρ α) (hW : IsWeilDeligneRepOf H ρ r N) {g : Γ p} (hg : g ∈ H) (hd : Deg g 0 f) :
    ∀ i, α i ≠ 0 ∧ (r g).charpoly.IsRoot (α i) := by
  obtain ⟨-, hF⟩ := hA
  obtain ⟨-, Y, hY, -⟩ := hF r N hW
  obtain ⟨hT, hTd⟩ := hY g hg hd
  have hu : IsUnit (r g) := ((SemistableCompatibility.A.weilDeligneLaws_holds p).str n H ρ r N hW).2.1 g hg (inW hd)
  have hu' : IsUnit (Y⁻¹.val * r g * Y.val) := ((Y⁻¹).isUnit.mul hu).mul Y.isUnit
  have hne := diag_ne hT hu'
  have e : α = fun j => (Y⁻¹.val * r g * Y.val) j j := SemistableCompatibility.TupleSwapPath.diag_eq α _ hne hTd
  have cp : (Y⁻¹.val * r g * Y.val).charpoly = ∏ i, (X - C ((Y⁻¹.val * r g * Y.val) i i)) :=
    Matrix.charpoly_of_isUpperTriangular _ hT
  have cp' : (Y⁻¹.val * r g * Y.val).charpoly = (r g).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  intro i
  refine ⟨by rw [e]; exact hne i, ?_⟩
  rw [← cp', cp, IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [e]; simp)

theorem r_frob {n f : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
    {N : Matrix (Fin n) (Fin n) (Qp p)} (hS : SSt H ρ) (hW : IsWeilDeligneRepOf H ρ r N)
    {g h : Γ p} (hg : g ∈ H) (hh : h ∈ H) (hdg : Deg g 0 f) (hdh : Deg h 0 f) : r h = r g := by
  have d0 : Deg (g⁻¹ * h) 0 0 := SemistableCompatibility.SemistableTwistWeilDeligne.deg_comp hdg hdh
  have m : g⁻¹ * h ∈ H := mul_mem (inv_mem hg) hh
  have one : r (g⁻¹ * h) = 1 := ((PadicHodge.weilDeligne_laws (p := p)).cris n H ρ r N hW).2.1 hS _ m d0
  have := ((SemistableCompatibility.A.weilDeligneLaws_holds p).str n H ρ r N hW).2.2.1 g hg (g⁻¹ * h) m (inW hdg) (inW d0)
  rw [mul_inv_cancel_left, one, Matrix.mul_one] at this
  exact this

theorem r_pow {n f : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
    {N : Matrix (Fin n) (Fin n) (Qp p)} (hW : IsWeilDeligneRepOf H ρ r N) {g : Γ p} (hg : g ∈ H) (hd : Deg g 0 f) (k : ℕ) :
    r (g ^ (k + 1)) = r g ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have dk := PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hd (k + 1)
    rw [pow_succ g (k + 1), ((SemistableCompatibility.A.weilDeligneLaws_holds p).str n H ρ r N hW).2.2.1 _ (pow_mem hg _) g hg (inW dk) (inW hd), ih,
      ← pow_succ]

end WeilDeligneEigenvalues₂
end NormFunctor
end
end
section

open scoped Matrix Classical
open PadicHodge Polynomial

noncomputable section
namespace NormFunctor
namespace PureWeightLemmas
variable {p : ℕ} [Fact p.Prime]

theorem wt_bot {n : ℕ} (ι : Qp p ≃+* ℂ) {q : ℝ} {w : ℤ} {M : Matrix (Fin n) (Fin n) (Qp p)}
    (h : SemistableCompatibility.PurePair ι q w M 0) {i : ℕ} (hi : 0 < i) :
    SemistableCompatibility.weightSpace₃ ι M (q ^ (w + i)) = ⊥ ∧ SemistableCompatibility.weightSpace₃ ι M (q ^ (w - i)) = ⊥ := by
  have hb := h.2 i
  simp only [zero_pow hi.ne', Matrix.zero_mulVec] at hb
  constructor
  · rw [Submodule.eq_bot_iff]; intro x hx
    exact hb.injOn hx (Submodule.zero_mem _) rfl
  · rw [Submodule.eq_bot_iff]; intro x hx
    obtain ⟨y, -, hy⟩ := hb.surjOn hx
    exact hy.symm

theorem top_eq {n : ℕ} (ι : Qp p ≃+* ℂ) {q : ℝ} {w : ℤ} {M : Matrix (Fin n) (Fin n) (Qp p)}
    (h : SemistableCompatibility.PurePair ι q w M 0) : SemistableCompatibility.weightSpace₃ ι M (q ^ w) = ⊤ := by
  rw [eq_top_iff, ← h.1]
  refine iSup_le fun i => ?_
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · have := (wt_bot ι h (i := i.natAbs) (by omega)).2
    have e : w - (i.natAbs : ℤ) = w + i := by omega
    rw [e] at this; rw [this]; exact bot_le
  · simp
  · have := (wt_bot ι h (i := i.natAbs) (by omega)).1
    have e : w + (i.natAbs : ℤ) = w + i := by omega
    rw [e] at this; rw [this]; exact bot_le

theorem pure_abs {n : ℕ} (ι : Qp p ≃+* ℂ) {q : ℝ} {w : ℤ} {M : Matrix (Fin n) (Fin n) (Qp p)}
    (h : SemistableCompatibility.PurePair ι q w M 0) {a : Qp p} (ha : M.charpoly.IsRoot a) : ‖ι a‖ ^ 2 = q ^ w := by
  by_contra hne
  obtain ⟨v, hv, e⟩ := WeilDeligneEigenvalues₂.eig_vec ha
  have hmem : v ∈ Module.End.maxGenEigenspace (Matrix.toLin' M) a :=
    Module.End.eigenspace_le_maxGenEigenspace ((Module.End.mem_eigenspace_iff (f := Matrix.toLin' M)).2 (by
      rw [Matrix.toLin'_apply]; exact e))
  have h1 : v ∈ ⨆ b ∈ {b : Qp p | ‖ι b‖ ^ 2 = q ^ w}, Module.End.maxGenEigenspace (Matrix.toLin' M) b := by
    have := top_eq ι h
    unfold SemistableCompatibility.weightSpace₃ at this
    rw [this]; exact Submodule.mem_top
  have hle : (⨆ b ∈ {b : Qp p | ‖ι b‖ ^ 2 = q ^ w}, Module.End.maxGenEigenspace (Matrix.toLin' M) b) ≤
      ⨆ (b : Qp p) (_ : b ≠ a), Module.End.maxGenEigenspace (Matrix.toLin' M) b :=
    iSup₂_mono' fun b hb => ⟨b, fun e => hne (e ▸ hb), le_rfl⟩
  have hd := (Module.End.independent_maxGenEigenspace (Matrix.toLin' M)) a
  exact hv (Submodule.disjoint_def.1 hd v hmem (hle h1))

theorem no_ratio {n f : ℕ} (ι : Qp p ≃+* ℂ) {H : Subgroup (Γ p)} {ρ : LRep p n} {α : Fin n → Qp p}
    (ho : IsOpen (H : Set (Γ p))) (hf : PeriodModule.RDx H f) (hS : SSt H ρ) (hC : Crys H ρ) (hA : SemistableCompatibility.IsStableFlagFrobeniusEigenvalues H f ρ α)
    (hP : ∃ Hp w, SemistableCompatibility.IsWeilDelignePure ι w Hp ρ) : ∀ i i', α i ≠ (p : Qp p) ^ f * α i' := by
  obtain ⟨Hp, w, rP, NP, hWP, hpure⟩ := hP
  have hoP : IsOpen (Hp : Set (Γ p)) := hWP.1.1
  obtain ⟨r, J, hW⟩ := (SemistableCompatibility.A.weilDeligneLaws_holds p).ex n H H ρ hS.1 le_rfl hS
  have hN0 := ((PadicHodge.weilDeligne_laws (p := p)).cris n H ρ r _ hW).1.1 ⟨H, le_rfl, hC⟩
  rw [hN0] at hW
  obtain ⟨g, hg, hd⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex ho hf
  have hroots := WeilDeligneEigenvalues₂.adm_root hA hW hg hd
  have ho2 : IsOpen ((Hp ⊓ H : Subgroup (Γ p)) : Set (Γ p)) := by
    rw [Subgroup.coe_inf]; exact hoP.inter ho
  obtain ⟨f2, hf2⟩ := PeriodModule.ResidueDegreeRestriction.exists_least_residueDegree ho2
  obtain ⟨g2, hg2, hd2⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex ho2 hf2
  obtain ⟨k, hk⟩ := PeriodModule.ResidueDegreeRestriction.least_residueDegree_dvd inf_le_right hf hf2
  have hfTwoPos : 0 < f2 := hf2.1.1
  have fpos : 0 < f := hf.1.1
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by rcases k with _ | k <;> simp_all⟩
  have W2 := WeilDeligneEigenvalues₂.wd_res hW ho2 inf_le_right
  have WP2 := WeilDeligneEigenvalues₂.wd_res hWP ho2 inf_le_left
  obtain ⟨Y, hY1, hY2⟩ := (SemistableCompatibility.A.weilDeligneLaws_holds p).uq n _ ρ r 0 rP NP W2 WP2
  have NP0 : NP = 0 := by
    rw [Matrix.mul_zero] at hY1
    have := congrArg (· * Y⁻¹.val) hY1
    simpa [Matrix.mul_assoc] using this
  have hpp := hpure g2 (Subgroup.mem_inf.1 hg2).1 f2 hfTwoPos hd2
  rw [NP0] at hpp
  have cpe : (rP g2).charpoly = (r g2).charpoly := WeilDeligneEigenvalues₂.root_conj Y (hY2 g2 hg2 (WeilDeligneEigenvalues₂.inW hd2))
  have dk : Deg (g ^ (k + 1)) 0 f2 := by
    have := PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hd (k + 1)
    rw [zero_mul, ← hk] at this; exact this
  have rk : r g2 = r g ^ (k + 1) := by
    rw [WeilDeligneEigenvalues₂.r_frob hS hW (pow_mem hg _) (Subgroup.mem_inf.1 hg2).2 dk hd2, WeilDeligneEigenvalues₂.r_pow hW hg hd k]
  have wt : ∀ i, ‖ι (α i)‖ ^ (2 * (k + 1)) = ((p : ℝ) ^ f2) ^ w := by
    intro i
    have := pure_abs ι hpp (a := α i ^ (k + 1)) (by rw [cpe, rk]; exact WeilDeligneEigenvalues₂.root_pow (hroots i).2 _)
    rw [map_pow, norm_pow, ← pow_mul, mul_comm] at this
    exact this
  intro i i' e
  have n1 : ‖ι (α i)‖ = ‖ι (α i')‖ := by
    have := (wt i).trans (wt i').symm
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by omega)).1 this
  rw [e, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast] at n1
  have n0 : ‖ι (α i')‖ ≠ 0 := by
    rw [norm_ne_zero_iff, _root_.map_ne_zero]; exact (hroots i').1
  have h1 : (p : ℝ) ^ f = 1 := by
    have := mul_right_cancel₀ n0 (n1.trans (one_mul _).symm)
    exact this
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have := one_lt_pow₀ hp fpos.ne'
  linarith

end PureWeightLemmas
end NormFunctor
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace NormFunctor
namespace ResidueDegreeConjugation
variable {p : ℕ} [Fact p.Prime]

theorem residueDegree_iff_of_conj {H H0 : Subgroup (PadicHodge.Γ p)} (γ : PadicHodge.Γ p) (hiff : ∀ δ, δ ∈ H ↔ γ⁻¹ * δ * γ ∈ H0) (f : ℕ) :
    EichlerShimuraIwahori.ResidueFieldDegreeDivides H f ↔ EichlerShimuraIwahori.ResidueFieldDegreeDivides H0 f := by
  constructor
  · rintro ⟨f0, h⟩
    refine ⟨f0, fun x hx hn => ?_⟩
    have hy : ∀ δ ∈ H, δ (γ x) = γ x := by
      intro δ hδ
      have := hx _ ((hiff δ).1 hδ)
      simp only [AlgEquiv.mul_apply] at this
      calc δ (γ x) = γ (γ⁻¹ (δ (γ x))) := by simp
        _ = γ x := by rw [this]
    have := h (γ x) hy (by rwa [PadicHodge.norm_gal])
    rwa [← map_pow, ← map_sub, PadicHodge.norm_gal] at this
  · rintro ⟨f0, h⟩
    refine ⟨f0, fun y hy hn => ?_⟩
    have hx : ∀ ε ∈ H0, ε (γ⁻¹ y) = γ⁻¹ y := by
      intro ε hε
      have hm : γ * ε * γ⁻¹ ∈ H := (hiff _).2 (by simpa [mul_assoc] using hε)
      have := hy _ hm
      simp only [AlgEquiv.mul_apply] at this
      have e := congrArg (γ⁻¹ : PadicHodge.Γ p) this
      simpa using e
    have := h (γ⁻¹ y) hx (by rwa [PadicHodge.norm_gal])
    rwa [← map_pow, ← map_sub, PadicHodge.norm_gal] at this

theorem rdx_of_conj {H H0 : Subgroup (PadicHodge.Γ p)} (γ : PadicHodge.Γ p) (hiff : ∀ δ, δ ∈ H ↔ γ⁻¹ * δ * γ ∈ H0) {f : ℕ}
    (h : PeriodModule.RDx H f) : PeriodModule.RDx H0 f :=
  ⟨(residueDegree_iff_of_conj γ hiff f).1 h.1, fun f' hf' => h.2 f' ((residueDegree_iff_of_conj γ hiff f').2 hf')⟩

theorem e3_ex {n : ℕ} {K L' : Fld} {R' : Rep n (Ol p)} (rep : IsRep (Gal K) R') (hKL : K ≤ L')
    (fL' : FiniteDimensional ℚ L')
    (hC : ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
        IsOpen (PadicHodge.localGaloisComap j L' P : Set (PadicHodge.Γ p)) ∧ PadicHodge.SSt (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j R')) :
    ∃ E₃ : PadicHodge.PadicCoeffField p, FiniteDimensional ℚ_[p] E₃ ∧ ∀ (P : Ideal Zb) (j : Qb →+* Ql p) (f : ℕ), P.IsMaximal →
      (p : Zb) ∈ P → PadicHodge.Ind j P → PeriodModule.RDx (PadicHodge.localGaloisComap j L' P) f →
      ∀ α, SemistableCompatibility.IsStableFlagFrobeniusEigenvalues (PadicHodge.localGaloisComap j L' P) f (PadicHodge.localPullbackRep j R') α → ∀ i, α i ∈ E₃ := by
  obtain ⟨T, hT1, -, hT3⟩ := AutomorphyLiftingStatement.reps fL' (fun P => P.IsMaximal ∧ (p : Zb) ∈ P) {p}
    (fun P h => ⟨h.1, fun o => o p (Finset.mem_singleton_self p) Fact.out h.2⟩)
  have ex : ∀ P0 : T, ∃ (j0 : Qb →+* Ql p) (r0 : PadicHodge.Γ p → Matrix (Fin n) (Fin n) (PadicHodge.Qp p))
      (N0 : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) (f0 : ℕ) (g0 : PadicHodge.Γ p),
      PadicHodge.Ind j0 P0.1 ∧ PadicHodge.IsWeilDeligneRepOf (PadicHodge.localGaloisComap j0 L' P0.1) (PadicHodge.localPullbackRep j0 R') r0 N0 ∧ PeriodModule.RDx (PadicHodge.localGaloisComap j0 L' P0.1) f0 ∧
      g0 ∈ PadicHodge.localGaloisComap j0 L' P0.1 ∧ PadicHodge.Deg g0 0 f0 := by
    intro P0
    obtain ⟨hmax, hp⟩ := hT1 P0.1 P0.2
    obtain ⟨j0, hj0⟩ := (PadicHodge.trans p).ex P0.1 hmax hp
    obtain ⟨op, hS⟩ := hC P0.1 j0 hmax hp hj0
    obtain ⟨r0, J, hW⟩ := (SemistableCompatibility.A.weilDeligneLaws_holds p).ex n _ _ _ hS.1 le_rfl hS
    obtain ⟨f0, hf0⟩ := PeriodModule.ResidueDegreeRestriction.exists_least_residueDegree op
    obtain ⟨g0, hg0, hd0⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex op hf0
    exact ⟨j0, r0, _, f0, g0, hj0, hW, hf0, hg0, hd0⟩
  choose j0 r0 N0 f0 g0 hj0 hW0 hf0 hg0 hd0 using ex
  let S : Finset (PadicHodge.Qp p) := T.attach.biUnion fun P0 => (r0 P0 (g0 P0)).charpoly.roots.toFinset
  refine ⟨IntermediateField.adjoin ℚ_[p] (S : Set (PadicHodge.Qp p)), ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  intro P j f hP hp hj hf α hA i
  obtain ⟨P0, hP0T, s, hs, rfl⟩ := hT3 P ⟨hP, hp⟩
  have hj1 : PadicHodge.Ind (j.comp (s : Qb →+* Qb)) P0 := by
    have := DworkFamily.CyclotomicCyclicStep.ind_comp hj s
    rwa [inv_smul_smul] at this
  obtain ⟨hmax0, hp0⟩ := hT1 P0 hP0T
  obtain ⟨γ0, hγ0⟩ := LarsenPink.exists_gal hmax0 (hj0 ⟨P0, hP0T⟩) hj1
  have hrel : ∀ δ, PadicHodge.res (j0 ⟨P0, hP0T⟩) (γ0⁻¹ * δ * γ0) = s⁻¹ * PadicHodge.res j δ * s := fun δ => by
    rw [← LarsenPink.res_conj hγ0, CommonCrystallineField.res_comp]
  have hLK : Gal L' ≤ Gal K := Gal_anti hKL
  have hiff : ∀ δ, δ ∈ PadicHodge.localGaloisComap j L' (s • P0) ↔ γ0⁻¹ * δ * γ0 ∈ PadicHodge.localGaloisComap (j0 ⟨P0, hP0T⟩) L' P0 := by
    intro δ
    simp only [PadicHodge.localGaloisComap, Subgroup.mem_comap, AutomorphyLiftingStatement.loc, Subgroup.mem_inf]
    rw [hrel]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨CommonCrystallineField.dec_conj h1, mul_mem (mul_mem (inv_mem hs) h2) hs⟩
    · rintro ⟨h1, h2⟩
      have e : PadicHodge.res j δ = s * (s⁻¹ * PadicHodge.res j δ * s) * s⁻¹ := by group
      refine ⟨?_, ?_⟩
      · have := CommonCrystallineField.dec_conj (s := s⁻¹) (P := s • P0) (g := s⁻¹ * PadicHodge.res j δ * s) (by rwa [inv_smul_smul])
        rw [inv_inv] at this
        rwa [← e] at this
      · rw [e]; exact mul_mem (mul_mem hs h2) (inv_mem hs)
  obtain ⟨op, -⟩ := hC _ j hP hp hj
  obtain ⟨-, hS0⟩ := hC P0 _ hmax0 hp0 (hj0 ⟨P0, hP0T⟩)
  have hWH := ((PadicHodge.local_admissibility_laws p).res n _ _ (PadicHodge.localPullbackRep (j0 ⟨P0, hP0T⟩) R') (PadicHodge.localPullbackRep j R') (gen R' s) γ0 op
    (fun δ hδ => (hiff δ).1 hδ) (fun δ hδ => ?_)).2.2.2.2 _ _ (hW0 ⟨P0, hP0T⟩)
  · obtain ⟨g', hg', hd'⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex op hf
    have hroot := (WeilDeligneEigenvalues₂.adm_root hA hWH hg' hd' i).2
    have hff : f = f0 ⟨P0, hP0T⟩ := by
      have h1 := rdx_of_conj γ0 hiff hf
      exact Nat.dvd_antisymm (h1.2 _ (hf0 _).1) ((hf0 _).2 _ h1.1)
    have hd'' : PadicHodge.Deg (γ0⁻¹ * g' * γ0) 0 (f0 ⟨P0, hP0T⟩) := hff ▸ PadicHodge.W.deg_conj γ0 hd'
    have hrr := WeilDeligneEigenvalues₂.r_frob hS0 (hW0 ⟨P0, hP0T⟩) (hg0 _) ((hiff g').1 hg') (hd0 _) hd''
    rw [hrr] at hroot
    apply IntermediateField.subset_adjoin
    simp only [S, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
    exact ⟨⟨P0, hP0T⟩, Finset.mem_attach _ _, (mem_roots (Matrix.charpoly_monic _).ne_zero).2 hroot⟩
  · have hy : PadicHodge.res j δ ∈ Gal K := hLK (inf_le_right (a := Dec (s • P0)) hδ)
    simp only [PadicHodge.localPullbackRep]
    rw [hrel, CommonCrystallineField.gen_mul rep (mul_mem (inv_mem (hLK hs)) hy) (hLK hs), CommonCrystallineField.gen_mul rep (inv_mem (hLK hs)) hy,
      CommonCrystallineField.gen_inv rep (hLK hs)]
    group

end ResidueDegreeConjugation
end NormFunctor
end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
namespace C

theorem semistable_seed_holds : NormFunctor.C.SemistableSeedAboveL := by
  intro p n _ ι K μ' R' fK rep pc pur
  obtain ⟨N, fN, hN⟩ := CommonCrystallineField.crys_N fK.1.fd rep pc
  refine ⟨N, fN, fun L' hKL fL' hloc => ?_⟩
  have hC := hN L' hKL fL' hloc
  have hS : ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
      IsOpen (PadicHodge.localGaloisComap j L' P : Set (PadicHodge.Γ p)) ∧ PadicHodge.SSt (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j R') := fun P j hP hp hj =>
    ⟨(hC P j hP hp hj).1, (SemistableCompatibility.A.lawN p).cris _ _ _ (hC P j hP hp hj).2⟩
  obtain ⟨E₃, fE, hE⟩ := ResidueDegreeConjugation.e3_ex rep hKL fL' hS
  exact ⟨E₃, fE, fun P j f hP hp hj hf => ⟨(hS P j hP hp hj).2, fun α hA =>
    ⟨hE P j f hP hp hj hf α hA, fun _ => PureWeightLemmas.no_ratio ι (hC P j hP hp hj).1 hf (hS P j hP hp hj).2
      (hC P j hP hp hj).2 hA (pur P j hP hp hj)⟩⟩⟩

theorem pure_seed_holds : NormFunctor.C.SeedPureOffS := NormFunctor.SecondLiftingLemmas.seedPu

end C
end NormFunctor
end
end
