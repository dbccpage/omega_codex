import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.FermatFibre
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.Specialisation
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.CyclotomicCharacter
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.DiagonalHypersurfaceVanishing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.PullbackFiniteDescent
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice DworkFamily.DworkGeometryAllRanks.CohomologyLatticePullback DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedLatticeStabiliser DworkFamily.DworkGeometryAllRanks.GenericMonodromyContinuityAnyRank
variable (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M)

theorem exists_finset_pull_eq (hA : T.AlgebraicOverRatFuncFieldAnyRank) (k r : ℕ) (x : TorsionEtaleCohomology l (xK hM) k r) : ∃ S : Finset DworkFamily.Kb, ∀ (g h : DworkFamily.GK) (z z' : Qb),
    z ^ (M + 1) = 1 → z' ^ (M + 1) = 1 → g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt → h DworkFamily.tt = DworkFamily.kc z' * DworkFamily.tt →
    (∀ y ∈ S, g y = h y) → ConstantSheafCohomology.pull (aG hM g) (Zn l k) r x = ConstantSheafCohomology.pull (aG hM h) (Zn l k) r x := by
  classical
  haveI : Algebra.IsAlgebraic F0 DworkFamily.Kb := hA
  haveI : IsQuasiCompactSeparated (dwX hM (1 : F0) t0) := qs_of_sp_structureMap (sp0 hM)
  obtain ⟨a, ha, hE, hs⟩ := lvl (dwH hM (1 : F0) t0) (algebraMap F0 DworkFamily.Kb) (RingEquiv.refl DworkFamily.Kb) (hK hM)
    (1 : DworkFamily.Kbˣ) (by simp) (by simp; rfl)
  obtain ⟨E, T, π, y, hy, hp⟩ := ConstantSheafCohomology.descend (k := F0) (K := DworkFamily.Kb) (dwI hM (1 : F0) t0 ≫ ProjSpace.π F0 M) (Zn l k) r
    (ConstantSheafCohomology.pull (inv a) (Zn l k) r x)
  haveI := E.2
  obtain ⟨S, hS⟩ := fin_gen E.1
  have hx : ConstantSheafCohomology.pull (a ≫ π) (Zn l k) r y = x := by
    rw [ConstantSheafCohomology.pull_comp, LinearMap.comp_apply, hy, ← LinearMap.comp_apply, ← ConstantSheafCohomology.pull_comp, IsIso.hom_inv_id, ConstantSheafCohomology.pull_id]
    rfl
  have hm := (dwH hM (1 : F0) t0).1
  have key : ∀ (g : DworkFamily.GK) (z : Qb), z ^ (M + 1) = 1 → g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt →
      (aG hM g ≫ a) ≫ pullback.snd _ _ ≫ UnitarySimilitudeShimura.spectrumMap₂ (algebraMap E.1 DworkFamily.Kb) =
        iK hM ≫ ProjSpace.π DworkFamily.Kb M ≫ UnitarySimilitudeShimura.spectrumMap₂ ((g : DworkFamily.Kb →+* DworkFamily.Kb).comp (algebraMap E.1 DworkFamily.Kb)) := by
    intro g z hz hg
    have e0 : UnitarySimilitudeShimura.spectrumMap₂ ((RingEquiv.refl DworkFamily.Kb : DworkFamily.Kb ≃+* DworkFamily.Kb) : DworkFamily.Kb →+* DworkFamily.Kb) = 𝟙 _ := specMap_ringHom_id₄
    rw [e0, Category.comp_id] at hs
    rw [Category.assoc, reassoc_of% hs, reassoc_of% (genericAut_actsByPermSubstitution hM g hz hg).1, specMap_comp_specMap₈]
  refine ⟨insert DworkFamily.tt S, fun g h z z' hz hz' hg hh hy => ?_⟩
  have ht : g DworkFamily.tt = h DworkFamily.tt := hy _ (Finset.mem_insert_self _ _)
  have hyS : ∀ y ∈ S, g y = h y := fun y m => hy y (Finset.mem_insert_of_mem m)
  have hzz : z = z' := constantHom_injective (mul_right_cancel₀ tt_ne ((hg.symm.trans ht).trans hh))
  subst hzz
  have h1 : (aG hM g ≫ a) ≫ pullback.fst _ _ = (aG hM h ≫ a) ≫ pullback.fst _ _ := by
    have c1 := (genericAut_actsByPermSubstitution hM g hz hg).comp hE
    have c2 := (genericAut_actsByPermSubstitution hM h hz hh).comp hE
    have e1 : (g : DworkFamily.Kb →+* DworkFamily.Kb).comp (((RingEquiv.refl DworkFamily.Kb : DworkFamily.Kb ≃+* DworkFamily.Kb) : DworkFamily.Kb →+* DworkFamily.Kb).comp
        (algebraMap F0 DworkFamily.Kb)) = (h : DworkFamily.Kb →+* DworkFamily.Kb).comp (((RingEquiv.refl DworkFamily.Kb : DworkFamily.Kb ≃+* DworkFamily.Kb) : DworkFamily.Kb →+* DworkFamily.Kb).comp
        (algebraMap F0 DworkFamily.Kb)) := RingHom.ext fun x => agree_F0 ht x.2
    have e2 : (fun k : Fin (M + 1) => up (DworkFamily.kc z⁻¹) ((1 : Equiv.Perm (Fin (M + 1))) k) *
        (g : DworkFamily.Kb →+* DworkFamily.Kb) (up ((1 : DworkFamily.Kbˣ) : DworkFamily.Kb) k)) = fun k => up (DworkFamily.kc z⁻¹) ((1 : Equiv.Perm (Fin (M + 1))) k) *
        (h : DworkFamily.Kb →+* DworkFamily.Kb) (up ((1 : DworkFamily.Kbˣ) : DworkFamily.Kb) k) := by
      funext k
      rw [map_up, map_up]
      simp
    rw [e1, e2] at c1
    simpa only [Category.assoc] using c1.uniq c2
  have h2 : (aG hM g ≫ a) ≫ pullback.snd _ _ ≫ UnitarySimilitudeShimura.spectrumMap₂ (algebraMap E.1 DworkFamily.Kb) =
      (aG hM h ≫ a) ≫ pullback.snd _ _ ≫ UnitarySimilitudeShimura.spectrumMap₂ (algebraMap E.1 DworkFamily.Kb) := by
    rw [key g z hz hg, key h z hz hh]
    congr 3
    exact RingHom.ext fun e => hS g h ht hyS e
  have h3 := hp _ _ h1 h2
  rw [← hx, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ConstantSheafCohomology.pull_comp, ← ConstantSheafCohomology.pull_comp]
  simp only [Category.assoc] at h3 ⊢
  rw [h3]

theorem pullback_sub_eq_prime_pow_smul_lattice {X Y : Scheme.{0}} (hF : AllFin l X) (a b : X ⟶ Y) (k r : ℕ)
    (hx : ∀ x : TorsionEtaleCohomology l Y k r, ConstantSheafCohomology.pull a (Zn l k) r x = ConstantSheafCohomology.pull b (Zn l k) r x) (v : V l Y r) (hv : v ∈ Lat l Y r) :
    ∃ v' ∈ Lat l X r, pb l a r v - pb l b r v = (l : Ql l) ^ k • v' := by
  induction hv using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨t, rfl⟩ := hx'
    have h1 : (adicPullback (l := l) a r t - adicPullback (l := l) b r t).1 k = 0 := by
      have s : (adicPullback (l := l) a r t - adicPullback (l := l) b r t).1 k =
          (adicPullback (l := l) a r t).1 k - (adicPullback (l := l) b r t).1 k := rfl
      rw [s, sub_eq_zero]
      exact (IntegralAdicCohomology.pull_apply a r k t).trans ((hx _).trans (IntegralAdicCohomology.pull_apply b r k t).symm)
    obtain ⟨y, hy⟩ := hF.ker r k _ h1
    refine ⟨gen l y, Submodule.subset_span ⟨y, rfl⟩, ?_⟩
    have e1 : pb l a r (gen l t) - pb l b r (gen l t) =
        genAddMonoidHom l X r (adicPullback (l := l) a r t - adicPullback (l := l) b r t) := by
      rw [map_sub]
      rfl
    have e2 : ((l : ℤ_[l]) ^ k • y) = (l ^ k) • y := by
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    have e3 : (l ^ k) • gen l y = (l : Ql l) ^ k • gen l y := by
      rw [← Nat.cast_pow]; exact (Nat.cast_smul_eq_nsmul _ _ _).symm
    refine (e1.trans ?_).trans e3
    rw [hy, e2, map_nsmul]
    rfl
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx' hy' =>
    obtain ⟨p, hp, ep⟩ := hx'
    obtain ⟨q, hq, eq⟩ := hy'
    refine ⟨p + q, add_mem hp hq, ?_⟩
    rw [map_add, map_add, smul_add, ← ep, ← eq]
    abel
  | smul c x _ hx' =>
    obtain ⟨p, hp, ep⟩ := hx'
    refine ⟨c • p, Submodule.smul_mem _ _ hp, ?_⟩
    have key : ∀ (w : V l X r), c • w = (c : Ql l) • w := fun _ => rfl
    have key' : c • x = (c : Ql l) • x := rfl
    rw [key', map_smul, map_smul, ← smul_sub, ep, key, smul_comm]

end DeRhamReciprocity.MonodromyResidualImage.PullbackFiniteDescent
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.MonodromyContinuityModPower
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice DworkFamily.DworkGeometryAllRanks.CohomologyLatticePullback DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedLatticeStabiliser DworkFamily.DworkGeometryAllRanks.GenericMonodromyContinuityAnyRank
variable (l : ℕ) [Fact l.Prime]

theorem matrix_congr_of_lattice_congr_pow {W : Type} [AddCommGroup W] [Module (Ql l) W] {L : Submodule (Ol l) W} {m : ℕ}
    (b : Module.Basis (Fin m) (Ol l) L) {T T' : W →ₗ[Ql l] W} (hT : Stab l L T) (hT' : Stab l L T') (k : ℕ)
    (h : ∀ v ∈ L, ∃ v' ∈ L, T v - T' v = (l : Ql l) ^ k • v') :
    ∀ p i, (l : Ol l) ^ k ∣ (mxB l b T).val p i - (mxB l b T').val p i := by
  intro p i
  obtain ⟨y, hy, e⟩ := h (b i) (b i).2
  have f1 := (latticeMatrixMultiplicativity_holds₂ l b b).2.2.1 T hT i
  have f2 := (latticeMatrixMultiplicativity_holds₂ l b b).2.2.1 T' hT' i
  have key : ∀ (c : Ol l) (w : W), c • w = (c : Ql l) • w := fun _ _ => rfl
  have e2 : (∑ p, ((mxB l b T).val p i - (mxB l b T').val p i) • b p : L) = ((l : Ol l) ^ k) • (⟨y, hy⟩ : L) := by
    apply Subtype.ext
    have c1 : (((l : Ol l) ^ k : Ol l) : Ql l) = (l : Ql l) ^ k := by simp
    rw [Submodule.coe_smul, key, c1, ← e, f1, f2, ← Finset.sum_sub_distrib, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Submodule.coe_smul, key, ← sub_smul]
    congr 1
  have e3 := congrArg (fun x => b.repr x p) e2
  simp only [Module.Basis.repr_sum_self, map_smul, Finsupp.smul_apply, smul_eq_mul] at e3
  exact ⟨_, e3⟩

theorem matrix_congr_of_sub_eq_pow_smul {W : Type} [AddCommGroup W] [Module (Ql l) W] {Lt : Submodule (Ol l) W} {Sp : Submodule (Ql l) W} {m : ℕ}
    (b : Module.Basis (Fin m) (Ol l) (Lt ⊓ Sp.restrictScalars (Ol l) : Submodule (Ol l) W)) {T T' : W →ₗ[Ql l] W}
    (hT : Stab l (Lt ⊓ Sp.restrictScalars (Ol l)) T) (hT' : Stab l (Lt ⊓ Sp.restrictScalars (Ol l)) T') (k : ℕ)
    (h : ∀ v ∈ Lt, ∃ v' ∈ Lt, T v - T' v = (l : Ql l) ^ k • v') :
    ∀ p i, (l : Ol l) ^ k ∣ (mxB l b T).val p i - (mxB l b T').val p i := by
  refine matrix_congr_of_lattice_congr_pow l b hT hT' k fun v hv => ?_
  obtain ⟨v', hv', e⟩ := h v (Submodule.mem_inf.1 hv).1
  refine ⟨v', Submodule.mem_inf.2 ⟨hv', ?_⟩, e⟩
  have m1 : T v ∈ Sp := (Submodule.mem_inf.1 ((hT.2 v).2 hv)).2
  have m2 : T' v ∈ Sp := (Submodule.mem_inf.1 ((hT'.2 v).2 hv)).2
  have hl0 : (l : Ql l) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have e3 : v' = ((l : Ql l) ^ k)⁻¹ • (T v - T' v) := by
    rw [e, smul_smul, inv_mul_cancel₀ hl0, one_smul]
  change v' ∈ Sp
  rw [e3]
  exact Sp.smul_mem _ (sub_mem m1 m2)

theorem cong_auxK {M : ℕ} (hM : 1 ≤ M) {n u : ℕ} (j : Qb →+* Ql l) (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u)
    (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j) {g h : DworkFamily.GK} {σ σ' : G} {a a' : ZMod (M + 1)} {z z' : Qb}
    (d : MonodromyElementData (M := M) n u g σ a z) (d' : MonodromyElementData (M := M) n u h σ' a' z') (k : ℕ)
    (hpull : ∀ x : EtaleCohomologyTheory.TorsionEtaleCohomology l (xK hM) k (M - 1), ConstantSheafCohomology.pull (aG hM g) (Zn l k) (M - 1) x = ConstantSheafCohomology.pull (aG hM h) (Zn l k) (M - 1) x) :
    ∀ p i, (l : Ol l) ^ k ∣ (integralMonodromy₂ hM l j n u g).val p i - (integralMonodromy₂ hM l j n u h).val p i := by
  obtain ⟨b, hb⟩ := bsK hM hp hl h0
  have e1 : integralMonodromy₂ hM l j n u g = mxB l b (pb l (aG hM g) (M - 1)) := mat_eq hM hp hl h0 hb _
  have e2 : integralMonodromy₂ hM l j n u h = mxB l b (pb l (aG hM h) (M - 1)) := mat_eq hM hp hl h0 hb _
  rw [e1, e2]
  exact matrix_congr_of_sub_eq_pow_smul l (Lt := Lat l (xK hM) (M - 1)) (Sp := SymmetrisedEigenspaceAllRanks l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1)) b
    (lin3G hM l j hp hl d (M - 1)).1 (lin3G hM l j hp hl d' (M - 1)).1 k
    (PullbackFiniteDescent.pullback_sub_eq_prime_pow_smul_lattice l (allFin_K hM l) (aG hM g) (aG hM h) k (M - 1) hpull)

theorem integralMonodromy_congr_mod_pow {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l) (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u)
    (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j) (k : ℕ) : ∃ S : Finset DworkFamily.Kb, ∀ g h, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g →
    DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u h → (∀ y ∈ S, g y = h y) →
    ∀ p i, (l : Ol l) ^ k ∣ (integralMonodromy₂ hM l j n u g).val p i - (integralMonodromy₂ hM l j n u h).val p i := by
  classical
  have hfin : Finite (EtaleCohomologyTheory.TorsionEtaleCohomology l (xK hM) k (M - 1)) := allFin_K hM l k (M - 1)
  choose S hS using PullbackFiniteDescent.exists_finset_pull_eq l hM algebraicOverRatFuncField_holds k (M - 1)
  refine ⟨(Set.finite_univ (α := EtaleCohomologyTheory.TorsionEtaleCohomology l (xK hM) k (M - 1))).toFinset.biUnion S, fun g h hg hh hy => ?_⟩
  obtain ⟨σ, a, z, ho, ia, om, hz, ht⟩ := hg
  obtain ⟨σ', a', z', ho', ia', om', hz', ht'⟩ := hh
  exact cong_auxK l hM j hp hl h0 (σ := σ) (σ' := σ') (a := a) (a' := a') (z := z) (z' := z') ⟨ho, ia, om, hz, ht⟩
    ⟨ho', ia', om', hz', ht'⟩ k fun x => hS x g h z z' hz hz' ht ht'
    (fun y m => hy y (Finset.mem_biUnion.2 ⟨x, by simp, m⟩))

end DeRhamReciprocity.MonodromyResidualImage.MonodromyContinuityModPower
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.MonodromySpecialisation
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre SymmetrisedCharLattice CohomologyLatticePullback SymmetrisedLatticeStabiliser EigenProjectorConjugation
variable {M : ℕ} (hM : 1 ≤ M) {n u l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l}
theorem up_one₂ {R : Type} [CommRing R] : up (M := M) (1 : R) = fun _ => 1 := by
  funext k
  by_cases h : k = 0
  · subst h; exact up_zero _
  · exact up_ne _ h

variable (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j)
include hp hl h0

theorem integralMonodromy_eq_conj_specialisation (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) (ht0 : t0 ≠ 0) (ht : t0 ^ (M + 1) ≠ 1) :
    ∃ X : GL (Fin n) (Ol l), ∀ g (σ : G), DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → MoretBaillyTheory.DecOn p g Set.univ σ →
      integralMonodromy₂ hM l j n u g = X * (SymmetrisedCharLattice.R l hM n u j (t0 ^ (M + 1))⁻¹ 1) σ * X⁻¹ := by
  have hd := dwork_rank_vanishing_of_fermat_allRanks hM hp hl h0
  set c : Qb := (t0 ^ (M + 1))⁻¹ with hcdef
  have hc : c ≠ 0 := inv_ne_zero (pow_ne_zero _ ht0)
  have ht' : (1 : Qb) ^ (M + 1) ≠ c := by
    rw [one_pow, hcdef]
    exact fun e => ht (inv_eq_one.1 e.symm)
  let w : Qbˣ := Units.mk0 t0⁻¹ (inv_ne_zero ht0)
  have h1 : c = (w : Qb) ^ (M + 1) := by simp [w, hcdef]
  have h2 : (1 : Qb) = t0 * w := by simp [w, ht0]
  obtain ⟨e, a, b, d, G'⟩ := link l p hM ht (iqH hM n u c 1) w h1 h2 (M - 1)
  obtain ⟨X, hX⟩ := genericFibre_matrix_conj_fibre hM hp hl h0 hc ht' hd e a b d
  refine ⟨X, fun g σ hg hdc => ?_⟩
  obtain ⟨a', z, D⟩ := g0_of p hdc hg
  have hσ := dec_t p hdc D.gt
  have hz0 := z_ne D.zz
  have hσc : σ c = c := by
    rw [hcdef, map_inv₀, map_pow, hσ, mul_pow, D.zz, one_mul]
  have hgal : σ ∈ Gal (k0 (M := M) n u c 1) := mem_k0 (mem_gal_K0_succ_of_actsOnRootsOfUnityByPow hp D.ia D.om) hσc (map_one σ)
  have Eγ := (fibre_galoisAction_statement_allRanks l hM n u c 1 hp).1 σ hgal
  rw [← up_one₂] at Eγ
  have key := G' g σ z 1 _ (aG hM g) hdc D.zz D.gt (genericAut_actsByPermSubstitution_of_data hM D) Eγ (by
    change t0⁻¹ * z⁻¹ = 1 * σ t0⁻¹
    rw [map_inv₀, hσ, one_mul, mul_inv, mul_comm])
  have e1 := hX _ _ (lin3G hM l j hp hl D (M - 1)).1 key
  have hR : SymmetrisedCharLattice.R l hM n u j c 1 σ = fm l hM n u j c 1 (pb l (gm hM n u c 1 σ) (M - 1)) := by
    unfold SymmetrisedCharLattice.R
    rw [if_pos ⟨hc, ht'⟩]
  change (mat l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) (pb l (aG hM g) (M - 1))) = _
  rw [e1]
  rw [hR]

theorem spec0O (p : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) :
    ∃ X : GL (Fin n) (Ol l), ∀ g (σ : G) (z : Qb), DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → MoretBaillyTheory.DecOn p g Set.univ σ →
      g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt → integralMonodromy₂ hM l j n u g = X * (SymmetrisedCharLattice.V0 l hM n u j σ z) * X⁻¹ := by
  have hd := dwork_rank_vanishing_of_fermat_allRanks hM hp hl h0
  have ht : (0 : Qb) ^ (M + 1) ≠ 1 := by rw [zero_pow (Nat.succ_ne_zero M)]; exact zero_ne_one
  obtain ⟨e, a, b, d, G'⟩ := link l p hM ht (iqH hM n u 1 0) 1 (by simp) (by simp) (M - 1)
  obtain ⟨X, hX⟩ := genericFibre_matrix_conj_fibre hM hp hl h0 one_ne_zero ht hd e a b d
  refine ⟨X, fun g σ z hg hdc hgz => ?_⟩
  obtain ⟨a', z', D⟩ := g0_of p hdc hg
  obtain rfl : z' = z := constantHom_injective (mul_right_cancel₀ tt_ne (D.gt.symm.trans hgz))
  have hz0 := z_ne D.zz
  have hgal : σ ∈ Gal (k0 (M := M) n u 1 0) := mem_k0 (mem_gal_K0_succ_of_actsOnRootsOfUnityByPow hp D.ia D.om) (map_one σ) (map_zero σ)
  have Eg := (fibre_galoisAction_statement_allRanks l hM n u 1 0 hp).1 σ hgal
  have sd : IsSub (iq hM n u 1 0) (up z'⁻¹) 1 ((fA hM n u 1 0).d z'⁻¹) :=
    isSub_substitution_dworkForm (iqH hM n u 1 0) (up z'⁻¹) 1 rfl (fun k => by
      by_cases h : k = 0
      · subst h; rw [up_zero, inv_pow, D.zz, inv_one]
      · rw [up_ne _ h, one_pow]) (zero_mul _)
  have Ec := (isSub_iff.1 sd).2.comp Eg
  have s1 : (RingHom.id Qb).comp (σ : Qb →+* Qb) = σ := RingHom.id_comp _
  have s2 : (fun k : Fin (M + 1) => up z'⁻¹ ((1 : Equiv.Perm (Fin (M + 1))) k) * (RingHom.id Qb) 1) = up z'⁻¹ := by
    funext k
    simp
  rw [s1, s2, mul_one] at Ec
  have key := G' g σ z' z'⁻¹ _ (aG hM g) hdc D.zz D.gt (genericAut_actsByPermSubstitution_of_data hM D) Ec (by
    change (1 : Qb) * z'⁻¹ = z'⁻¹ * σ 1
    rw [map_one, one_mul, mul_one])
  have e1 := hX _ _ (lin3G hM l j hp hl D (M - 1)).1 key
  change (mat l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) (pb l (aG hM g) (M - 1))) = _
  rw [e1, cohomologyPullback_comp₂]
  rfl
end DeRhamReciprocity.MonodromyResidualImage.MonodromySpecialisation
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.MonodromyPolarisation
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre SymmetrisedCharLattice CohomologyLatticePullback SymmetrisedLatticeStabiliser
variable {M : ℕ} (hM : 1 ≤ M) {n u l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l}
variable (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j)
include hp hl h0

theorem integralMonodromy_inv {g : DworkFamily.GK} (hg : DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g) (hg' : DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g⁻¹) :
    integralMonodromy₂ hM l j n u g⁻¹ = (integralMonodromy₂ hM l j n u g)⁻¹ := by
  have e := mul_O hM hp hl h0 hg hg'
  rw [mul_inv_cancel, integralMonodromy_one₂ hM hp hl h0] at e
  exact eq_inv_of_mul_eq_one_right e.symm

theorem integralMonodromy_trace_polarised (h : DworkFamily.GK) (σ : G) (a : ZMod (M + 1)) (ho : DworkFamily.Over h σ) (ia : DworkFamily.MemPowersMod (M + 1) n u a)
    (om : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) σ (-a)) (hh : h DworkFamily.tt ^ (M + 1) = DworkFamily.tt ^ (M + 1)) :
    ∀ g (σ' : G), DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → DworkFamily.Over g σ' →
      eps l σ' ^ (M + 1 - 2) * (DworkFamily.gn (integralMonodromy₂ hM l j n u (h * g * h⁻¹))).val.trace =
        (DworkFamily.gn (integralMonodromy₂ hM l j n u g)⁻¹).val.trace := by
  obtain ⟨i, hi, hai⟩ := id ia
  have haa : a * (u : ZMod (M + 1)) ^ (n - i) = 1 := by
    rw [hai, ← pow_add, Nat.add_sub_cancel' hi.le, ← hp.ord, pow_orderOf_eq_one]
  set a' := (u : ZMod (M + 1)) ^ (n - i)
  obtain ⟨y, hy⟩ : ∃ y : DworkFamily.Kb, h DworkFamily.tt = y * DworkFamily.tt := ⟨h DworkFamily.tt / DworkFamily.tt, (div_mul_cancel₀ _ tt_ne).symm⟩
  have hy1 : y ^ (M + 1) = 1 := by
    rw [hy, mul_pow] at hh
    exact mul_right_cancel₀ (pow_ne_zero _ tt_ne) (hh.trans (one_mul _).symm)
  obtain ⟨zh, hzh, rfl⟩ := root_K (Nat.succ_pos M) hy1
  have HE : GenericAutomorphismData₂ (M := M) h σ (-a) zh := ⟨ho, om, hzh, hy⟩
  have hn1 : (-a) * (-a') = 1 := by rw [neg_mul_neg, haa]
  have HEi := HE.inv hn1
  obtain ⟨g1, g2⟩ := genericAut_isIso hM HE hn1
  obtain ⟨B, hB, hBi⟩ := pairing_pullback_cyclotomic_scaling hM l
  have hsp : UnitarySimilitudeShimura.spectrumMap₂ ((1 : DworkFamily.GK).toRingHom) = 𝟙 _ := specMap_ringHom_id₄
  have hB1 : ∀ (γ : xK hM ⟶ xK hM), IsIso γ → γ ≫ iK hM ≫ ProjSpace.π DworkFamily.Kb M = iK hM ≫ ProjSpace.π DworkFamily.Kb M →
      ∀ x y, B (pb l γ (M - 1) x) (pb l γ (M - 1) y) = B x y := fun γ hi hc x y => by
    have := hBi 1 1 γ (fun _ => rfl) hi (by rw [hc, hsp]; simp) x y
    have c1 : cZ l 1 = 1 := by simp [cZ, show (1 : G).toRingEquiv = 1 from rfl]
    rw [c1] at this
    simpa using this
  have hBD : ∀ ξ ∈ DiagonalRootsProdOne M, ∀ x y, B (pb l ((aK hM).h ξ) (M - 1) x) (pb l ((aK hM).h ξ) (M - 1) y) = B x y :=
    fun ξ hξ x y => by
      have s := isSub_dwork_diagonalAction (hK hM) kcH ξ hξ
      exact hB1 _ s.1 s.2.1 x y
  have hBP : ∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ x y, B (pb l ((aK hM).p b) (M - 1) x) (pb l ((aK hM).p b) (M - 1) y) = B x y :=
    fun b _ x y => by
      have s := isSub_dwork_permAction (hK hM) kcH b
      exact hB1 _ s.1 s.2.1 x y
  have cy1 : cy l 1 = 1 := by simp [cy, show (1 : G).toRingEquiv = 1 from rfl]
  intro g σ'' hg hσ''
  obtain ⟨s, t, z, D⟩ := g0_data hg
  obtain ⟨t', ett, D'⟩ := g0_inv hp D
  obtain ⟨i1, i2⟩ := genericAut_inv hM hp D D'
  have GG := (HE.mul D.e).mul HEi
  have et : -a * t * -a' = t := by
    have : -a * t * -a' = t * (a * a') := by ring
    rw [this, haa, mul_one]
  rw [et] at GG
  have DD : MonodromyElementData (M := M) n u (h * g * h⁻¹) _ t _ := ⟨GG.ov, D.ia, GG.om, GG.zz, GG.gt⟩
  have aGc : aG hM (h * g * h⁻¹) = aG hM h ≫ aG hM g ≫ aG hM h⁻¹ := by
    rw [genericAut_mul hM (HE.mul D.e).d HEi.d, genericAut_mul hM HE.d D, Category.assoc]
  have pbc : pb l (aG hM (h * g * h⁻¹)) (M - 1) =
      pb l (aG hM h) (M - 1) ∘ₗ pb l (aG hM g) (M - 1) ∘ₗ pb l (aG hM h⁻¹) (M - 1) := by
    rw [aGc, cohomologyPullback_comp₂, cohomologyPullback_comp₂]
  have hBG := hBi g s (aG hM g) D.ov ⟨aG hM g⁻¹, i1, i2⟩ (genericAut_actsByPermSubstitution_of_data hM D).1
  have L6 := symmetrisedLatticePolarisation_of_basicFacts eigenProjectorBasicFacts_holds₂ l j B a t t' (pb l (aG hM h) (M - 1)) (pb l (aG hM h⁻¹) (M - 1)) (pb l (aG hM g) (M - 1))
    (pb l (aG hM g⁻¹) (M - 1)) _ (symmetrySystem_genericFibre₂ hM l hp hl (M - 1)) hB hBD hBP ia D.ia ett
    ⟨fun b _ => by rw [← cohomologyPullback_comp₂, ← cohomologyPullback_comp₂, genericAut_comm_permAction hM HE.d], fun ξ hξ => by rw [← cohomologyPullback_comp₂, ← cohomologyPullback_comp₂, genericAut_comm_diagonalAction hM HE.d hξ]⟩
    (by rw [← cohomologyPullback_comp₂, g1]; exact cohomologyPullback_id₂ l _ _) (by rw [← cohomologyPullback_comp₂, g2]; exact cohomologyPullback_id₂ l _ _)
    (genericAut_normalises hM l D (M - 1)) (by rw [← cohomologyPullback_comp₂, i1]; exact cohomologyPullback_id₂ l _ _) (by rw [← cohomologyPullback_comp₂, i2]; exact cohomologyPullback_id₂ l _ _) hBG
  obtain ⟨-, a1, e1, -, t1⟩ := lin3G hM l j hp hl DD (M - 1)
  obtain ⟨-, a2, e2, -, t2⟩ := lin3G hM l j hp hl D' (M - 1)
  obtain rfl : a1 = t' := left_inv_eq_right_inv ((mul_comm _ _).trans e1) ett
  obtain rfl : t = a2 := left_inv_eq_right_inv ett e2
  obtain ⟨b, hb⟩ := bsK hM hp hl h0
  have T1 := t1 b
  have T2 := t2 b
  rw [pbc] at T1
  rw [← T1, ← T2] at L6
  rw [← pbc] at L6
  set A := (integralMonodromy₂ hM l j n u (h * g * h⁻¹)).val with hA
  set C := (integralMonodromy₂ hM l j n u g⁻¹).val with hC
  have eA : (mxB l b (pb l (aG hM (h * g * h⁻¹)) (M - 1))).val = A := by
    rw [hA]; unfold integralMonodromy₂; rw [mat_eq hM hp hl h0 hb]
  have eC : (mxB l b (pb l (aG hM g⁻¹) (M - 1))).val = C := by
    rw [hC]; unfold integralMonodromy₂; rw [mat_eq hM hp hl h0 hb]
  have L7 : algebraMap ℚ_[l] (Ql l) ((cZ l s : ℚ_[l]) ^ (M - 1)) * (A.map (algebraMap (Ol l) (Ql l))).trace =
      (C.map (algebraMap (Ol l) (Ql l))).trace := by
    rw [← eA, ← eC]
    exact L6
  obtain rfl : s = σ'' := over_unique D.ov hσ''
  rw [← integralMonodromy_inv hM hp hl h0 hg (MonodromyElementData.in0 D'), show M + 1 - 2 = M - 1 by omega]
  change (eps l s) ^ (M - 1) * (A.map (algebraMap (Ol l) (Ql l))).trace = (C.map (algebraMap (Ol l) (Ql l))).trace
  rw [← L7, map_pow]
  rfl
end DeRhamReciprocity.MonodromyResidualImage.MonodromyPolarisation
end
end
section

open AutomorphyLiftingStatement
noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.ResidueFieldParameter

theorem exists_t (p f : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
    (hf : 4 ≤ p ^ f) : ∃ t : K, t ^ (p ^ f) = t ∧ t ≠ 0 ∧ t ≠ 1 := by
  classical
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  letI : Fintype (GaloisField p f) := Fintype.ofFinite _
  letI : Algebra (ZMod p) K := ZMod.algebra K p
  let φ : GaloisField p f →ₐ[ZMod p] K := IsAlgClosed.lift
  have hinj : Function.Injective φ := φ.toRingHom.injective
  have hc : Fintype.card (GaloisField p f) = p ^ f := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p f hf0
  obtain ⟨x, hx0, hx1⟩ : ∃ x : GaloisField p f, x ≠ 0 ∧ x ≠ 1 := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset (GaloisField p f)) ⊆ {0, 1} := by
      intro x _
      by_cases hx : x = 0
      · simp [hx]
      · simp [h x hx]
    have h1 := Finset.card_le_card hsub
    have h2 : ({0, 1} : Finset (GaloisField p f)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, hc] at h1
    omega
  refine ⟨φ x, ?_, ?_, ?_⟩
  · have hx := FiniteField.pow_card x
    rw [hc] at hx
    rw [← map_pow, hx]
  · intro h; exact hx0 (hinj (by rw [h, map_zero]))
  · intro h; exact hx1 (hinj (by rw [h, map_one]))

instance algClosed_kl (p : ℕ) [Fact p.Prime] : IsAlgClosed (kl p) :=
  ValuationSubring.isAlgClosed_residueField _

theorem exists_t_kl (p f : ℕ) [Fact p.Prime] (hf : 4 ≤ p ^ f) :
    ∃ t : kl p, t ^ (p ^ f) = t ∧ t ≠ 0 ∧ t ≠ 1 := exists_t p f (kl p) hf

theorem cast_ne (p n : ℕ) [Fact p.Prime] (h : ¬ p ∣ n) : (n : kl p) ≠ 0 := by
  intro h0
  exact h ((CharP.cast_eq_zero_iff (kl p) p n).1 h0)

end DeRhamReciprocity.MonodromyResidualImage.ResidueFieldParameter
end
end
