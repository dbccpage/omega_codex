import Gln.Results.Clauses.EtaleCohomology.SmoothProper.GoodReductionSteps
import Gln.Results.Clauses.LFunctions.Varieties.Main

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain Matrix ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Proper

open Etale

theorem roots_eulerPolynomial {Z : Multiset ℂ} (ne : ∀ α ∈ Z, α ≠ 0) : (eulerPolynomial Z).roots = Z.map (·⁻¹) := by
  induction Z using Multiset.induction_on with
  | empty => simp [eulerPolynomial]
  | cons a Z ih =>
    have zero : eulerPolynomial (a ::ₘ Z) ≠ 0 := fun e => by simpa [e] using eval_eulerPolynomial (a ::ₘ Z) 0
    have e : eulerPolynomial (a ::ₘ Z) = -(.C a * .X - .C 1) * eulerPolynomial Z := by simp [eulerPolynomial]
    rw [e] at zero
    rw [e, Polynomial.roots_mul zero, Polynomial.roots_neg, Polynomial.roots_C_mul_X_sub_C _ (ne a (Multiset.mem_cons_self ..)),
      ih fun α h => ne α (Multiset.mem_cons_of_mem h), mul_one, Multiset.map_cons, Multiset.singleton_add]

theorem eq_of_eulerFactor {Z Z' : Multiset ℂ} {q : ℕ} (one : 1 < q) (ne : ∀ α ∈ Z, α ≠ 0) (ne' : ∀ α ∈ Z', α ≠ 0)
    (h : ∀ s : ℂ, (Z.map fun α => 1 - α * (q : ℂ) ^ (-s)).prod = (Z'.map fun α => 1 - α * (q : ℂ) ^ (-s)).prod) : Z = Z' := by
  refine Multiset.map_injective inv_injective ((roots_eulerPolynomial ne).symm.trans (.trans (congrArg _ ?_) (roots_eulerPolynomial ne')))
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((q ^ n : ℕ) : ℂ))
    (Nat.cast_injective.comp (Nat.pow_right_injective one)) fun n => ?_)
  have := h (-n)
  rw [neg_neg, Complex.cpow_natCast, ← Nat.cast_pow] at this
  exact (eval_eulerPolynomial _ _).trans (this.trans (eval_eulerPolynomial _ _).symm)

theorem weight_of_isPure {L : Type} [Field L] {r q : ℕ} {w : ℤ} {M : Matrix (Fin r) (Fin r) L} (h : ReciprocityAllWeights.WeightMonodromy₂.IsPure M 0 q w)
    {α : L} (root : M.charpoly.IsRoot α) (σ : L →+* ℂ) : ‖σ α‖ ^ 2 = (q : ℝ) ^ w := by
  rw [← Matrix.charpoly_toLin'] at root
  obtain ⟨u, hu⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 root).exists_hasEigenvector
  have mem : u ∈ Module.End.maxGenEigenspace M.mulVecLin α := (Module.End.mem_maxGenEigenspace ..).2
    ⟨1, by rw [pow_one]; exact sub_eq_zero.2 hu.apply_eq_smul⟩
  obtain ⟨i, hi⟩ : ∃ i : ℤ, ∀ e : L →+* ℂ, ‖e α‖ ^ 2 = (q : ℝ) ^ (w + i) := by
    by_contra no
    refine hu.2 (Submodule.disjoint_def.1 (Module.End.independent_maxGenEigenspace M.mulVecLin α) _ mem
      ((h.1.ge.trans (iSup_le fun i => iSup₂_le fun β hβ => ?_)) Submodule.mem_top))
    exact le_iSup₂_of_le β (fun e => no ⟨i, e ▸ hβ⟩) le_rfl
  have part : u ∈ ReciprocityAllWeights.WeightMonodromy₂.weightPart M q (w + i) := Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hi mem)
  obtain rfl : i = 0 := by
    by_contra no
    have bij := h.2 i.natAbs
    rw [zero_pow (Int.natAbs_ne_zero.2 no)] at bij
    rcases Int.natAbs_eq i with e | e
    · exact hu.2 (bij.injOn (e ▸ part) (zero_mem _) (by rw [zero_mulVec, zero_mulVec]))
    · rw [e, ← sub_eq_add_neg] at part
      obtain ⟨y, -, hy⟩ := bij.surjOn part
      exact hu.2 (hy.symm.trans (zero_mulVec y))
  rw [hi, add_zero]

open _root_.MainClauses.ArithmeticGeometry.Variety hiding IsLFunction IsGaloisSide in
theorem shrink : St_Shrink := by
  classical
  intro k _ X f i b A U D m betti ⟨S, P, L, G⟩
  have := isGalois k
  have sch := LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  obtain ⟨c₀⟩ := nonempty_equiv k
  choose Q monic linv size _ using L.euler
  have good (v) (g : v ∉ S.filter fun v => ¬ IsUnramifiedAway f i v) :
      ((∀ π ∈ A, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α) ∧ AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (AutomorphicTensorProduct.satI A v) = (Q v).map (algebraMap ℤ ℂ)) ∧
      (Q v).Monic ∧ (Q v).natDegree = b ∧ ∀ α ∈ (Q v).aroots ℂ, ‖α‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ ((i : ℝ) / 2) := by
    obtain ⟨ℓ, prime, away⟩ := exists_away v
    have : Fact ℓ.Prime := ⟨prime⟩
    obtain ⟨σ⟩ := nonempty_ringEquiv ℓ
    obtain ⟨ρ, coh⟩ := (betti ℓ).1
    have side := G ℓ c₀ σ ρ coh
    obtain ⟨⟨V, hV⟩, par⟩ := side.realises.compatible.finite v
    have hV' := (hV.resolve_right fun e => away e.1).2
    obtain ⟨𝔓, s, max, lies, frob⟩ := exists_frobenius CharactersWithLocalConditions.Qb v
    have triv : ∀ t ∈ 𝔓.inertia Gal(CharactersWithLocalConditions.Qb/k), ρ t = 1 := by
      by_cases mem : v ∈ S
      · exact (not_not.1 fun n => g (Finset.mem_filter.2 ⟨mem, n⟩) : IsUnramifiedAway f i v) ℓ b ρ coh away 𝔓 max lies
      · exact (side.polynomial v mem away 𝔓 max lies).1
    have u := (ReciprocityAllWeights.LocalGlobalCompatibility.isUnramifiedWeilDeligne_iff away hV' max lies).2 triv
    have u' := (unramified_iff sch (par V hV)).2 u
    obtain ⟨Φ, deg, eq⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_charpoly_eq hV' u max lies frob
    obtain ⟨R, hR, e⟩ := side.realises.factors.away v away
    obtain rfl : R = (V.ρ Φ).charpoly :=
      (eq_charpoly (hR 𝔓 max lies s frob) fun y t ht => by rw [triv t ht, Units.val_one, one_mulVec]).trans eq
    have pure := (side.pure.1 v away).2 V hV' Φ deg
    rw [u.1] at pure
    have one := NumberField.HeightOneSpectrum.one_lt_absNorm v
    have each (z) (hz : z ∈ ((V.ρ Φ).charpoly.map σ.toRingHom).roots) : ‖z‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ (i : ℤ) := by
      obtain ⟨α, rfl⟩ := σ.surjective z
      exact weight_of_isPure pure (Polynomial.IsRoot.of_map (f := σ.toRingHom) (Polynomial.isRoot_of_mem_roots hz) σ.injective) σ.toRingHom
    have ne {z : ℂ} {j : ℕ} (hz : ‖z‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ j) : z ≠ 0 := by
      rintro rfl
      rw [norm_zero, zero_pow two_ne_zero] at hz
      exact pow_ne_zero j (Nat.cast_ne_zero.2 (by omega)) hz.symm
    have roots := eq_of_eulerFactor one (fun z hz => (size v z hz).elim fun _ h => ne h.2)
      (fun z hz => ne ((each z hz).trans (zpow_natCast _ i))) fun s => (linv v s).symm.trans (e s)
    have pol : (V.ρ Φ).charpoly.map σ.toRingHom = (Q v).map (algebraMap ℤ ℂ) := by
      refine ((IsAlgClosed.splits _).eq_prod_roots_of_monic ((Matrix.charpoly_monic _).map _)).trans ?_
      rw [← roots]
      exact ((IsAlgClosed.splits _).eq_prod_roots_of_monic ((monic v).map _)).symm
    refine ⟨⟨u', (charpoly_eq sch (par V hV) u' Φ deg).symm.trans pol⟩, monic v, ?_, fun z hz => ?_⟩
    · rw [← Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℂ)), ← pol, Polynomial.natDegree_map,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    · have := each z (roots ▸ hz)
      rw [← sq_rpow, Int.cast_natCast] at this
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this
  refine ⟨_, Q, fun v hv => (Finset.mem_filter.1 hv).2, ⟨L.system, fun v g => (good v g).2, L.automorphic,
    fun v => ⟨Q v, monic v, linv v, size v, fun _ => rfl⟩, fun v g => ⟨(good v g).1.1, ?_⟩, L.equation, L.growth⟩, fun ℓ _ c σ ρ coh => ?_⟩
  · rw [Polynomial.aroots_def, ← (good v g).1.2]
    exact (Polynomial.roots_multiset_prod_X_sub_C _).symm
  have side := G ℓ c σ ρ coh
  have real := side.realises
  have geo := side.geometric
  generalize (S.filter fun v => ¬ IsUnramifiedAway f i v) = T at good
  have unr (v V) (g : v ∉ T) (hV : ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne ρ v V) : ReciprocityAllWeights.LocalGlobalCompatibility.IsUnramifiedWeilDeligne V ∧
      ∀ Φ : (WeilDeligneTheory.ptV k v).W, WeilDeligneTheory.deg k (WeilDeligneTheory.ptV k v).P Φ = -1 → (V.ρ Φ).charpoly = (Q v).map (Int.castRingHom _) := by
    have par := (real.compatible.finite v).2 V hV
    refine ⟨(unramified_iff sch par).1 (good v g).1.1, fun Φ deg => Polynomial.map_injective σ.toRingHom σ.injective ?_⟩
    rw [charpoly_eq sch par (good v g).1.1 Φ deg, (good v g).1.2, map_int]
  refine ⟨geo, fun v g away 𝔓 max lies => ?_, real, side.unique, side.conductor, side.pure, unr, fun v e g above along => ?_⟩
  · obtain ⟨V, hV⟩ := (real.compatible.finite v).1
    have hV' := (hV.resolve_right fun e => away e.1).2
    obtain ⟨u, e⟩ := unr v V g hV
    refine ⟨(ReciprocityAllWeights.LocalGlobalCompatibility.isUnramifiedWeilDeligne_iff away hV' max lies).1 u, fun s frob => ?_⟩
    obtain ⟨Φ, deg, eq⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_charpoly_eq hV' u max lies frob
    exact eq.trans (e Φ deg)
  obtain ⟨V, hV⟩ := (real.compatible.finite v).1
  have cont : Continuous ρ := (geo.continuous.comp (continuous_autCongr_symm c.symm)).congr fun g => congrArg ρ (c.autCongr.symm_apply_apply g)
  obtain ⟨e₀, place, crys⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_isCrystalline cont (fun e φ y => by
    obtain ⟨t, mem, eq⟩ := geo.deRham.coefficientsIn (e.comp c.symm.toRingEquiv.toRingHom) φ y
    refine ⟨t, mem, fun g s hs => ?_⟩
    have := eq g (c.autCongr s) fun x => by simpa using hs (c.symm x)
    rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at this) (hV.resolve_left fun e => e.1 above).2 (unr v V g hV).1
  exact crys.move fun z => (place (algebraMap (𝓞 k) CharactersWithLocalConditions.Zb z)).symm.trans ((SetLike.ext_iff.1 (WeilDeligneTheory.ptV k v).ov z).trans (along z))

end MainClauses.ArithmeticGeometry.Proper
