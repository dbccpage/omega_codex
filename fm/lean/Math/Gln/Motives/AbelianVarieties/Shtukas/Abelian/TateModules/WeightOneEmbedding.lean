import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.WeightSplitting
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.RationalEndomorphismRing
import Gln.Motives.Shtukas.AbelianVarieties.Statement.NumberFieldTheorems
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Defs
import Gln.Motives.AbelianVarieties.Covers.Galois.Tate.DualBases

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.TateModuleRepresentations
open Filter Module Weights.Field Matrix Cover.Galois.Tate
open Weights.Statement hiding AbsoluteGaloisGroupOfRationals

variable {ℓ : ℕ} [Fact ℓ.Prime] {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module ℚ_[ℓ] V]
  [FiniteDimensional ℚ_[ℓ] V] {ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V}

theorem exists_connected {d : ℕ} (R : NumberFieldGaloisGroup K →* Matrix (Fin d) (Fin d) ℚ_[ℓ]) : ∃ N : OpenNormalSubgroup (NumberFieldGaloisGroup K),
    ∀ (P : MvPolynomial (Fin d × Fin d) ℚ_[ℓ]) (U : Set (NumberFieldGaloisGroup K)), IsOpen U → ∀ γ ∈ U, γ ∈ N →
      (∀ σ ∈ U, P.eval (fun i => R σ i.1 i.2) = 0) → ∀ σ ∈ N, P.eval (fun i => R σ i.1 i.2) = 0 := by
  let I (N : OpenNormalSubgroup (NumberFieldGaloisGroup K)) : Ideal (MvPolynomial (Fin d × Fin d) ℚ_[ℓ]) :=
    ⨅ σ ∈ N, RingHom.ker (MvPolynomial.eval fun i => R σ i.1 i.2)
  have mem (N P) : P ∈ I N ↔ ∀ σ ∈ N, P.eval (fun i => R σ i.1 i.2) = 0 := by simp [I]
  obtain ⟨_, ⟨N, rfl⟩, max⟩ := wellFounded_gt.has_min (Set.range I) ⟨_, ⟨⊤, inferInstanceAs (⊤ : Subgroup _).Normal⟩, rfl⟩
  refine ⟨N, fun P U o γ hγ hN h σ hσ => ?_⟩
  obtain ⟨N', sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (o.preimage (continuous_const_mul γ)) (by simpa using hγ)
  have eq : I N = I (N ⊓ N') := eq_of_le_of_not_lt (fun P h => (mem (N ⊓ N') _).2 fun σ hσ => (mem N _).1 h σ hσ.1) (max _ ⟨_, rfl⟩)
  obtain ⟨P', e⟩ : ∃ P' : MvPolynomial (Fin d × Fin d) ℚ_[ℓ],
      ∀ σ, P'.eval (fun i => R σ i.1 i.2) = P.eval fun i => R (γ * σ) i.1 i.2 :=
    ⟨MvPolynomial.bind₁ (fun i => ∑ j, .C (R γ i.1 j) * .X (j, i.2)) P, fun σ =>
      (MvPolynomial.eval₂Hom_bind₁ _ _ _ _).trans (by simp [Matrix.mul_apply])⟩
  have := (mem N P').1 (eq.ge ((mem _ _).2 fun σ hσ => (e σ).trans (h _ (sub hσ.2)))) (γ⁻¹ * σ)
    (N.toSubgroup.mul_mem (N.toSubgroup.inv_mem hN) hσ)
  rwa [e, mul_inv_cancel_left] at this

theorem exists_weightOne [Nontrivial V] (gal : IsNumberFieldGaloisRepresentation ρ) (ss : ρ.IsSemisimpleRepresentation) (pure : Pure ρ 1) :
    ∃ (W : WeightOne ℓ) (e : V ≃ₗ[ℚ_[ℓ]] Fin W.d → ℚ_[ℓ]), W.Connected ∧
      ∀ γ : W.H, ∃ σ, toQ K σ = γ.1 ∧ ∀ a, e (ρ σ a) = W.ρ γ *ᵥ e a := by
  obtain ⟨d, pos, ⟨b⟩⟩ : ∃ d, 0 < d ∧ Nonempty (Basis (Fin d) ℚ_[ℓ] V) := ⟨_, finrank_pos, ⟨finBasis _ _⟩⟩
  let m := LinearMap.toMatrixAlgEquiv b
  obtain ⟨R, hR⟩ : ∃ R : NumberFieldGaloisGroup K →* Matrix (Fin d) (Fin d) ℚ_[ℓ], ∀ σ, R σ = m (ρ σ) :=
    ⟨m.toMonoidHom.comp ρ, fun _ => rfl⟩
  obtain ⟨N, conn⟩ := exists_connected R
  obtain ⟨H, o, j, hj, range⟩ : ∃ H : Subgroup GalQ, IsOpen (H : Set GalQ) ∧ ∃ j : H →* NumberFieldGaloisGroup K,
      (∀ γ, toQ K (j γ) = γ.1) ∧ Set.range j = N.toSubgroup := by
    let e := N.toSubgroup.equivMapOfInjective (toQ K) toQ_injective
    refine ⟨N.toSubgroup.map (toQ K), (isOpenEmbedding_toQ K).isOpenMap _ N.isOpen,
      N.toSubgroup.subtype.comp e.symm.toMonoidHom, fun γ => congrArg Subtype.val (e.apply_symm_apply γ), ?_⟩
    exact (e.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe
  have emb : Topology.IsOpenEmbedding j := .of_comp _ (isOpenEmbedding_toQ K) (by
    rw [show toQ K ∘ j = Subtype.val from funext hj]; exact o.isOpenEmbedding_subtypeVal)
  obtain ⟨S, hS⟩ := Galois.exists_finset_of_cofinite (gal.unramified.and pure)
  obtain ⟨S', hS'⟩ := Galois.exists_unram o
  obtain ⟨p₀, large⟩ := eventually_atTop.1 ((eventually_gt_atTop ℓ).and
    ((S.eventually_cofinite_notMem.and S'.eventually_cofinite_notMem).filter_mono atTop_le_cofinite))
  refine ⟨⟨H, o, d, pos, R.comp j, ?_, ?_, p₀, (large _ le_rfl).1, fun {p v σ} hv le h => ?_, fun {p v f σ} hv le h => ?_⟩,
    b.equivFun, ?_, fun γ => ⟨j γ, hj γ, fun a => ?_⟩⟩
  · refine Continuous.comp (g := R) (continuous_matrix fun i k => ?_) emb.continuous
    simpa [hR, m, LinearMap.toMatrixAlgEquiv_apply] using gal.continuous (b k) (b.coord i)
  · have := Subgroup.quotient_finite_of_isOpen _ N.isOpen
    rw [MonoidHom.coe_comp, Set.range_comp, range]
    refine (Nondeg.normal R N.toSubgroup fun x hx h => ?_).semisimple
    obtain ⟨μ, rfl⟩ := Algebra.adjoin_le (S := (m.toAlgHom.comp ρ.asAlgebraHom).range)
      (by rintro _ ⟨g, -, rfl⟩; exact ⟨MonoidAlgebra.of _ _ g, by simp [hR]⟩) hx
    refine (map_eq_zero_iff m m.injective).2 (semisimple_iff_trace.1 ss μ fun g => ?_)
    rw [LinearMap.trace_mul_comm, LinearMap.trace_eq_matrix_trace _ b, LinearMap.toMatrix_mul]
    exact h _ (Algebra.subset_adjoin ⟨g, trivial, hR g⟩)
  · obtain ⟨w, rfl, rfl⟩ := hv.exists_algebraicPrime
    have i := h.isInertia hv.prime
    have mem := hS' w (large _ le).2.2 σ i
    obtain ⟨u, hu, i⟩ := Galois.place_of_isInertia (v := w) (g := j ⟨σ, mem⟩) (by rwa [hj])
    exact ⟨mem, by rw [MonoidHom.comp_apply, hR, (hS u (hu ▸ (large _ le).2.1)).1 _ i, map_one]⟩
  · obtain ⟨u, F, i, k, hu, norm, hF, hi, e⟩ := exists_pow hv (σ := j σ) (f := f) (by rwa [hj])
    obtain ⟨unr, pure⟩ := hS u (hu ▸ (large _ le).2.1)
    obtain ⟨P, hP, roots⟩ := (pure F hF).pow k
    refine ⟨P, ?_, fun z hz => ?_⟩
    · rw [MonoidHom.comp_apply, hR, e, map_mul, unr i hi, one_mul, map_pow ρ, ← hP]
      exact LinearMap.charpoly_toMatrix _ b
    · rw [roots z hz, pow_right_comm, Int.cast_one, ← Real.sqrt_eq_rpow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact_mod_cast norm
  · rintro P U o ⟨γ, hγ⟩ h σ
    exact conn P (j '' U) (emb.isOpenMap _ o) (j γ) ⟨γ, hγ, rfl⟩ (range.le ⟨γ, rfl⟩) (Set.forall_mem_image.2 h) _
      (range.le ⟨σ, rfl⟩)
  · change _ = R (j γ) *ᵥ _
    rw [hR]
    exact (LinearMap.toMatrix_mulVec_repr b b _ a).symm

theorem exists_embedding [Nontrivial V] (res : WeilRestriction K) (occ : ∀ W : WeightOne ℓ, W.Connected → W.Occurs)
    (gal : IsNumberFieldGaloisRepresentation ρ) (ss : ρ.IsSemisimpleRepresentation) (pure : Pure ρ 1) :
    ∃ (m : ℕ) (τ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) (Fin m → ℚ_[ℓ])) (f : ρ.IntertwiningMap τ),
      IsTate τ ∧ Function.Injective f := by
  obtain ⟨W, e, conn, hW⟩ := exists_weightOne gal ss pure
  obtain ⟨K', _, _, _, A, n, τ, f, ⟨S⟩, inj, hf⟩ := occ W conn
  let c := closureEquiv K
  let _ : Algebra K' (AlgebraicClosure K) := (c.symm.toRingHom.comp (algebraMap K' Qbar)).toAlgebra
  let c' : Qbar ≃ₐ[K'] AlgebraicClosure K := .ofRingEquiv (f := c.symm) fun _ => rfl
  obtain ⟨τ, ⟨S⟩, key⟩ : ∃ τ : Representation ℚ_[ℓ] Gal(AlgebraicClosure K/K') (Fin n → ℚ_[ℓ]), Nonempty (TateModule A τ) ∧
      ∀ h, ∃ σ : NumberFieldGaloisGroup K, (∀ x, h x = σ x) ∧ ∀ a, f (e (ρ σ a)) = τ h (f (e a)) := by
    refine ⟨_, ⟨S.change c'⟩, fun h => ?_⟩
    obtain ⟨γ, eq, hγ⟩ := hf (AlgEquiv.autCongr c'.symm h)
    obtain ⟨σ, hσ, he⟩ := hW γ
    refine ⟨σ, fun x => c.injective ?_, fun a => by rw [he, hγ]; rfl⟩
    rw [← toQ_apply, hσ, ← eq]
    exact congrArg (fun x => c (h x)) (c.symm_apply_apply x).symm
  have : Algebra.IsAlgebraic K' Qbar := .tower_top (K := ℚ) K'
  have : IsAlgClosure K' (AlgebraicClosure K) := ⟨inferInstance, c'.isAlgebraic⟩
  obtain ⟨i, hi⟩ : ∃ i : K →+* K', ∀ x, algebraMap K' (AlgebraicClosure K) (i x) = algebraMap K _ x := by
    choose i hi using fun x : K => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K')
      (algebraMap K (AlgebraicClosure K) x)).2 fun h => (key h).elim fun σ hσ => (hσ.1 _).trans (σ.commutes x)
    have inj := (algebraMap K' (AlgebraicClosure K)).injective
    exact ⟨⟨⟨⟨i, inj (by simp only [hi, map_one])⟩, fun _ _ => inj (by simp only [hi, map_mul])⟩,
      inj (by simp only [hi, map_zero]), fun _ _ => inj (by simp only [hi, map_add])⟩, hi⟩
  let _ := i.toAlgebra
  have : IsScalarTower K K' (AlgebraicClosure K) := .of_algebraMap_eq fun x => (hi x).symm
  obtain ⟨B, m, τ', π, T, ind⟩ := res ℓ K' A n τ S
  have ex (a : V) := ind (fun σ => f (e (ρ σ a))) fun h σ => by
    obtain ⟨s, eq, hs⟩ := key h
    rw [show h.restrictScalars K = s from AlgEquiv.ext eq, map_mul]
    exact hs _
  choose w hw uniq using ex
  refine ⟨m, τ', ⟨⟨⟨w, fun a b => (uniq _ _ ?_).symm⟩, fun c a => (uniq _ _ ?_).symm⟩,
    fun g => LinearMap.ext fun a => (uniq _ _ fun σ => ?_).symm⟩, ⟨B, T⟩, fun a b (h : w a = w b) => e.injective (inj ?_)⟩
  · simp [hw]
  · simp [hw]
  · simpa using hw a (σ * g)
  · have := hw a 1
    rw [h, hw] at this
    simpa using this.symm

end ShtukaTheory.Abelian.TateModuleRepresentations
