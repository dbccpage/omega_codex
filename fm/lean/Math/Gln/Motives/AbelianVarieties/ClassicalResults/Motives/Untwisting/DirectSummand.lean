import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.BaseChange
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.HomologyAndWeil
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.WeightOneEmbedding

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Hodge
open ShtukaTheory.Abelian ShtukaTheory.Abelian.Twist ShtukaTheory.Abelian.TateModuleRepresentations Matrix Filter Topology Polynomial
open Weights.Statement (NumberFieldGaloisGroup Place IsFrobeniusAt IsInertiaAt IsContinuous ResidueFieldSize)
open Weights.Field (toQ closureEquiv below)

theorem exists_proj {Γ K L n m : Type} [Group Γ] [Field K] [Field L] [CharZero L] [Algebra K L] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (R : Γ →* Matrix n n K)
    (h : ∀ x ∈ Submodule.span K (Set.range R), (∀ g, (R g * x).trace = 0) → x = 0) (i : Matrix n m L)
    (inj : Function.Injective i.mulVec) (β : Γ → Matrix m m L) (e : ∀ g, (R g).map (algebraMap K L) * i = i * β g) :
    ∃ q, ∀ g, Summand ((R g).map (algebraMap K L)) (β g) i q := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Representation L Γ (n → L), ∀ g, ρ g = toLin' ((R g).map (algebraMap K L)) :=
    ⟨(toLinAlgEquiv' (R := L) (n := n)).toMonoidHom.comp ((algebraMap K L).mapMatrix.toMonoidHom.comp R), fun _ => rfl⟩
  have key (y) (hy : y ∈ Submodule.span L (Set.range ρ)) (l : L →ₗ[K] K) :
      (LinearMap.toMatrix' y).map l ∈ Submodule.span K (Set.range R) := by
    induction hy using Submodule.span_induction generalizing l with
    | mem y m =>
      obtain ⟨g, rfl⟩ := m
      convert Submodule.smul_mem _ (l 1) (Submodule.subset_span (R := K) (Set.mem_range_self (f := R) g)) using 1
      ext a b
      rw [hρ, LinearMap.toMatrix'_toLin', map_apply, map_apply, Algebra.algebraMap_eq_smul_one, map_smul]
      exact mul_comm _ _
    | zero => rw [map_zero, Matrix.map_zero _ (map_zero l)]; exact zero_mem _
    | add x y _ _ a b => rw [map_add, Matrix.map_add _ (map_add l)]; exact add_mem (a l) (b l)
    | smul c y _ a => rw [map_smul]; exact a (l ∘ₗ LinearMap.mulLeft K c)
  obtain ⟨W, st, compl⟩ := Weights.SatoTate.complement_of_nondeg (ρ := ρ) (fun μ t => by
      have m := asAlgebraHom_mem ρ μ
      generalize ρ.asAlgebraHom μ = y at m t
      obtain ⟨x, rfl⟩ := toLin'.surjective y
      rw [map_eq_zero_iff _ toLin'.injective]
      ext a b
      refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun l => ?_
      have k := key _ m l
      rw [LinearMap.toMatrix'_toLin'] at k
      refine congrFun₂ (h _ k fun g => ?_) a b
      have := t g
      rw [hρ, Module.End.mul_eq_comp, ← toLin'_mul, Matrix.trace_toLin'_eq] at this
      have := congrArg l this
      simpa [Matrix.trace, mul_apply, ← Algebra.smul_def] using this)
    (LinearMap.range (toLin' i)) (by
      rintro g _ ⟨w, rfl⟩
      exact ⟨β g *ᵥ w, by simp [hρ, e]⟩)
  obtain ⟨q, hq⟩ := toLin'.surjective (LinearMap.linearProjOfIsCompl W (toLin' i) inj compl)
  have one : q * i = 1 := toLin'.injective (LinearMap.ext fun w => by
    rw [toLin'_mul, hq, toLin'_one]; exact LinearMap.linearProjOfIsCompl_apply_left W _ inj compl w)
  have zero (w) (m : w ∈ W) : q *ᵥ w = 0 := by
    rw [← toLin'_apply, hq]; exact LinearMap.linearProjOfIsCompl_apply_right' _ _ _ _ _ m
  refine ⟨q, fun g => ⟨one, e g, toLin'.injective (LinearMap.ext fun w => ?_)⟩⟩
  obtain ⟨_, ⟨a, rfl⟩, b, m, rfl⟩ := Submodule.mem_sup.1 (compl.sup_eq_top.ge (Submodule.mem_top (x := w)))
  have z := zero _ (st g b m)
  rw [hρ, toLin'_apply, mulVec_mulVec] at z
  simp only [toLin'_apply, mulVec_add, mulVec_mulVec, z]
  rw [← mulVec_mulVec b, zero b m, mulVec_zero, Matrix.mul_assoc, e, ← Matrix.mul_assoc, Matrix.mul_assoc (β g), one,
    Matrix.one_mul, Matrix.mul_one]

variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K]

theorem exists_pow_conj {p f : ℕ} {v} (hv : IsPrimeOver p v) (g : GalQ) {σ : NumberFieldGaloisGroup K}
    (h : IsFrob v (p ^ f) (g⁻¹ * toQ K σ * g)) :
    ∃ (u : Place K) (F i : NumberFieldGaloisGroup K) (k : ℕ), below u = p ∧ ResidueFieldSize u ^ k = p ^ f ∧ IsFrobeniusAt u F ∧ IsInertiaAt u i ∧
      σ = i * F ^ k := by
  obtain ⟨w, hw⟩ : ∃ w : AbsoluteValue Qbar ℝ, ∀ a, w a = v (g⁻¹ a) :=
    ⟨v.comp (f := (g⁻¹ : GalQ).toRingEquiv.toRingHom) (g⁻¹ : GalQ).injective, fun _ => rfl⟩
  refine exists_pow (v := w) ⟨hv.prime, fun a b => ?_, ?_⟩ fun a ha => ?_
  · rw [hw, hw, hw, map_add]; exact hv.ultra _ _
  · rw [hw, map_natCast, hv.apply_eq]
  · rw [hw] at ha ⊢
    have := h _ ha
    rwa [← AlgEquiv.mul_apply, mul_inv_cancel_right, AlgEquiv.mul_apply, ← map_pow, ← map_sub] at this

theorem exists_pure {A : AbelianVariety K} {n : ℕ} {ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) (Fin n → ℚ_[ℓ])}
    (S : TateModule A ρ) : ∃ s : Finset ℕ, ∀ u : Place K, below u ∉ s →
      (∀ σ, IsInertiaAt u σ → ρ σ = 1) ∧ ∀ σ, IsFrobeniusAt u σ → PureAt (ρ σ) √(ResidueFieldSize u) := by
  obtain ⟨s, hs⟩ := ShtukaTheory.Galois.exists_finset_of_cofinite (homology_and_weil_holds.weil K (MainClauses.AbelianCuspForms.Bridge.toCol A))
  refine ⟨insert ℓ s, fun u hu => ?_⟩
  rw [Finset.mem_insert, not_or] at hu
  obtain ⟨P, t, roots, H⟩ := hs u hu.2
  obtain ⟨a, b⟩ := H ℓ n ρ (MainClauses.AbelianCuspForms.Bridge.tateToCol S)
    (mt (Weights.Field.natCast_mem_iff Fact.out u).1 hu.1)
  refine ⟨a, fun σ hσ => ⟨P, (b σ hσ).1, fun z hz => ?_⟩⟩
  have : ‖z‖ ^ 2 = ResidueFieldSize u := roots z hz
  rw [← this, Real.sqrt_sq (norm_nonneg z)]

theorem isContinuous_tate {A : AbelianVariety K} {n : ℕ} {ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) (Fin n → ℚ_[ℓ])}
    (S : TateModule A ρ) : IsContinuous ρ := by
  obtain ⟨g, r, -, H⟩ := homology A
  obtain ⟨ρ', S', c, -⟩ := H ℓ
  obtain ⟨e, -⟩ := S'.exists_equiv S
  intro v l
  obtain ⟨w, rfl⟩ := e.toLinearEquiv.surjective v
  convert c w (l ∘ₗ e.toLinearEquiv.toLinearMap) using 2 with σ
  exact congrArg l (e.toIntertwiningMap.isIntertwining _ _ σ w).symm

theorem exists_isRep {A : AbelianVariety K} {n : ℕ} {ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) (Fin n → ℚ_[ℓ])}
    (S : TateModule A ρ) (g : GalQ) (φ : NumberFieldGaloisGroup K →* GalQ) (hφ : ∀ σ, φ σ = g⁻¹ * toQ K σ * g) :
    ∃ (s : Finset ℕ) (T : GalQ → Matrix (Fin n) (Fin n) ℚ_[ℓ]), IsRep φ.range s T ∧
      ∀ σ, T (φ σ) = LinearMap.toMatrix' (ρ σ) := by
  have emb : IsOpenEmbedding φ := by
    rw [funext hφ]
    exact ((Homeomorph.mulLeft g⁻¹).trans (.mulRight g)).isOpenEmbedding.comp (Weights.Field.isOpenEmbedding_toQ K)
  obtain ⟨T, hT⟩ : ∃ T : GalQ → Matrix (Fin n) (Fin n) ℚ_[ℓ], ∀ σ, T (φ σ) = LinearMap.toMatrix' (ρ σ) :=
    ⟨fun γ => LinearMap.toMatrix' (ρ (Function.invFun φ γ)), fun σ => by
      beta_reduce; rw [Function.leftInverse_invFun emb.injective σ]⟩
  obtain ⟨s, hs⟩ := exists_pure S
  refine ⟨s, T, ⟨emb.isOpen_range, by rw [← map_one φ, hT, map_one, LinearMap.toMatrix'_one], ?_, ?_, ?_, ?_⟩, hT⟩
  · rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩
    rw [← map_mul, hT, hT, hT, map_mul, LinearMap.toMatrix'_mul]
  · rintro _ ⟨σ, rfl⟩
    refine (emb.continuousAt_iff.1 (Continuous.continuousAt ?_)).continuousWithinAt
    refine continuous_matrix fun a b => ?_
    simp only [Function.comp_apply, hT, LinearMap.toMatrix'_apply]
    exact isContinuous_tate S _ (LinearMap.proj a)
  · rintro p v _ hv hp ⟨σ, rfl⟩ fr
    obtain ⟨u, F, j, k, hu, norm, -, hj, e⟩ := exists_pow_conj hv g (σ := σ) (f := 0) (by rwa [← hφ, pow_zero])
    obtain rfl : k = 0 := by
      have := Weights.Field.two_le_norm_place u
      have := Nat.pow_eq_one.1 (norm.trans (pow_zero p))
      omega
    rw [hT, e, pow_zero, mul_one, (hs u (hu ▸ hp)).1 j hj, LinearMap.toMatrix'_one]
  · rintro p v f _ hv hp ⟨σ, rfl⟩ fr
    obtain ⟨u, F, j, k, hu, norm, hF, hj, e⟩ := exists_pow_conj hv g (σ := σ) (f := f) (by rwa [← hφ])
    obtain ⟨unr, pure⟩ := hs u (hu ▸ hp)
    obtain ⟨P, hP, roots⟩ := (pure F hF).pow k
    refine ⟨P, ?_, fun z hz => ?_⟩
    · rw [hT, e, map_mul, unr j hj, one_mul, map_pow ρ, ← hP, ← charpoly_toLin', toLin'_toMatrix']
    · rw [roots z hz, pow_right_comm, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact_mod_cast norm

theorem exists_proj_of_semisimple {Γ k L n m : Type} [Group Γ] [Field k] [Field L] [CharZero k] [CharZero L]
    [Algebra k L] [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] {ρ : Representation k Γ (n → k)}
    (ss : ρ.IsSemisimpleRepresentation) (i : Matrix n m L) (inj : Function.Injective i.mulVec) (β : Γ → Matrix m m L)
    (e : ∀ g, (LinearMap.toMatrix' (ρ g)).map (algebraMap k L) * i = i * β g) :
    ∃ q, ∀ g, Summand ((LinearMap.toMatrix' (ρ g)).map (algebraMap k L)) (β g) i q := by
  obtain ⟨R, hR⟩ : ∃ R : Γ →* Matrix n n k, ∀ σ, LinearMap.toMatrix' (ρ σ) = R σ :=
    ⟨(LinearMap.toMatrixAlgEquiv' (R := k) (n := n)).toMonoidHom.comp ρ, fun _ => rfl⟩
  simp only [hR] at e ⊢
  refine exists_proj R (fun x hx t => ?_) i inj β e
  have hρ (g) : ρ g = toLin' (R g) := by rw [← hR, toLin'_toMatrix']
  refine (map_eq_zero_iff _ toLin'.injective).1 (ShtukaTheory.Galois.eq_zero_of_trace ss ?_ fun g => ?_)
  · refine (Submodule.span_le (p := (Submodule.span k (Set.range ρ)).comap toLin'.toLinearMap)).2 ?_ hx
    rintro _ ⟨g, rfl⟩
    exact Submodule.subset_span ⟨g, hρ g⟩
  · rw [hρ, Module.End.mul_eq_comp, ← toLin'_mul, Matrix.trace_toLin'_eq, t]

variable (K) in
theorem nonempty_closureEquiv [Algebra K Qbar] : Nonempty (Qbar ≃ₐ[K] AlgebraicClosure K) :=
  have : IsScalarTower ℚ K Qbar := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have : IsAlgClosure K Qbar := ⟨inferInstance, .tower_top (K := ℚ) K⟩
  ⟨IsAlgClosure.equiv K _ _⟩

theorem InVarietyOver.exists_summand (pub : NumberFieldAbelianVarietyTheorems) {K : IntermediateField ℚ Qbar} [NumberField K] {m : ℕ}
    {β : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)} (h : InVarietyOver K β) :
    ∃ (S : Finset ℕ) (n : ℕ) (T : GalQ → Matrix (Fin n) (Fin n) ℚ_[ℓ])
      (τ : Representation ℚ_[ℓ] Gal(Qbar/K) (Fin n → ℚ_[ℓ])) (i : Matrix (Fin n) (Fin m) (PadicAlgCl ℓ))
      (q : Matrix (Fin m) (Fin n) (PadicAlgCl ℓ)), IsTate τ ∧
      (∀ (σ : Gal(Qbar/K)) (γ : GalQ), (∀ a, σ a = γ a) → LinearMap.toMatrix' (τ σ) = T γ) ∧
      IsRep K.fixingSubgroup S T ∧
      ∀ σ ∈ K.fixingSubgroup, Summand ((T σ).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))) (β σ) i q := by
  obtain ⟨A, n, τ, i, ⟨S⟩, inj, ev⟩ := h
  obtain ⟨c⟩ := nonempty_closureEquiv K
  obtain ⟨g, hg⟩ : ∃ g : GalQ, ∀ a, g a = closureEquiv K (c a) :=
    ⟨.ofRingEquiv (f := c.toRingEquiv.trans (closureEquiv K)) fun x => by simp, fun _ => rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : NumberFieldGaloisGroup K →* GalQ, ∀ σ, φ σ = g⁻¹ * toQ K σ * g :=
    ⟨(MulAut.conj g⁻¹).toMonoidHom.comp (toQ K), fun σ => by simp⟩
  have eq (σ a) : AlgEquiv.autCongr c.symm σ a = φ σ a := g.injective <| by
    rw [hφ, ← AlgEquiv.mul_apply g (g⁻¹ * toQ K σ * g), mul_assoc, mul_inv_cancel_left, AlgEquiv.mul_apply, hg, hg,
      Weights.Field.toQ_apply]
    simp
  have onto (σ : Gal(Qbar/K)) (γ : GalQ) (e : ∀ a, σ a = γ a) : ∃ s, AlgEquiv.autCongr c.symm s = σ ∧ φ s = γ := by
    obtain ⟨s, rfl⟩ := (AlgEquiv.autCongr c.symm).surjective σ
    exact ⟨s, rfl, AlgEquiv.ext fun a => (eq s a).symm.trans (e a)⟩
  have range : K.fixingSubgroup = φ.range := by
    refine le_antisymm (fun γ m => ?_) ?_
    · exact (onto (K.fixingSubgroupEquiv ⟨γ, m⟩) γ fun _ => rfl).imp fun _ h => h.2
    · rintro _ ⟨s, rfl⟩
      exact (K.mem_fixingSubgroup_iff _).2 fun a m => (eq s a).symm.trans ((AlgEquiv.autCongr c.symm s).commutes ⟨a, m⟩)
  obtain ⟨s, T, rep, hT⟩ := exists_isRep (S.change c) g φ hφ
  obtain ⟨q, hq⟩ := exists_proj_of_semisimple (((pub K).2 A).semisimple (S.change c)) i inj (fun σ => β (φ σ))
    fun σ => ev _ _ (eq σ)
  rw [range]
  refine ⟨s, n, T, τ, i, q, ⟨A, ⟨S⟩⟩, fun σ γ e => ?_, rep, ?_⟩
  · obtain ⟨s, rfl, rfl⟩ := onto σ γ e
    exact (hT s).symm
  · rintro _ ⟨σ, rfl⟩
    rw [hT]
    exact hq σ

theorem direct_summand_weight_one_of_baseChange (base : U1c ℓ) : U8 ℓ := fun pub m β h => by
  obtain ⟨K, fin, k⟩ := base m β h
  have : NumberField K := {}
  exact ⟨K, this, (k K fin le_rfl).exists_summand pub⟩

variable (ℓ) in
theorem u8 : U8 ℓ := direct_summand_weight_one_of_baseChange (u1c ℓ)

end AbelianMotives.ClassicalResults₂.Hodge
