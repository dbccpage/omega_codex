import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Prime
import Gln.Motives.AbelianVarieties.Weights.Examples.Basic
import Gln.GaussianModel.Foundations.MotivesFromCodes

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Hodge
open ShtukaTheory.Abelian ShtukaTheory.Abelian.Twist Matrix Filter Topology Polynomial NumberField IsDedekindDomain
open GaussianFoundations.SlidingFunctions (IsStable IsSemisimple IsIrreducible IsFrobAt InInertiaAt normOf SmallTraces)

section
open GaussianFoundations.SlidingFunctions.Systems

theorem exists_hom_of_char {G : Type} [Group G] {H : Subgroup G} {d n r : ℕ} {ρ : H →* Matrix (Fin d) (Fin d) ℂ}
    {T : H →* Matrix (Fin n) (Fin n) ℂ} {π : H →* Matrix (Fin r) (Fin r) ℂ} (i : IsIrreducible ρ) (s : IsSemisimple π)
    (e : ∀ σ, (π σ).trace = (T σ).trace) {A : Matrix (Fin n) (Fin d) ℂ} (ne : A ≠ 0) (c : ∀ σ, T σ * A = A * ρ σ) :
    ∃ B : Matrix (Fin r) (Fin d) ℂ, B ≠ 0 ∧ ∀ σ, π σ * B = B * ρ σ := by
  have e' : char π = char T := char_eq (fun _ => char_of_notMem _) fun g => by rw [char_coe, e]
  refine (Proof.mem_pieces_iff_hom i s).1 (by_contra fun m => ne ?_)
  rw [e'] at m
  obtain ⟨a, o, z⟩ := Proof.exists_alg (isChar_char T) i 1
  rw [shift_char, mult_eq_zero.2 m, Nat.cast_zero, zero_smul] at z
  obtain ⟨j, z⟩ := entry_alg_eq_zero.1 z 1
  have k b : alg T b * A = A * alg ρ b := by
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h k => simp [Matrix.add_mul, Matrix.mul_add, h, k]
    | single => simp [c]
  have := k ((1 * a) ^ j)
  rw [z, one_mul, map_pow, o, one_pow, Matrix.zero_mul, Matrix.mul_one] at this
  exact this.symm

theorem exists_abs {k : IntermediateField ℚ Qbar} [NumberField k] (𝔭 : HeightOneSpectrum (𝓞 k)) (𝔓 : Ideal (𝓞 Qbar))
    [𝔓.IsPrime] [𝔓.LiesOver 𝔭.asIdeal] {σ : GalQ} {q : ℕ} (hq : q ≠ 0) (h : ∀ x, σ • x - x ^ q ∈ 𝔓) :
    ∃ v, IsPrimeOver (primeOf 𝔭) v ∧ IsFrob v q σ := by
  have hp := (Proof.residue 𝔭).1
  obtain ⟨w, e, l⟩ := ShtukaTheory.AlgebraicPrime.exists_of_ideal hp 𝔓 (Proof.primeOf_mem 𝔭 𝔓)
  rw [← e] at hp ⊢
  exact ⟨w.abs, w.isPrimeOver hp, fun a ha => ShtukaTheory.AlgebraicPrime.abs_lt_of_pow hp (fun x hx => (l _).1 (h ⟨x, hx⟩)) hq ha⟩

theorem exists_isFrobAt {k : IntermediateField ℚ Qbar} [NumberField k] {p v} {σ : GalQ} (hv : IsPrimeOver p v)
    (f : IsFrob v p σ) (m : σ ∈ k.fixingSubgroup) : ∃ 𝔭, primeOf 𝔭 = p ∧ IsFrobAt 𝔭 ⟨σ, m⟩ := by
  obtain ⟨w, rfl, rfl⟩ := hv.exists_algebraicPrime
  have hp := hv.prime
  obtain ⟨𝔭, e, h⟩ := exists_degree_one (k := k) hp
    ⟨w.ideal hp, inferInstance, ShtukaTheory.AlgebraicPrime.p_mem_ideal hp, fun x => f x (ShtukaTheory.AlgebraicPrime.abs_le_one hp x.2)⟩ m
  exact ⟨𝔭, by rw [primeOf, e, hp.minFac_eq], h⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {n m : ℕ}

theorem trace_small (ι : ℚ_[ℓ] →+* ℂ) {A : Matrix (Fin n) (Fin n) ℚ_[ℓ]} {P : ℤ[X]} {q : ℝ} (hq : 1 ≤ q)
    (e : A.charpoly = P.map (Int.castRingHom _)) (w : ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = q) :
    ∃ a : ℤ, A.trace = a ∧ |(a : ℝ)| ≤ n * q := by
  have t : A.trace = (-P.nextCoeff : ℤ) := by
    rw [trace_eq_neg_charpoly_nextCoeff, e, nextCoeff_map (RingHom.injective_int _)]; simp
  refine ⟨_, t, ?_⟩
  generalize -P.nextCoeff = a at t
  have u : (a : ℂ) = (A.map ι).charpoly.roots.sum := by
    rw [← trace_eq_sum_roots_charpoly, ← AddMonoidHom.map_trace, t, map_intCast]
  have c : (A.map ι).charpoly.roots.card = n := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [← Complex.norm_intCast, u]
  refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ q ?_).trans_eq (by simp [c]))
  refine Multiset.forall_mem_map_iff.2 fun z hz => ?_
  have := w z (by
    have := isRoot_of_mem_roots hz
    rwa [charpoly_map, e, Polynomial.map_map, RingHom.eq_intCast' (RingHom.comp _ _), ← algebraMap_int_eq, IsRoot,
      eval_map_algebraMap] at this)
  nlinarith [norm_nonneg z]

theorem exists_system (ι : ℚ_[ℓ] →+* ℂ) {k : IntermediateField ℚ Qbar} [NumberField k] {S : Finset ℕ}
    {T : GalQ → Matrix (Fin n) (Fin n) ℚ_[ℓ]} (h : IsRep k.fixingSubgroup S T) :
    ∃ Y : GaussianFoundations.SlidingFunctions.System k ℓ, ∀ σ, (Y.ρ σ).trace = (T σ).trace := by
  have good : ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 k) in cofinite, primeOf 𝔭 ∉ S :=
    tendsto_primeOf.eventually (Nat.cofinite_eq_atTop ▸ S.eventually_cofinite_notMem)
  obtain ⟨Y, -, e⟩ := GaussianFoundations.Fourth.basics.semisimplify k ℓ n ⟨h.hom, h.continuous_hom⟩
    (good.mono fun 𝔭 g σ ⟨𝔓, _, _, f⟩ => by
      obtain ⟨v, hv, f⟩ := exists_abs 𝔭 𝔓 (σ := σ.1) one_ne_zero (by simpa using f)
      exact h.unramified hv g σ.2 f)
    ⟨1, n, GaussianFoundations.SlidingFunctions.Elliptic.densityOne (good.mono fun 𝔭 g σ ⟨𝔓, _, _, f⟩ => by
      obtain ⟨hp, -, N, -⟩ := Proof.residue 𝔭
      rw [N] at f ⊢
      obtain ⟨v, hv, f⟩ := exists_abs 𝔭 𝔓 (σ := σ.1) (pow_ne_zero _ hp.ne_zero) f
      obtain ⟨P, e, w⟩ := h.weil hv g σ.2 f
      rw [Real.rpow_one, Nat.cast_pow]
      exact trace_small ι (one_le_pow₀ (mod_cast hp.one_le)) e w)⟩
  exact ⟨Y, fun σ => (e σ).1⟩

theorem isIrreducible_of_span {G L : Type} [Group G] [Field L] [NeZero m] (κ : L →+* ℂ) (ρ : G →* Matrix (Fin m) (Fin m) ℂ)
    {s : Set (Matrix (Fin m) (Fin m) L)} (sp : Submodule.span L s = ⊤) (h : ∀ B ∈ s, ∃ g, ∃ c : ℂ, ρ g = c • B.map κ) :
    IsIrreducible ρ := by
  refine ⟨NeZero.pos m, fun V st => or_iff_not_imp_left.2 fun ne => ?_⟩
  obtain ⟨x, hx, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have all (B : Matrix (Fin m) (Fin m) L) : B.map κ *ᵥ x ∈ V := by
    have : B ∈ Submodule.span L s := sp ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem B hB =>
      obtain ⟨g, c, e⟩ := h B hB
      have c0 : c ≠ 0 := by
        rintro rfl
        exact ((Group.isUnit g).map ρ).ne_zero (e.trans (zero_smul ..))
      have := st g x hx
      rwa [e, smul_mulVec, V.smul_mem_iff c0] at this
    | zero => simp
    | add a b _ _ i j => rw [Matrix.map_add _ (map_add κ), add_mulVec]; exact add_mem i j
    | smul c a _ i => rw [map_smul_eq, smul_mulVec]; exact V.smul_mem _ i
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
  rw [eq_top_iff, ← (Pi.basisFun ℂ (Fin m)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  refine (V.smul_mem_iff hj).1 ?_
  convert all (single i j 1)
  ext a
  by_cases e : i = a <;> simp [mulVec, dotProduct, single_apply, apply_ite κ, e, eq_comm]

theorem exists_field (e : Qbar →+* ℂ) (E : Subfield ℂ) [NumberField E] :
    ∃ N : IntermediateField ℚ Qbar, FiniteDimensional ℚ N ∧ ∀ x ∈ E, ∃ a ∈ N, e a = x := by
  let N : IntermediateField ℚ Qbar := (E.comap e).toIntermediateField fun x => by simp
  let f : N →+* E := (e.comp N.subtype).codRestrict E fun x => x.2
  refine ⟨N, .of_injective f.toRatAlgHom.toLinearMap f.injective, fun x hx => ?_⟩
  let := e.toAlgebra
  have : IsScalarTower ℚ Qbar ℂ := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have i : IsIntegral ℚ x := (Algebra.IsIntegral.isIntegral (R := ℚ) (⟨x, hx⟩ : E)).map E.subtype.toRatAlgHom
  obtain ⟨a, rfl⟩ := minpoly.mem_range_of_degree_eq_one Qbar x
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible i.tower_top))
  exact ⟨a, hx, rfl⟩

theorem exists_traceField [NeZero m] (j : Qbar →+* PadicAlgCl ℓ) {H : Subgroup GalQ} {S : Finset ℕ}
    {T : GalQ → Matrix (Fin n) (Fin n) ℚ_[ℓ]} (h : IsRep H S T) {β : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)}
    (sp : Spans β) (ϑ : GalQ → PadicAlgCl ℓ) {i q}
    (s : ∀ᶠ σ in 𝓝 (1 : GalQ), Summand ((T σ).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))) (ϑ σ • β σ) i q) :
    ∃ N : IntermediateField ℚ Qbar, FiniteDimensional ℚ N ∧ AtSplit fun _ _ σ => ∃ a ∈ N, j a = ϑ σ * (β σ).trace := by
  obtain ⟨κ⟩ := Weights.Examples.exists_j ℓ
  obtain ⟨k, _, hk⟩ := (krullTopology_mem_nhds_one_iff ℚ Qbar _).1 (s.and (h.isOpen.mem_nhds (one_mem H)))
  have : NumberField k := {}
  have o := k.fixingSubgroup_isOpen
  replace h := h.mono o (fun σ m => (hk m).2) subset_rfl
  let ι := κ.comp (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))
  let T' := ι.mapMatrix.toMonoidHom.comp h.hom
  have s' (σ : k.fixingSubgroup) : Summand (T' σ) ((ϑ σ • β σ).map κ) (i.map κ) (q.map κ) := (hk σ.2).1.map κ
  let ρ : k.fixingSubgroup →* Matrix (Fin m) (Fin m) ℂ :=
    { toFun σ := (ϑ σ • β σ).map κ
      map_one' := by rw [← (s' 1).eq, map_one, Matrix.mul_one, (s' 1).one]
      map_mul' σ τ := by rw [← (s' (σ * τ)).eq, map_mul, ((s' σ).mul (s' τ)).eq] }
  have irr : IsIrreducible ρ := isIrreducible_of_span κ ρ (sp _ (o.mem_nhds (one_mem _))) <| by
    rintro _ ⟨σ, m, rfl⟩
    exact ⟨⟨σ, m⟩, _, map_smul_eq κ _ _⟩
  obtain ⟨Y, e⟩ := exists_system ι h
  have piece := exists_hom_of_char (T := T') (π := ι.mapMatrix.toMonoidHom.comp Y.ρ.toMonoidHom) irr
    (isSemisimple_iff.2 ((tight_map _ ι).2 (isSemisimple_iff.1 Y.semisimple)))
    (fun σ => (AddMonoidHom.map_trace ι _).symm.trans ((congrArg ι (e σ)).trans (AddMonoidHom.map_trace ι _)))
    (A := i.map κ) (fun z => by simpa [z] using (s' 1).one) fun σ => (s' σ).incl
  obtain ⟨E, _, mem, -⟩ := GaussianFoundations.Fourth.trace_fields k ℓ Y ι ⟨m, ρ, irr, piece⟩
  obtain ⟨N, fin, hN⟩ := exists_field (κ.comp j) E
  obtain ⟨p₀, good⟩ := eventually_atTop.1 (GaussianFoundations.Fourth.basics.good k ℓ Y).1
  refine ⟨N, fin, p₀, mem_of_superset (o.mem_nhds (one_mem _)) fun σ m p v hv le f => ?_⟩
  obtain ⟨𝔭, e, f⟩ := exists_isFrobAt hv f m
  obtain ⟨a, ha, e⟩ := hN _ (mem 𝔭 _ ⟨p, good p le hv.prime, (Proof.natCast_mem 𝔭 hv.prime).2 e⟩ f)
  refine ⟨a, ha, κ.injective (e.trans ?_)⟩
  rw [← smul_eq_mul, ← trace_smul]
  exact (AddMonoidHom.map_trace κ _).symm

end

theorem u4 {ℓ : ℕ} [Fact ℓ.Prime] (u8 : U8 ℓ) : U4 ℓ := by
  rintro pub V m _ j β ϑ - var sp ⟨s, r, tw⟩
  obtain ⟨K, _, S, n, T, -, i, q, -, -, h, k⟩ := u8 pub m β var
  generalize K.fixingSubgroup = H at h k
  have near := h.isOpen.mem_nhds (one_mem H)
  obtain ⟨N, _, p, a⟩ := exists_traceField j (isRep_rep V) sp ϑ tw
  obtain ⟨N', _, p', b⟩ := exists_traceField j h sp (fun _ => 1) (i := i) (q := q)
    (mem_of_superset near fun σ m => by simpa using k σ m)
  have ne : ∀ᶠ σ in 𝓝 (1 : GalQ), (β σ).trace ≠ 0 := by
    have c : Continuous fun A : Matrix (Fin n) (Fin n) ℚ_[ℓ] =>
        (q * A.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) * i).trace :=
      ((continuous_const.matrix_mul (continuous_id.matrix_map (continuous_algebraMap _ _))).matrix_mul
        continuous_const).matrix_trace
    have one : (q * (T 1).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) * i).trace ≠ 0 := by
      rw [h.one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, (k 1 (one_mem H)).one, trace_one,
        Fintype.card_fin]
      exact Nat.cast_ne_zero.2 (NeZero.ne m)
    filter_upwards [(c.continuousAt.comp (h.continuous.continuousAt near)).eventually_ne one, near] with σ l m
    rwa [Function.comp_apply, (k σ m).eq] at l
  refine ⟨N ⊔ N', inferInstance, max p p', ?_⟩
  filter_upwards [a, b, ne] with σ a b ne t v hv le f
  obtain ⟨x, hx, a⟩ := a t v hv (le_of_max_le_left le) f
  obtain ⟨y, hy, b⟩ := b t v hv (le_of_max_le_right le) f
  refine ⟨x / y, div_mem (le_sup_left (a := N) (b := N') hx) (le_sup_right (a := N) (b := N') hy), ?_⟩
  rw [map_div₀, a, b, one_mul, mul_div_cancel_right₀ _ ne]

end AbelianMotives.ClassicalResults₂.Hodge
