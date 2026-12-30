import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Defs
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.CompletedTensorFlatness
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation.UltralimitQuotients

noncomputable section
namespace FramedDeformation.JacobianKernelSplitting
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem pid (fd : FiniteDimensional ℚ_[l] E) : IsPrincipalIdealRing (OE E) := by
  have := LocalLiftingRing.noethO fd
  have := PolarisedDeformation.ca2.valuationRing_integers₂ (E := E)
  infer_instance

theorem split_core (fd : FiniteDimensional ℚ_[l] E) {n : ℕ} (p : Matrix (Fin n) (Fin n) (OE E))
    (β : OE E) (h : p * p = β • p) :
    ∃ (r : ℕ) (V : Matrix (Fin n) (Fin r) (OE E)) (L L' : Matrix (Fin r) (Fin n) (OE E)),
      p = V * L ∧ p * V = β • V ∧ L' * V = 1 := by
  classical
  have := pid fd
  let φ : (Fin n → OE E) →ₗ[OE E] (Fin n → OE E) :=
    Matrix.mulVecLin (β • (1 : Matrix (Fin n) (Fin n) (OE E)) - p)
  have hφ : ∀ v a, φ v a = β * v a - (p *ᵥ v) a := by
    intro v a
    simp [φ]
  obtain ⟨r, B⟩ := Submodule.basisOfPid (Pi.basisFun (OE E) (Fin n)) (LinearMap.ker φ)
  obtain ⟨r', B'⟩ := Submodule.basisOfPid (Pi.basisFun (OE E) (Fin n)) (LinearMap.range φ)
  have := Module.Free.of_basis B'
  obtain ⟨s, hs⟩ := Module.projective_lifting_property φ.rangeRestrict LinearMap.id
    φ.surjective_rangeRestrict
  have hs' : ∀ y : Fin n → OE E, φ (s (φ.rangeRestrict y)) = φ y := by
    intro y
    have := congrArg Subtype.val (LinearMap.congr_fun hs (φ.rangeRestrict y))
    simpa using this
  let ρ : (Fin n → OE E) →ₗ[OE E] LinearMap.ker φ :=
    LinearMap.codRestrict _ (LinearMap.id - s ∘ₗ φ.rangeRestrict) (fun y => by
      simp [LinearMap.mem_ker, hs'])
  have hρ : ∀ k : LinearMap.ker φ, ρ k = k := by
    intro k
    apply Subtype.ext
    have hk : φ.rangeRestrict (k : Fin n → OE E) = 0 := Subtype.ext k.2
    simp [ρ, hk]
  have hcol : ∀ j, (fun a => p a j) ∈ LinearMap.ker φ := by
    intro j
    rw [LinearMap.mem_ker]
    funext a
    rw [hφ]
    have h1 := congrFun (congrFun h a) j
    have h2 : (p *ᵥ fun a => p a j) a = (p * p) a j := rfl
    rw [h2, h1]
    simp
  refine ⟨r, Matrix.of fun a i => (B i : Fin n → OE E) a,
    Matrix.of fun i j => B.repr ⟨_, hcol j⟩ i,
    Matrix.of fun i a => B.repr (ρ (Pi.single a 1)) i, ?_, ?_, ?_⟩
  · refine Matrix.ext fun a j => ?_
    have h1 := congrFun (congrArg Subtype.val (B.sum_repr ⟨_, hcol j⟩)) a
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h1
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact mul_comm _ _
  · refine Matrix.ext fun a i => ?_
    have h1 : φ (B i : Fin n → OE E) = 0 := (B i).2
    have h2 := congrFun h1 a
    rw [hφ] at h2
    have h3 : (p * Matrix.of fun a i => (B i : Fin n → OE E) a) a i = (p *ᵥ (B i : Fin n → OE E)) a := rfl
    rw [h3]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact (sub_eq_zero.1 h2).symm
  · refine Matrix.ext fun i k => ?_
    have h1 : (B k : Fin n → OE E) = ∑ a, (B k : Fin n → OE E) a • Pi.single a (1 : OE E) := by
      funext c
      simp [Finset.sum_apply, Pi.single_apply]
    have h2 : ρ (B k : Fin n → OE E) = B k := hρ _
    rw [h1, map_sum] at h2
    have h3 := congrArg (fun y => B.repr y i) h2
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self] at h3
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [show (∑ a, (B.repr (ρ (Pi.single a 1))) i * (B k : Fin n → OE E) a) = ∑ a, (B k : Fin n → OE E) a * (B.repr (ρ (Pi.single a 1))) i from Finset.sum_congr rfl fun a _ => mul_comm _ _, h3]
    simp [Finsupp.single_apply, eq_comm]

theorem der_zero {R₀ R Λ D : Type} [CommRing R₀] [CommRing R] [CommRing Λ] [AddCommGroup D]
    [Module Λ D] {f : R₀ →+* R} {x : R →+* Λ} {δ : R → D} (h : δ ∈ DerivationsAlong f x D) : δ 0 = 0 := by
  have := h.1 0 0
  simpa using this

theorem der_ex {R₀ R : CompleteNoetherianLocalAlgebra E} {f : R₀.R →ₐ[OE E] R.R} (Q : Pres f) {Λ : Type} [CommRing Λ]
    (x : R.R →+* Λ) {D : Type} [AddCommGroup D] [Module Λ D] (v : Fin Q.n → D)
    (h : ∀ k, ∑ j, x (Q.g (Q.S.D j (Q.F k))) • v j = 0) :
    ∃ σ ∈ DerivationsAlong (f : R₀.R →+* R.R) x D, ∀ p, σ (Q.g p) = ∑ j, x (Q.g (Q.S.D j p)) • v j := by
  classical
  let τ : Q.S.P.R → D := fun p => ∑ j, x (Q.g (Q.S.D j p)) • v j
  have hadd : ∀ a b, τ (a + b) = τ a + τ b := by
    intro a b
    simp only [τ, map_add, add_smul, Finset.sum_add_distrib]
  have hmul : ∀ a b, τ (a * b) = x (Q.g a) • τ b + x (Q.g b) • τ a := by
    intro a b
    simp only [τ, Q.S.mul, map_add, map_mul, add_smul, mul_smul, Finset.sum_add_distrib,
      Finset.smul_sum]
  have hz : τ 0 = 0 := by simp [τ]
  have hg : ∀ p ∈ Ideal.span (Set.range Q.F), Q.g p = 0 := by
    intro p hp
    rw [← Q.ker] at hp
    exact hp
  have hspan : ∀ p ∈ Ideal.span (Set.range Q.F), τ p = 0 := by
    intro p hp
    refine Submodule.span_induction (p := fun p _ => τ p = 0) ?_ hz ?_ ?_ hp
    · rintro _ ⟨k, rfl⟩
      exact h k
    · intro a b _ _ ha hb
      rw [hadd, ha, hb, add_zero]
    · intro a y hy ih
      rw [smul_eq_mul, hmul, ih, hg y hy]
      simp
  have hker : ∀ p, Q.g p = 0 → τ p = 0 := by
    intro p hp
    refine hspan p ?_
    rw [← Q.ker]
    exact hp
  have hw : ∀ a b, Q.g a = Q.g b → τ a = τ b := by
    intro a b hab
    have h1 := hadd b (a - b)
    rw [add_sub_cancel, hker (a - b) (by simp [hab]), add_zero] at h1
    exact h1
  let σ : R.R → D := fun r => τ (Function.surjInv Q.surj r)
  have hσ : ∀ p, σ (Q.g p) = τ p := fun p => hw _ _ (Function.surjInv_eq Q.surj _)
  refine ⟨σ, ⟨?_, ?_, ?_⟩, hσ⟩
  · intro a b
    obtain ⟨a, rfl⟩ := Q.surj a
    obtain ⟨b, rfl⟩ := Q.surj b
    rw [← map_add, hσ, hσ, hσ, hadd]
  · intro a b
    obtain ⟨a, rfl⟩ := Q.surj a
    obtain ⟨b, rfl⟩ := Q.surj b
    rw [← map_mul, hσ, hσ, hσ, hmul]
  · intro r
    have h1 : (f : R₀.R →+* R.R) r = Q.g (Q.S.ι r) := by
      exact (DFunLike.congr_fun Q.comp r).symm
    rw [h1, hσ]
    simp [τ, Q.S.base]

theorem jac_zero (hD : DerivationsAlongPoint) {R₀ R : CompleteNoetherianLocalAlgebra E} {f : R₀.R →ₐ[OE E] R.R} (Q : Pres f) {Λ : Type}
    [CommRing Λ] [Algebra (OE E) Λ] [Finite Λ] (x : R.R →ₐ[OE E] Λ)
    (fd : FiniteDimensional ℚ_[l] E) {s : R.R → Λ}
    (hs : s ∈ DerivationsAlong (f : R₀.R →+* R.R) (x : R.R →+* Λ) Λ) (k : Fin Q.r) :
    ∑ j, x (Q.g (Q.S.D j (Q.F k))) * s (Q.g (Q.S.Y j)) = 0 := by
  have hδ : (fun p => s (Q.g p)) ∈ DerivationsAlong (Q.S.ι : R₀.R →+* Q.S.P.R)
      ((x.comp Q.g : Q.S.P.R →ₐ[OE E] Λ) : Q.S.P.R →+* Λ) Λ := by
    refine ⟨fun a b => ?_, fun a b => ?_, fun r => ?_⟩
    · simp only [map_add]
      exact hs.1 _ _
    · simp only [map_mul]
      exact hs.2.1 _ _
    · have h1 : Q.g (Q.S.ι r) = (f : R₀.R →+* R.R) r := DFunLike.congr_fun Q.comp r
      exact (congrArg s h1).trans (hs.2.2 r)
  have h2 := hD l E R₀ Q.n Q.S Λ (x.comp Q.g) Λ fd (.inl inferInstance) _ hδ (Q.F k)
  have h3 : Q.g (Q.F k) = 0 := by
    have : Q.F k ∈ RingHom.ker Q.g := by
      rw [Q.ker]
      exact Ideal.subset_span ⟨k, rfl⟩
    exact this
  simp only [h3, der_zero hs] at h2
  simpa using h2.symm

theorem proj_core (hD : DerivationsAlongPoint) {G : ℕ} {R₀ R : CompleteNoetherianLocalAlgebra E} {f : R₀.R →ₐ[OE E] R.R} (Q : Pres f) {Λ : Type}
    [CommRing Λ] [Algebra (OE E) Λ] [Finite Λ] (x : R.R →ₐ[OE E] Λ) (β : Λ)
    (fd : FiniteDimensional ℚ_[l] E)
    (hq : QuasiProjectiveRepresenting Λ (DerivationsAlong (f : R₀.R →+* R.R) (x : R.R →+* Λ)) β G) :
    ∃ s : Matrix (Fin Q.n) (Fin Q.r) Λ,
      (Matrix.of fun k j => x (Q.g (Q.S.D j (Q.F k)))) *
        (β • (1 : Matrix (Fin Q.n) (Fin Q.n) Λ) - s * Matrix.of fun k j => x (Q.g (Q.S.D j (Q.F k)))) = 0 := by
  classical
  obtain ⟨⟨m, s, ω, hs, hmain⟩, -⟩ := hq
  let Jac : Matrix (Fin Q.r) (Fin Q.n) Λ := Matrix.of fun k j => x (Q.g (Q.S.D j (Q.F k)))
  let W : Submodule Λ (Fin Q.n → Λ) := Submodule.span Λ (Set.range fun k => Jac k)
  have hfin : Finite ((Fin Q.n → Λ) ⧸ W) := Finite.of_surjective W.mkQ (Submodule.mkQ_surjective _)
  let v : Fin Q.n → (Fin Q.n → Λ) ⧸ W := fun j => W.mkQ (Pi.single j 1)
  have hsum : ∀ c : Fin Q.n → Λ, ∑ j, c j • (Pi.single j 1 : Fin Q.n → Λ) = c := by
    intro c
    funext a
    simp [Finset.sum_apply, Pi.single_apply]
  have hv : ∀ c : Fin Q.n → Λ, ∑ j, c j • v j = W.mkQ c := by
    intro c
    simp only [v, ← map_smul, ← map_sum, hsum]
  have hk : ∀ k, ∑ j, (x : R.R →+* Λ) (Q.g (Q.S.D j (Q.F k))) • v j = 0 := by
    intro k
    have h1 := hv (Jac k)
    refine Eq.trans h1 ?_
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨σ, hσ, hσv⟩ := der_ex Q (x : R.R →+* Λ) v hk
  have hY : ∀ j, σ (Q.g (Q.S.Y j)) = v j := by
    intro j
    rw [hσv]
    simp [Q.S.var]
  have hw : ∀ i, ∃ c : Fin Q.n → Λ, W.mkQ c = (ω i).sum fun b d => d • σ b :=
    fun i => Submodule.mkQ_surjective _ _
  choose Wv hWv using hw
  have hrow : ∀ j, ∃ t : Fin Q.r → Λ, ∑ k, t k • Jac k =
      β • (Pi.single j 1 : Fin Q.n → Λ) - ∑ i, s i (Q.g (Q.S.Y j)) • Wv i := by
    intro j
    have h1 := hmain _ σ hσ (Q.g (Q.S.Y j))
    simp only [hY, ← hWv] at h1
    have h2 : β • (Pi.single j 1 : Fin Q.n → Λ) - ∑ i, s i (Q.g (Q.S.Y j)) • Wv i ∈ W := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_smul, map_sum]
      simp only [map_smul]
      exact sub_eq_zero.2 h1
    exact (Submodule.mem_span_range_iff_exists_fun Λ).1 h2
  choose t ht using hrow
  have hJT : Jac * (Matrix.of fun j i => s i (Q.g (Q.S.Y j))) = 0 := by
    ext k i
    exact jac_zero hD Q x fd (hs i) k
  have hmat : β • (1 : Matrix (Fin Q.n) (Fin Q.n) Λ) - (Matrix.of t) * Jac =
      (Matrix.of fun j i => s i (Q.g (Q.S.Y j))) * Matrix.of Wv := by
    ext j a
    have h1 := congrFun (ht j) a
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul]
    rw [h1, Matrix.one_apply, Pi.single_apply]
    by_cases h : j = a
    · subst h; simp
    · have h' : a ≠ j := fun e => h e.symm
      simp [h, h']
  refine ⟨Matrix.of t, ?_⟩
  change Jac * (β • (1 : Matrix (Fin Q.n) (Fin Q.n) Λ) - (Matrix.of t) * Jac) = 0
  rw [hmat, ← Matrix.mul_assoc, hJT, Matrix.zero_mul]

end FramedDeformation.JacobianKernelSplitting
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation.UltralimitQuotients FramedDeformation.JacobianKernelSplitting

noncomputable section
namespace FramedDeformation.JacobianRankBound
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem finite_quotient_spanAlgebraMapPow (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (h0 : ϖ ≠ 0) (c : ℕ) :
    Finite (OE E ⧸ spanAlgebraMapPow ϖ c (OE E)) := by
  have hc : (ϖ ^ c : OE E) ≠ 0 := pow_ne_zero c h0
  have ha' : ((ϖ ^ c : OE E) : Ql l) ≠ 0 := fun h => hc (Subtype.ext h)
  obtain ⟨T, hT⟩ := net fd (norm_pos_iff.2 ha')
  refine Finite.of_surjective (fun t : T => Ideal.Quotient.mk (spanAlgebraMapPow ϖ c (OE E)) t.1) fun x => ?_
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨t, ht, h1⟩ := hT o
  refine ⟨⟨t, ht⟩, (Ideal.Quotient.eq.2 ?_).symm⟩
  exact Ideal.mem_span_singleton.2 (dvd_of_norm ha' h1.le)

theorem mk_pow_ne_zero_of_lt {ϖ : OE E} (hn : ¬IsUnit ϖ) (h0 : ϖ ≠ 0) {c d : ℕ} (hc : d < c) :
    Ideal.Quotient.mk (spanAlgebraMapPow ϖ c (OE E)) (ϖ ^ d) ≠ 0 := by
  intro h
  have h1 : ϖ ^ c ∣ ϖ ^ d := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
  exact absurd ((pow_dvd_pow_iff h0 hn).1 h1) (by omega)

theorem rank_core (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hn : ¬IsUnit ϖ) (h0 : ϖ ≠ 0)
    {b c G : ℕ} (hc : 2 * b < c) {R₀ R : CompleteNoetherianLocalAlgebra E} {f : R₀.R →ₐ[OE E] R.R} (Q : Pres f) {Λ : Type}
    [CommRing Λ] [Algebra (OE E) Λ] (x : R.R →ₐ[OE E] Λ)
    (φ : Λ →ₐ[OE E] OE E ⧸ spanAlgebraMapPow ϖ c (OE E))
    (hq : QuasiProjectiveRepresenting Λ (DerivationsAlong (f : R₀.R →+* R.R) (x : R.R →+* Λ)) (algebraMap _ Λ ϖ ^ b) G)
    {r : ℕ} (V : Matrix (Fin Q.n) (Fin r) (OE E)) (L' : Matrix (Fin r) (Fin Q.n) (OE E))
    (hL : L' * V = 1)
    (hJ : ∀ k i, ∑ j, φ (x (Q.g (Q.S.D j (Q.F k)))) * Ideal.Quotient.mk _ (V j i) = 0) : r ≤ G := by
  classical
  let mk := Ideal.Quotient.mk (spanAlgebraMapPow ϖ c (OE E))
  let _ : Algebra Λ (OE E ⧸ spanAlgebraMapPow ϖ c (OE E)) := (φ : Λ →+* OE E ⧸ spanAlgebraMapPow ϖ c (OE E)).toAlgebra
  have hsm : ∀ (t : Λ) (y : OE E ⧸ spanAlgebraMapPow ϖ c (OE E)), t • y = φ t * y := fun t y => Algebra.smul_def t y
  have hfin := finite_quotient_spanAlgebraMapPow fd h0 c
  have hne : mk (ϖ ^ (2 * b)) ≠ 0 := mk_pow_ne_zero_of_lt hn h0 hc
  have hnt : Nontrivial (OE E ⧸ spanAlgebraMapPow ϖ c (OE E)) := nontrivial_of_ne _ _ hne
  have hloc : IsLocalRing (OE E ⧸ spanAlgebraMapPow ϖ c (OE E)) :=
    IsLocalRing.of_surjective' mk Ideal.Quotient.mk_surjective
  have := pid fd
  have hpir : IsPrincipalIdealRing (OE E ⧸ spanAlgebraMapPow ϖ c (OE E)) :=
    IsPrincipalIdealRing.of_surjective mk Ideal.Quotient.mk_surjective
  have hder : ∀ i, ∃ σ ∈ DerivationsAlong (f : R₀.R →+* R.R) (x : R.R →+* Λ) (OE E ⧸ spanAlgebraMapPow ϖ c (OE E)),
      ∀ p, σ (Q.g p) = ∑ j, (x : R.R →+* Λ) (Q.g (Q.S.D j p)) • mk (V j i) := by
    intro i
    refine der_ex Q (x : R.R →+* Λ) (fun j => mk (V j i)) fun k => ?_
    simp only [hsm]
    exact hJ k i
  choose s hs hsv using hder
  have hY : ∀ j i, s i (Q.g (Q.S.Y j)) = mk (V j i) := by
    intro j i
    rw [hsv]
    simp [Q.S.var]
  have hβ : algebraMap Λ (OE E ⧸ spanAlgebraMapPow ϖ c (OE E)) (algebraMap _ Λ ϖ ^ b) ^ 2 ≠ 0 := by
    have h1 : algebraMap Λ (OE E ⧸ spanAlgebraMapPow ϖ c (OE E)) (algebraMap _ Λ ϖ ^ b) ^ 2 = mk (ϖ ^ (2 * b)) := by
      have h2 : algebraMap Λ (OE E ⧸ spanAlgebraMapPow ϖ c (OE E)) (algebraMap _ Λ ϖ) = mk ϖ := φ.commutes ϖ
      rw [map_pow, h2, ← map_pow, ← map_pow]
      congr 1
      ring
    rw [h1]
    exact hne
  refine hq.2 (OE E ⧸ spanAlgebraMapPow ϖ c (OE E)) hβ r s hs ?_
  rw [eq_top_iff]
  rintro y -
  have hsingle : ∀ k, (Pi.single k 1 : Fin r → OE E ⧸ spanAlgebraMapPow ϖ c (OE E)) ∈
      Submodule.span (OE E ⧸ spanAlgebraMapPow ϖ c (OE E)) (Set.range fun a i => s i a) := by
    intro k
    have h1 : (Pi.single k 1 : Fin r → OE E ⧸ spanAlgebraMapPow ϖ c (OE E)) =
        ∑ j, mk (L' k j) • fun i => s i (Q.g (Q.S.Y j)) := by
      funext i
      have h2 := congrFun (congrFun hL k) i
      have h3 := congrArg mk h2
      simp only [Matrix.mul_apply, map_sum, map_mul] at h3
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hY]
      rw [h3, Matrix.one_apply, Pi.single_apply]
      by_cases h : i = k
      · subst h; simp
      · have h' : k ≠ i := fun e => h e.symm
        simp [h, h']
    rw [h1]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have h1 : y = ∑ k, y k • (Pi.single k 1 : Fin r → OE E ⧸ spanAlgebraMapPow ϖ c (OE E)) := by
    funext a
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h1]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hsingle k)

end FramedDeformation.JacobianRankBound
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation.UltralimitQuotients FramedDeformation.JacobianKernelSplitting FramedDeformation.JacobianRankBound

noncomputable section
namespace FramedDeformation.ChartLiftExistence
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem ex_lift {ϖ : OE E} {c N : ℕ} {A : CompleteNoetherianLocalAlgebra E} (a : OPt A) (hcN : c ≤ N) :
    ∃ φ : (A.R ⧸ spanAlgebraMapPow ϖ N A.R) →ₐ[OE E] (OE E ⧸ spanAlgebraMapPow ϖ c (OE E)),
      ∀ y, φ (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (a y) := by
  have haw : a (algebraMap (OE E) A.R ϖ) = ϖ := a.commutes ϖ
  refine ⟨Ideal.Quotient.liftₐ (spanAlgebraMapPow ϖ N A.R) ((Ideal.Quotient.mkₐ (OE E) (spanAlgebraMapPow ϖ c (OE E))).comp a)
    (fun y hy => ?_), fun y => rfl⟩
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 hy
  apply Ideal.Quotient.eq_zero_iff_mem.2
  change a (algebraMap (OE E) A.R ϖ ^ N * t) ∈ spanAlgebraMapPow ϖ c (OE E)
  rw [map_mul, map_pow, haw]
  exact Ideal.mem_span_singleton.2 (Dvd.dvd.mul_right (pow_dvd_pow _ hcN) _)

theorem existsChart_of_split_proj_idem (hS : Split) (hP : Proj) (hI : Idem) : ExistsChart := by
  intro l _ E ϖ b N G R₀ R A f Q Λ _ _ _ x j fd hU hN hdom hl hq
  classical
  let w := algebraMap (OE E) A.R ϖ
  have hw : w ∈ maximalIdeal A.R := A.lam ϖ hU.1
  have hw0 : w ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := hU.2 (l : OE E) norm_natCast_coefficientRing_lt_one
    apply hl
    have h1 := congrArg (algebraMap (OE E) A.R) hc
    rw [map_natCast, map_mul] at h1
    rw [h1]
    change w * _ = 0
    rw [h, zero_mul]
  have hn : ¬IsUnit ϖ := fun h => (mem_maximalIdeal _).1 hw (h.map (algebraMap (OE E) A.R))
  have h0 : ϖ ≠ 0 := by
    rintro rfl
    exact hw0 (map_zero _)
  let π := Ideal.Quotient.mk (spanAlgebraMapPow ϖ N A.R)
  have hYe : ∀ i, ∃ y, π y = j (x (Q.g (Q.S.Y i))) := fun i => Ideal.Quotient.mk_surjective _
  choose Yu hYu using hYe
  have hJe : ∀ k i, ∃ y, π y = j (x (Q.g (Q.S.D i (Q.F k)))) :=
    fun _ _ => Ideal.Quotient.mk_surjective _
  choose Jf hJf using hJe
  let Jm : Matrix (Fin Q.r) (Fin Q.n) A.R := Matrix.of Jf
  obtain ⟨s, hs⟩ := hP l E G R₀ R f Q Λ x (algebraMap _ Λ ϖ ^ b) fd hq
  let Jac : Matrix (Fin Q.r) (Fin Q.n) Λ := Matrix.of fun k i => x (Q.g (Q.S.D i (Q.F k)))
  have hse : ∀ i k, ∃ y, π y = j (s i k) := fun _ _ => Ideal.Quotient.mk_surjective _
  choose sf hsf using hse
  let sg : Matrix (Fin Q.n) (Fin Q.r) A.R := Matrix.of sf
  have hs' : (algebraMap _ Λ ϖ ^ b) • Jac = Jac * (s * Jac) := by
    have h1 : Jac * ((algebraMap _ Λ ϖ ^ b) • (1 : Matrix (Fin Q.n) (Fin Q.n) Λ) - s * Jac) = 0 := hs
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_eq_zero] at h1
    exact h1
  have e1 : Jm.map π = Jac.map j := Matrix.ext fun k i => hJf k i
  have e2 : sg.map π = s.map j := Matrix.ext fun i k => hsf i k
  have hπw : π w = j (algebraMap _ Λ ϖ) := by
    rw [AlgHom.commutes]
    rfl
  obtain ⟨p, hp⟩ : ∃ p : Matrix (Fin Q.n) (Fin Q.n) A.R, p = w ^ b • 1 - sg * Jm := ⟨_, rfl⟩
  have hJp0 : Jm * p = w ^ b • Jm - Jm * (sg * Jm) := by
    rw [hp, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  have hJp : ∀ k i, (Jm * p) k i ∈ spanAlgebraMapPow ϖ N A.R := by
    intro k i
    apply Ideal.Quotient.eq_zero_iff_mem.1
    change π ((Jm * p) k i) = 0
    have h1 : (Jm * (sg * Jm)).map π = (Jac * (s * Jac)).map j := by
      simp only [Matrix.map_mul, e1, e2]
    have h2 : π ((Jm * (sg * Jm)) k i) = j ((Jac * (s * Jac)) k i) := congrFun (congrFun h1 k) i
    have h3 := congrFun (congrFun hs' k) i
    rw [hJp0, Matrix.sub_apply, Matrix.smul_apply, map_sub, h2, ← h3]
    simp only [smul_eq_mul, map_mul, map_pow, Matrix.smul_apply, hπw]
    rw [show π (Jm k i) = j (Jac k i) from hJf k i, sub_self]
  have hpp : ∀ a c, w ^ (2 * b + (N - 2 * b)) ∣ (p * p - w ^ b • p) a c := by
    intro a c
    have h1 : p * p - w ^ b • p = -(sg * (Jm * p)) := by
      have h2 : p * p = (w ^ b • 1 - sg * Jm) * p := by rw [← hp]
      rw [h2, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
        sub_sub_cancel_left]
    rw [h1, Matrix.neg_apply, dvd_neg, Matrix.mul_apply,
      show 2 * b + (N - 2 * b) = N by omega]
    exact Finset.dvd_sum fun t _ => Dvd.dvd.mul_left (Ideal.mem_span_singleton.1 (hJp t c)) _
  obtain ⟨P, hP1, hPp⟩ := hI l E A w Q.n b (N - 2 * b) p hdom hw hw0 (by omega) hpp
  refine ⟨⟨Yu, Jm, sg, P, hYu, hJf, hP1, ?_, ?_⟩⟩
  · intro a c
    have h1 : sg * Jm + P - w ^ b • (1 : Matrix (Fin Q.n) (Fin Q.n) A.R) = P - p := by
      rw [hp]
      abel
    change (sg * Jm + P - w ^ b • (1 : Matrix (Fin Q.n) (Fin Q.n) A.R)) a c ∈ spanAlgebraMapPow ϖ (2 * b + 1) A.R
    rw [h1]
    exact Ideal.mem_span_singleton.2 ((pow_dvd_pow _ (by omega)).trans (hPp a c))
  · intro a
    have haw : a w = ϖ := a.commutes ϖ
    have hP0 : P.map a * P.map a = (ϖ ^ b) • P.map a := by
      rw [← Matrix.map_mul, hP1]
      refine Matrix.ext fun u v => ?_
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, haw]
    obtain ⟨r, V, L, L', h1, h2, h3⟩ := hS l E Q.n (P.map a) (ϖ ^ b) fd (pow_ne_zero _ h0) hP0
    refine ⟨r, ?_, V, L, h1⟩
    obtain ⟨c, hc⟩ : ∃ c, c = N - 3 * b := ⟨_, rfl⟩
    obtain ⟨φ, hφ⟩ := ex_lift (ϖ := ϖ) (c := c) (N := N) a (by omega)
    have hJP : ∀ k i, w ^ (N - 2 * b) ∣ (Jm * P) k i := by
      intro k i
      have h4 : Jm * P = Jm * p + Jm * (P - p) := by
        rw [← Matrix.mul_add, add_sub_cancel]
      rw [h4, Matrix.add_apply]
      refine dvd_add ((pow_dvd_pow _ (by omega)).trans (Ideal.mem_span_singleton.1 (hJp k i))) ?_
      rw [Matrix.mul_apply]
      exact Finset.dvd_sum fun t _ => Dvd.dvd.mul_left (hPp t i) _
    have hϖ : ∀ k i, ϖ ^ (N - 2 * b) ∣ ((Jm * P).map a) k i := by
      intro k i
      have h4 := map_dvd a (hJP k i)
      rwa [map_pow, haw] at h4
    have h4 : (ϖ ^ b) • (Jm.map a * V) = ((Jm * P).map a) * V := by
      rw [Matrix.map_mul, Matrix.mul_assoc, h2, Matrix.mul_smul]
    have hdv : ∀ k i, ϖ ^ c ∣ (Jm.map a * V) k i := by
      intro k i
      have h5 : ϖ ^ (b + c) ∣ ϖ ^ b * (Jm.map a * V) k i := by
        have h6 := congrFun (congrFun h4 k) i
        rw [Matrix.smul_apply, smul_eq_mul] at h6
        rw [h6, Matrix.mul_apply, show b + c = N - 2 * b by omega]
        exact Finset.dvd_sum fun t _ => Dvd.dvd.mul_right (hϖ k t) _
      rw [pow_add] at h5
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ h0)).1 h5
    refine rank_core fd hn h0 (by omega : 2 * b < c) Q x (φ.comp j) hq V L' h3 ?_
    intro k i
    have h5 : ∑ t, (φ.comp j) (x (Q.g (Q.S.D t (Q.F k)))) * Ideal.Quotient.mk _ (V t i) =
        Ideal.Quotient.mk (spanAlgebraMapPow ϖ c (OE E)) ((Jm.map a * V) k i) := by
      rw [Matrix.mul_apply, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul]
      congr 1
      change φ (j (x (Q.g (Q.S.D t (Q.F k))))) = _
      rw [← hJf k t]
      exact hφ _
    rw [h5]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (hdv k i))

end FramedDeformation.ChartLiftExistence
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.UltralimitQuotients

theorem split_holds : Split := by
  intro l _ E n p β fd _ h
  exact FramedDeformation.JacobianKernelSplitting.split_core fd p β h

theorem proj_holds (hD : DerivationsAlongPoint) : Proj := by
  intro l _ E G R₀ R f Q Λ _ _ _ x β fd hq
  exact FramedDeformation.JacobianKernelSplitting.proj_core hD Q x β fd hq

theorem existsChart_holds (hS : Split) (hP : Proj) (hI : Idem) : ExistsChart :=
  FramedDeformation.ChartLiftExistence.existsChart_of_split_proj_idem hS hP hI

end FramedDeformation.UltralimitQuotients

end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.LinearizationProof
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem alg_id {R : Type} [CommRing R] {m : ℕ} (w : R) (b : ℕ) (S P T : Matrix (Fin m) (Fin m) R)
    (h : S + P - w ^ b • (1 : Matrix (Fin m) (Fin m) R) = w ^ (2 * b + 1) • T) :
    (w ^ b • (1 : Matrix (Fin m) (Fin m) R) - P) * (S + P) =
      w ^ (2 * b) • (1 + w • ((w ^ b • (1 : Matrix (Fin m) (Fin m) R) - P) * T)) - w ^ b • P := by
  have h1 : S + P = w ^ b • (1 : Matrix (Fin m) (Fin m) R) + w ^ (2 * b + 1) • T := by
    rw [← h]; abel
  rw [h1, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
  generalize (w ^ b • (1 : Matrix (Fin m) (Fin m) R) - P) * T = Z
  rw [two_mul, pow_succ, pow_add]
  module

theorem det_unit {R : Type} [CommRing R] [IsLocalRing R] {m : ℕ} (o : R) (ho : o ∈ maximalIdeal R)
    (T : Matrix (Fin m) (Fin m) R) : IsUnit (1 + o • T).det := by
  by_contra hn
  have h0 : (1 + o • T).det ∈ maximalIdeal R := hn
  have h1 : Ideal.Quotient.mk (maximalIdeal R) (1 + o • T).det = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 h0
  have h2 : ((Ideal.Quotient.mk (maximalIdeal R)).mapMatrix (1 + o • T)) = 1 := by
    ext i j
    have h3 : Ideal.Quotient.mk (maximalIdeal R) o = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ho
    simp [Matrix.one_apply, h3, apply_ite (Ideal.Quotient.mk (maximalIdeal R))]
  rw [RingHom.map_det, h2, Matrix.det_one] at h1
  exact one_ne_zero h1

theorem exists_eq_mul_of_mem_spanAlgebraMapPow {A : Type} [CommRing A] [Algebra (OE E) A] {ϖ : OE E} {c : ℕ} {x : A}
    (h : x ∈ spanAlgebraMapPow ϖ c A) : ∃ y, x = algebraMap (OE E) A ϖ ^ c * y :=
  Ideal.mem_span_singleton'.1 h |>.imp fun y hy => by rw [← hy, mul_comm]

theorem lin_holds : FramedDeformation.UltralimitQuotients.Lin := by
  intro l _ E ϖ b N G R₀ R A f Q xb K ψ a hϖ hN
  choose T1 hT1 using fun i j => exists_eq_mul_of_mem_spanAlgebraMapPow (K.app i j)
  choose T2 hT2 using fun k j => exists_eq_mul_of_mem_spanAlgebraMapPow (hN (Q.S.D j (Q.F k)) (K.Jm k j) (K.hJ k j))
  set σ := K.sg.map a
  set Pm := K.Pj.map a
  set Jc : Matrix (Fin Q.r) (Fin Q.n) (OE E) := Matrix.of fun k j => ψ (Q.S.D j (Q.F k))
  have e1 : Jc = K.Jm.map a + ϖ ^ (2 * b + 1) • Matrix.of T2 := by
    ext k j
    have := hT2 k j
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at this
    simp only [Jc, Matrix.of_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, ← this]
    ring_nf
  have e2 : σ * K.Jm.map a + Pm - ϖ ^ b • (1 : Matrix (Fin Q.n) (Fin Q.n) (OE E)) =
      ϖ ^ (2 * b + 1) • (Matrix.of T1).map a := by
    ext i j
    have h := congrArg a (hT1 i j)
    simp only [map_mul, map_pow, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h
    have h' : a ((K.sg * K.Jm + K.Pj - (algebraMap _ A.R ϖ ^ b) •
        (1 : Matrix (Fin Q.n) (Fin Q.n) A.R)) i j) =
        (σ * K.Jm.map a + Pm - ϖ ^ b • (1 : Matrix (Fin Q.n) (Fin Q.n) (OE E))) i j := by
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, map_sub,
        map_add, map_sum, map_mul, Matrix.map_apply, σ, Pm, smul_eq_mul, map_pow, AlgHom.commutes,
        Algebra.algebraMap_self, RingHom.id_apply, Matrix.one_apply]
      congr 1
      split_ifs <;> simp
    rw [← h', h]
    simp [Matrix.smul_apply]
  have e3 : σ * Jc + Pm - ϖ ^ b • (1 : Matrix (Fin Q.n) (Fin Q.n) (OE E)) =
      ϖ ^ (2 * b + 1) • ((Matrix.of T1).map a + σ * Matrix.of T2) := by
    rw [e1, Matrix.mul_add, Matrix.mul_smul, smul_add, ← e2]
    abel
  have hm : ϖ ∈ maximalIdeal (OE E) := mem_lam.2 hϖ.1
  refine ⟨(1 + ϖ • ((ϖ ^ b • (1 : Matrix (Fin Q.n) (Fin Q.n) (OE E)) - Pm) *
    ((Matrix.of T1).map a + σ * Matrix.of T2))), _, Matrix.nonsing_inv_mul _ (det_unit _ hm _), ?_⟩
  exact alg_id ϖ b _ Pm _ e3

end FramedDeformation.LinearizationProof
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.RigidityInduction
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem lin_apply {C : Type} [CommRing C] [Algebra (OE E) C] {m r : ℕ} (ϖ : OE E) (b : ℕ)
    (U : Matrix (Fin m) (Fin m) (OE E)) (Pm : Matrix (Fin m) (Fin m) (OE E))
    (σ : Matrix (Fin m) (Fin r) (OE E)) (J : Matrix (Fin r) (Fin m) (OE E))
    (h : (ϖ ^ b • (1 : Matrix (Fin m) (Fin m) (OE E)) - Pm) * (σ * J + Pm) = ϖ ^ (2 * b) • U - ϖ ^ b • Pm)
    (z : Fin m → C) (hz : Pm.map (algebraMap (OE E) C) *ᵥ z = 0) :
    ((algebraMap (OE E) C ϖ ^ b • (1 : Matrix (Fin m) (Fin m) C) - Pm.map (algebraMap (OE E) C)) *
      (σ.map (algebraMap (OE E) C) * J.map (algebraMap (OE E) C) + Pm.map (algebraMap (OE E) C))) *ᵥ z =
      algebraMap (OE E) C ϖ ^ (2 * b) • (U.map (algebraMap (OE E) C) *ᵥ z) := by
  have h1 := congrArg (fun M => M.map (algebraMap (OE E) C)) h
  have s1 : ∀ (c : OE E) (M : Matrix (Fin m) (Fin m) (OE E)), (c • M).map (algebraMap (OE E) C) =
      algebraMap (OE E) C c • M.map (algebraMap (OE E) C) := fun c M => by
    ext i j; simp [Matrix.smul_apply]
  have s2 : ∀ M M' : Matrix (Fin m) (Fin m) (OE E), (M + M').map (algebraMap (OE E) C) =
      M.map (algebraMap (OE E) C) + M'.map (algebraMap (OE E) C) := fun M M' => by
    ext i j; simp
  have s3 : ∀ M M' : Matrix (Fin m) (Fin m) (OE E), (M - M').map (algebraMap (OE E) C) =
      M.map (algebraMap (OE E) C) - M'.map (algebraMap (OE E) C) := fun M M' => by
    ext i j; simp
  have s4 : (1 : Matrix (Fin m) (Fin m) (OE E)).map (algebraMap (OE E) C) = 1 := by
    ext i j; simp [Matrix.one_apply, apply_ite (algebraMap (OE E) C)]
  simp only [Matrix.map_mul, s1, s2, s3, s4, map_pow] at h1
  rw [h1, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hz, smul_zero, sub_zero]

theorem mv_mem {C : Type} [CommRing C] {m r : ℕ} (J : Ideal C) (M : Matrix (Fin m) (Fin r) C)
    (v : Fin r → C) (hv : ∀ i, v i ∈ J) (i : Fin m) : (M *ᵥ v) i ∈ J :=
  show ∑ j, M i j * v j ∈ J from J.sum_mem fun j _ => J.mul_mem_left _ (hv j)

theorem mv_mem2 {C : Type} [CommRing C] {m r : ℕ} (n I J : Ideal C) (hJ : n * I ≤ J)
    (M : Matrix (Fin m) (Fin r) C) (v : Fin r → C) (hM : ∀ i j, M i j ∈ n) (hv : ∀ i, v i ∈ I)
    (i : Fin m) : (M *ᵥ v) i ∈ J :=
  show ∑ j, M i j * v j ∈ J from J.sum_mem fun j _ => hJ (Ideal.mul_mem_mul (hM i j) (hv j))

theorem step {C : Type} [CommRing C] {m r : ℕ} (n I J : Ideal C) (hJ : n * I ≤ J) (hJI : J ≤ I)
    (Pe P0 : Matrix (Fin m) (Fin m) C) (Se S0 : Matrix (Fin m) (Fin r) C)
    (J0 : Matrix (Fin r) (Fin m) C) (hP : ∀ i j, Pe i j - P0 i j ∈ n)
    (hS : ∀ i j, Se i j - S0 i j ∈ n) (f : Fin r → C) (z : Fin m → C) (β : C)
    (hz : ∀ i, z i ∈ I) (hf : ∀ k, f k + (J0 *ᵥ z) k ∈ J)
    (hv : Pe *ᵥ (Se *ᵥ f) = β • (Se *ᵥ f)) (h0 : P0 *ᵥ z = 0) (i : Fin m) :
    (((β • (1 : Matrix (Fin m) (Fin m) C) - P0) * (S0 * J0 + P0)) *ᵥ z) i ∈ J := by
  set t := J0 *ᵥ z with ht
  have ht' : ∀ k, t k ∈ I := mv_mem I J0 z hz
  have hf' : ∀ k, f k ∈ I := fun k => by
    have := I.sub_mem (hJI (hf k)) (ht' k)
    simpa using this
  set v := Se *ᵥ f with hvd
  have hvI : ∀ i, v i ∈ I := mv_mem I Se f hf'
  have h1 : ∀ i, (v + S0 *ᵥ t) i ∈ J := fun i => by
    have e : v + S0 *ᵥ t = Se *ᵥ (f + t) - (Se - S0) *ᵥ t := by
      rw [Matrix.mulVec_add, Matrix.sub_mulVec, ← hvd]; abel
    rw [e]
    exact J.sub_mem (mv_mem J Se _ hf i) (mv_mem2 n I J hJ _ _ (fun i j => hS i j) ht' i)
  have h2 : ∀ i, ((β • (1 : Matrix (Fin m) (Fin m) C) - P0) *ᵥ v) i ∈ J := fun i => by
    have e : (β • (1 : Matrix (Fin m) (Fin m) C) - P0) *ᵥ v = (Pe - P0) *ᵥ v := by
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, hv, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [e]
    exact mv_mem2 n I J hJ _ _ (fun i j => hP i j) hvI i
  have e : ((β • (1 : Matrix (Fin m) (Fin m) C) - P0) * (S0 * J0 + P0)) *ᵥ z =
      (β • (1 : Matrix (Fin m) (Fin m) C) - P0) *ᵥ (v + S0 *ᵥ t) -
        (β • (1 : Matrix (Fin m) (Fin m) C) - P0) *ᵥ v := by
    rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec, h0, add_zero, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]
    abel
  rw [e]
  exact J.sub_mem (mv_mem J _ _ h1 i) (h2 i)

theorem rigid_holds (hL : FramedDeformation.UltralimitQuotients.Lin) (hT : FramedDeformation.UltralimitQuotients.TaylorFirstOrderNilpotent) : FramedDeformation.UltralimitQuotients.Rigid := by
  intro l _ E ϖ b N G R₀ R A f Q xb K C _ _ π ξ a ψ ψ' e X fd hϖ hl hnil hN hψ hψ' he hι hX hPX hF hP
  obtain ⟨U, U', hU, hLin⟩ := hL l E ϖ b N G R₀ R A f Q xb K ξ a hϖ hN
  have hmem : ∀ (c : C) (o : OE E), π c = (o : Ql l) → c - algebraMap (OE E) C o ∈ RingHom.ker π :=
    fun c o h => by
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, h]
      exact sub_self _
  have hpsi : ∀ p, ψ p - algebraMap (OE E) C (ξ p) ∈ RingHom.ker π := fun p =>
    hmem _ _ (DFunLike.congr_fun hψ p)
  have he' : ∀ x, e x - algebraMap (OE E) C (a x) ∈ RingHom.ker π := fun x =>
    hmem _ _ (DFunLike.congr_fun he x)
  have hz1 : ∀ j, ψ' (Q.S.Y j) - ψ (Q.S.Y j) ∈ RingHom.ker π := fun j => by
    rw [RingHom.mem_ker, map_sub]
    exact sub_eq_zero.2 ((DFunLike.congr_fun hψ' _).trans (DFunLike.congr_fun hψ _).symm)
  have hw : IsUnit (algebraMap (OE E) C ϖ) := by
    obtain ⟨c, hc⟩ := hϖ.2 (l : OE E) norm_natCast_coefficientRing_lt_one
    have h1 : (l : C) = algebraMap (OE E) C ϖ * algebraMap (OE E) C c := by
      rw [← map_mul, ← hc, map_natCast]
    rw [h1] at hl
    exact isUnit_of_mul_isUnit_left hl
  have hid : K.Pj.map e * K.Pj.map e = (algebraMap (OE E) C ϖ ^ b) • K.Pj.map e := by
    ext i j
    have h := congrArg e (congrFun (congrFun K.idem i) j)
    simpa [Matrix.mul_apply, Matrix.smul_apply, map_sum] using h
  have hv : K.Pj.map e *ᵥ (K.sg.map e *ᵥ fun k => ψ (Q.F k)) =
      (algebraMap (OE E) C ϖ ^ b) • (K.sg.map e *ᵥ fun k => ψ (Q.F k)) := by
    have h1 : (K.sg.map e *ᵥ fun k => ψ (Q.F k)) =
        X - K.Pj.map e *ᵥ fun j => ψ (Q.S.Y j) - e (K.Yu j) := eq_sub_of_add_eq hX
    rw [h1, Matrix.mulVec_sub, hPX, Matrix.mulVec_mulVec, hid, Matrix.smul_mulVec, smul_sub]
  have key : ∀ m, 1 ≤ m → (∀ j, ψ' (Q.S.Y j) - ψ (Q.S.Y j) ∈ RingHom.ker π ^ m) →
      ∀ j, ψ' (Q.S.Y j) - ψ (Q.S.Y j) ∈ RingHom.ker π ^ (m + 1) := by
    intro m hm hz
    have hJ : RingHom.ker π * RingHom.ker π ^ m ≤ RingHom.ker π ^ (m + 1) := by rw [pow_succ']
    have hJI : RingHom.ker π ^ (m + 1) ≤ RingHom.ker π ^ m := Ideal.pow_le_pow_right (Nat.le_succ m)
    have tay := hT l E R₀ Q.n Q.S C π ξ ψ ψ' (RingHom.ker π ^ m) fd hnil hψ hψ' hι hz
    have hf : ∀ k, ψ (Q.F k) + ((Matrix.of fun k j => ξ (Q.S.D j (Q.F k)) :
        Matrix (Fin Q.r) (Fin Q.n) (OE E)).map (algebraMap (OE E) C) *ᵥ
          fun j => ψ' (Q.S.Y j) - ψ (Q.S.Y j)) k ∈ RingHom.ker π ^ (m + 1) := by
      intro k
      have t2 := (tay (Q.F k)).2
      rw [hF k, ← pow_mul] at t2
      have t3 := Ideal.pow_le_pow_right (show m + 1 ≤ m * 2 by omega) t2
      have t4 : ∑ j, (ψ (Q.S.D j (Q.F k)) - algebraMap (OE E) C (ξ (Q.S.D j (Q.F k)))) *
          (ψ' (Q.S.Y j) - ψ (Q.S.Y j)) ∈ RingHom.ker π ^ (m + 1) :=
        Ideal.sum_mem _ fun j _ => hJ (Ideal.mul_mem_mul (hpsi _) (hz j))
      have e1 := (Ideal.neg_mem_iff _).2 t3
      have e2 := Ideal.sub_mem _ e1 t4
      convert e2 using 1
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, sub_mul,
        Finset.sum_sub_distrib]
      ring
    have hP' : ∀ i j, (K.Pj.map e) i j - ((K.Pj.map a).map (algebraMap (OE E) C)) i j ∈
        RingHom.ker π := fun i j => he' _
    have hS' : ∀ i j, (K.sg.map e) i j - ((K.sg.map a).map (algebraMap (OE E) C)) i j ∈
        RingHom.ker π := fun i j => he' _
    have st := step (RingHom.ker π) (RingHom.ker π ^ m) (RingHom.ker π ^ (m + 1)) hJ hJI _ _ _ _ _
      hP' hS' (fun k => ψ (Q.F k)) (fun j => ψ' (Q.S.Y j) - ψ (Q.S.Y j)) _ hz hf hv hP
    rw [lin_apply ϖ b U (K.Pj.map a) (K.sg.map a) _ hLin _ hP] at st
    have hy : ∀ i, (U.map (algebraMap (OE E) C) *ᵥ fun j => ψ' (Q.S.Y j) - ψ (Q.S.Y j)) i ∈
        RingHom.ker π ^ (m + 1) := fun i => by
      obtain ⟨u, hu⟩ := hw.pow (2 * b)
      have h1 := Ideal.mul_mem_left _ (↑u⁻¹ : C) (st i)
      rw [Pi.smul_apply, smul_eq_mul, ← hu, Units.inv_mul_cancel_left] at h1
      exact h1
    have hz' : (fun j => ψ' (Q.S.Y j) - ψ (Q.S.Y j)) = U'.map (algebraMap (OE E) C) *ᵥ
        (U.map (algebraMap (OE E) C) *ᵥ fun j => ψ' (Q.S.Y j) - ψ (Q.S.Y j)) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hU, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.one_mulVec]
    intro j
    have := mv_mem _ (U'.map (algebraMap (OE E) C)) _ hy j
    rw [← hz'] at this
    exact this
  have all : ∀ m, ∀ j, ψ' (Q.S.Y j) - ψ (Q.S.Y j) ∈ RingHom.ker π ^ (m + 1) := by
    intro m
    induction m with
    | zero => simpa using hz1
    | succ m ih => exact key _ (by omega) ih
  obtain ⟨k, hk⟩ := hnil
  have z0 : ∀ j, ψ' (Q.S.Y j) - ψ (Q.S.Y j) ∈ (⊥ : Ideal C) := fun j => by
    have h := Ideal.pow_le_pow_right (Nat.le_succ k) (all k j)
    rw [hk] at h
    exact h
  refine AlgHom.ext fun p => ?_
  have h := (hT l E R₀ Q.n Q.S C π ξ ψ ψ' ⊥ fd ⟨k, hk⟩ hψ hψ' hι z0 p).1
  exact (sub_eq_zero.1 ((Ideal.mem_bot).1 h)).symm

end FramedDeformation.RigidityInduction
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.RelativeTangentProof

theorem relativeTangent_holds (hL : FramedDeformation.UltralimitQuotients.Lin) (hD : FramedDeformation.UltralimitQuotients.DerivationsAlongPoint) : FramedDeformation.UltralimitQuotients.RelTan := by
  intro l _ E ϖ b N G R₀ R A f Q xb K 𝔞 ξ a fd hϖ hN δ hδ hf hP
  obtain ⟨U, U', hU, hLin⟩ := hL l E ϖ b N G R₀ R A f Q xb K (ξ.comp Q.g) a hϖ hN
  have hw : algebraMap (OE E) (Ql l) ϖ ≠ 0 := fun h0 => by
    obtain ⟨c, hc⟩ := hϖ.2 (l : OE E) norm_natCast_coefficientRing_lt_one
    have h1 : (l : Ql l) = algebraMap (OE E) (Ql l) ϖ * algebraMap (OE E) (Ql l) c := by
      rw [← map_mul, ← hc, map_natCast]
    rw [h0, zero_mul] at h1
    exact l_ne h1
  have hd : (fun p => δ (Q.g p)) ∈ DerivationsAlong (Q.S.ι : R₀.R →+* Q.S.P.R)
      ((OPt.pt ξ).comp Q.g : Q.S.P.R →ₐ[OE E] Ql l).toRingHom (Ql l) := by
    refine ⟨fun p p' => by simp, fun p p' => ?_, fun r => ?_⟩
    · simpa [map_mul] using hδ.1 (Q.g p) (Q.g p')
    · have h1 : Q.g (Q.S.ι r) = f r := DFunLike.congr_fun Q.comp r
      simpa [h1] using hf r
  have hfor := hD l E R₀ Q.n Q.S (Ql l) ((OPt.pt ξ).comp Q.g) (Ql l) fd
    (Or.inr ⟨ξ.comp Q.g, rfl⟩) _ hd
  have hJ : (Matrix.of fun k j => (ξ.comp Q.g) (Q.S.D j (Q.F k)) :
      Matrix (Fin Q.r) (Fin Q.n) (OE E)).map (algebraMap (OE E) (Ql l)) *ᵥ
        (fun j => δ (Q.g (Q.S.Y j))) = 0 := by
    ext k
    have h1 : Q.g (Q.F k) = 0 := by
      have : Q.F k ∈ RingHom.ker Q.g := by
        rw [Q.ker]; exact Ideal.subset_span ⟨k, rfl⟩
      exact this
    have h2 := hfor (Q.F k)
    simp only [h1, map_zero] at h2
    exact (Finset.sum_congr rfl fun j _ => rfl).trans h2.symm
  have h3 := FramedDeformation.RigidityInduction.lin_apply (C := Ql l) ϖ b U (K.Pj.map a) (K.sg.map a) _ hLin _ hP
  rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hJ, hP, Matrix.mulVec_zero,
    add_zero, Matrix.mulVec_zero] at h3
  have h4 : U.map (algebraMap (OE E) (Ql l)) *ᵥ (fun j => δ (Q.g (Q.S.Y j))) = 0 :=
    (smul_eq_zero.1 h3.symm).resolve_left (pow_ne_zero _ hw)
  have hz : (fun j => δ (Q.g (Q.S.Y j))) = 0 := by
    have h5 : (fun j => δ (Q.g (Q.S.Y j))) = U'.map (algebraMap (OE E) (Ql l)) *ᵥ
        (U.map (algebraMap (OE E) (Ql l)) *ᵥ fun j => δ (Q.g (Q.S.Y j))) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hU, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.one_mulVec]
    rw [h5, h4, Matrix.mulVec_zero]
  refine LinearMap.ext fun r => ?_
  obtain ⟨p, rfl⟩ := Q.surj r
  have h6 := hfor p
  have h7 : ∀ j, δ (Q.g (Q.S.Y j)) = 0 := fun j => congrFun hz j
  simpa [h7] using h6

end FramedDeformation.RelativeTangentProof
end
end
section

theorem FramedDeformation.UltralimitQuotients.lin_holds : FramedDeformation.UltralimitQuotients.Lin := FramedDeformation.LinearizationProof.lin_holds
theorem FramedDeformation.UltralimitQuotients.rigid_holds (hL : FramedDeformation.UltralimitQuotients.Lin) (hT : FramedDeformation.UltralimitQuotients.TaylorFirstOrderNilpotent) : FramedDeformation.UltralimitQuotients.Rigid :=
  FramedDeformation.RigidityInduction.rigid_holds hL hT
theorem FramedDeformation.UltralimitQuotients.relTan_holds (hL : FramedDeformation.UltralimitQuotients.Lin) (hD : FramedDeformation.UltralimitQuotients.DerivationsAlongPoint) : FramedDeformation.UltralimitQuotients.RelTan :=
  FramedDeformation.RelativeTangentProof.relativeTangent_holds hL hD

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.JetExistence
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem exists_jet (B : CompleteNoetherianLocalAlgebra E) (b₀ : OPt B) (z : B.R) (hd : IsDomain B.R) (hz : z ≠ 0) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra (OE E) C)
    (π : C →ₐ[OE E] Ql l) (τ : B.R →ₐ[OE E] C), IsUnit (l : C) ∧ IsNilpotent (RingHom.ker π) ∧
    π.comp τ = b₀.pt ∧ τ z ≠ 0 := by
  classical
  let y : B.R →+* Ql l := (b₀.pt : B.R →+* Ql l)
  let P : Ideal B.R := RingHom.ker y
  have hP : P.IsPrime := RingHom.ker_isPrime y
  let L := Localization.AtPrime P
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing P.primeCompl L inferInstance
  let m : Ideal L := maximalIdeal L
  have hu : ∀ s : P.primeCompl, IsUnit (y s) := fun s =>
    isUnit_iff_ne_zero.2 fun h => s.2 (RingHom.mem_ker.2 h)
  let πL : L →+* Ql l := IsLocalization.lift (M := P.primeCompl) (g := y) hu
  have hπL : ∀ a, πL (algebraMap B.R L a) = y a := fun a => IsLocalization.lift_eq hu a
  let πA : L →ₐ[OE E] Ql l := { πL with
    commutes' := fun o => by
      have h1 : algebraMap (OE E) L o = algebraMap B.R L (algebraMap (OE E) B.R o) :=
        IsScalarTower.algebraMap_apply _ _ _ o
      have h2 : y (algebraMap (OE E) B.R o) = algebraMap (OE E) (Ql l) o := b₀.pt.commutes o
      change πL (algebraMap (OE E) L o) = _
      rw [h1, hπL, h2] }
  let τL : B.R →ₐ[OE E] L := IsScalarTower.toAlgHom (OE E) B.R L
  have hinj : Function.Injective (algebraMap B.R L) :=
    IsLocalization.injective L P.primeCompl_le_nonZeroDivisors
  have hz' : algebraMap B.R L z ≠ 0 := fun h => hz (hinj (by rw [h, map_zero]))
  have hk : ∃ k, algebraMap B.R L z ∉ m ^ (k + 1) := by
    by_contra hc
    push Not at hc
    have hb : algebraMap B.R L z ∈ ⨅ i : ℕ, m ^ i := by
      refine (Submodule.mem_iInf _).2 fun i => ?_
      cases i with
      | zero => simp
      | succ k => exact hc k
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing m (Ideal.IsPrime.ne_top inferInstance)] at hb
    exact hz' hb
  obtain ⟨k, hk⟩ := hk
  have hker : RingHom.ker πL ≤ m := le_maximalIdeal (RingHom.ker_ne_top πL)
  have hmk : ∀ a ∈ m, πL a = 0 := by
    intro a ha
    obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.mk'_surjective P.primeCompl a
    replace hxs : IsLocalization.mk' L x s = a := hxs
    subst hxs
    have hsp : IsLocalization.mk' L x s * algebraMap B.R L s = algebraMap B.R L x :=
      IsLocalization.mk'_spec L x s
    have hx : algebraMap B.R L x ∈ m := hsp ▸ Ideal.mul_mem_right _ _ ha
    have hxP : x ∈ P := (IsLocalization.AtPrime.to_map_mem_maximal_iff L P x).1 hx
    have h0 : πL (IsLocalization.mk' L x s) * y s = 0 := by
      rw [← hπL, ← map_mul, hsp, hπL]
      exact RingHom.mem_ker.1 hxP
    exact (mul_eq_zero.1 h0).resolve_right (hu s).ne_zero
  let I : Ideal L := m ^ (k + 1)
  have hI : ∀ a ∈ I, πA a = 0 := fun a ha => hmk a (Ideal.pow_le_self (Nat.succ_ne_zero k) ha)
  let π : (L ⧸ I) →ₐ[OE E] Ql l := Ideal.Quotient.liftₐ I πA hI
  have hπ : ∀ a, π (Ideal.Quotient.mk I a) = πL a := fun a => rfl
  let τ : B.R →ₐ[OE E] L ⧸ I := (Ideal.Quotient.mkₐ (OE E) I).comp τL
  have hτ : ∀ a, τ a = Ideal.Quotient.mk I (algebraMap B.R L a) := fun a => rfl
  refine ⟨L ⧸ I, inferInstance, inferInstance, π, τ, ?_, ?_, ?_, ?_⟩
  · have hl : ((l : ℕ) : B.R) ∈ P.primeCompl := fun h => by
      have h1 : y ((l : ℕ) : B.R) = 0 := RingHom.mem_ker.1 h
      rw [map_natCast] at h1
      exact (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) h1
    have h2 : IsUnit (algebraMap B.R L ((l : ℕ) : B.R)) :=
      IsLocalization.map_units L (⟨_, hl⟩ : P.primeCompl)
    have h3 := h2.map (Ideal.Quotient.mk I)
    simpa only [map_natCast] using h3
  · refine ⟨k + 1, ?_⟩
    have hle : RingHom.ker π ≤ Ideal.map (Ideal.Quotient.mk I) m := by
      intro c hc
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      have h1 : πL a = 0 := (hπ a).symm.trans (RingHom.mem_ker.1 hc)
      exact Ideal.mem_map_of_mem _ (hker (RingHom.mem_ker.2 h1))
    have h2 := Ideal.pow_right_mono hle (k + 1)
    rw [← Ideal.map_pow, Ideal.map_quotient_self] at h2
    exact le_bot_iff.1 h2
  · exact AlgHom.ext fun a => (hπ _).trans (hπL a)
  · intro h
    rw [hτ, Ideal.Quotient.eq_zero_iff_mem] at h
    exact hk h
end FramedDeformation.JetExistence
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.TangentAdditivity
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem pt_zero {A : CompleteNoetherianLocalAlgebra E} (y : OPt A) {a : A.R} (h : y a = 0) : y.pt a = 0 := by
  simp [OPt.pt, h]

def res {A₀ A : CompleteNoetherianLocalAlgebra E} (f : A₀.R →ₐ[OE E] A.R) (J : Ideal A₀.R) (y : Pt A) :
    Tan A (J.map f) y →ₗ[Ql l] Tan A₀ J (y.comp f) where
  toFun δ := ⟨δ.1.comp f.toLinearMap, ⟨fun a b => by
      simpa using δ.2.1 (f a) (f b), fun a ha => δ.2.2 _ (Ideal.mem_map_of_mem f ha)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def vals {A : CompleteNoetherianLocalAlgebra E} (I : Ideal A.R) (y : Pt A) {n : ℕ} (v : Fin n → A.R) :
    Tan A I y →ₗ[Ql l] (Fin n → Ql l) where
  toFun δ j := δ.1 (v j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tan_bound {A₀ A : CompleteNoetherianLocalAlgebra E} (f : A₀.R →ₐ[OE E] A.R) (J : Ideal A₀.R) (y : Pt A)
    (fd : FiniteDimensional ℚ_[l] E) (hy : J.map f ≤ RingHom.ker y) (r : ℕ)
    (c : Tan A (J.map f) y →ₗ[Ql l] (Fin r → Ql l))
    (hc : ∀ δ : Tan A (J.map f) y, (∀ a, δ.1 (f a) = 0) → c δ = 0 → δ = 0) :
    Module.finrank (Ql l) (Tan A (J.map f) y) ≤
      Module.finrank (Ql l) (Tan A₀ J (y.comp f)) + r := by
  have hmem : y.comp f ∈ V A₀ J := fun a ha => hy (Ideal.mem_map_of_mem f ha)
  have hfin : Module.Finite (Ql l) (Tan A₀ J (y.comp f)) :=
    (PolarisedDeformation.C.tanDim l E A₀ J _ 0 fd hmem).1
  have hinj : Function.Injective ((res f J y).prod c) := by
    refine (injective_iff_map_eq_zero _).2 fun δ h => ?_
    have h1 : res f J y δ = 0 := congrArg Prod.fst h
    have h2 : c δ = 0 := congrArg Prod.snd h
    exact hc δ (fun a => congrArg (fun D : Tan A₀ J (y.comp f) => D.1 a) h1) h2
  have := LinearMap.finrank_le_finrank_of_injective hinj
  have hfree : Module.Free (Ql l) (Tan A₀ J (y.comp f)) :=
    @Module.Free.of_divisionRing (Ql l) (Tan A₀ J (y.comp f)) _ (Submodule.addCommGroup _) _
  rw [Module.finrank_prod, Module.finrank_fin_fun] at this
  exact this

theorem tanAdd (hD : FramedDeformation.UltralimitQuotients.DerivationsAlongPoint) : FramedDeformation.UltralimitQuotients.TanAdd := by
  intro l _ E R₀ n d S J ξ fd hJ hT
  have hy : J.map S.ι ≤ RingHom.ker ξ.pt := fun a ha => pt_zero ξ (hJ ha)
  have h := tan_bound S.ι J ξ.pt fd hy n (vals _ _ S.Y) (fun δ h0 h1 => by
    refine Subtype.ext (LinearMap.ext fun p => ?_)
    have hder := hD l E R₀ n S (Ql l) ξ.pt (Ql l) fd (Or.inr ⟨ξ, rfl⟩) δ.1
      ⟨fun a b => map_add _ a b, fun a b => by simpa using δ.2.1 a b, h0⟩ p
    have hz : ∀ j, δ.1 (S.Y j) = 0 := fun j => congrFun h1 j
    simpa [hz] using hder)
  have hT' : Module.finrank (Ql l) (Tan R₀ J (ξ.pt.comp S.ι)) ≤ d := hT
  exact h.trans (by omega)

theorem tanR (hR : FramedDeformation.UltralimitQuotients.RelTan) : FramedDeformation.UltralimitQuotients.TangentSpaceOfQuotient := by
  intro l _ E ϖ b N d G R₀ R A f Q xb K J ξ a fd hu hN hJ hT
  have hy : J.map f ≤ RingHom.ker ξ.pt := fun a ha => pt_zero ξ (hJ ha)
  obtain ⟨r, hr, Vm, Lm, hPj⟩ := K.rank a
  let al : OE E →+* Ql l := algebraMap _ (Ql l)
  have h := tan_bound f J ξ.pt fd hy r
    ((Matrix.mulVecLin (Lm.map al)).comp (vals _ _ fun j => Q.g (Q.S.Y j))) (fun δ h0 h1 => by
    have h2 : (Lm.map al).mulVec (fun j => δ.1 (Q.g (Q.S.Y j))) = 0 := h1
    have h3 : ((K.Pj.map a).map al).mulVec (fun j => δ.1 (Q.g (Q.S.Y j))) = 0 := by
      rw [hPj, Matrix.map_mul, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]
    have h4 := hR l E ϖ b N G R₀ R A f Q xb K (J.map f) ξ a fd hu hN δ.1 δ.2 h0 h3
    exact Subtype.ext h4)
  have hT' : Module.finrank (Ql l) (Tan R₀ J (ξ.pt.comp f)) ≤ d := hT
  exact h.trans (by omega)
end FramedDeformation.TangentAdditivity
end
end
section

theorem FramedDeformation.UltralimitQuotients.jets_holds : FramedDeformation.UltralimitQuotients.Jets := fun _ _ _ B b₀ z hd hz =>
  FramedDeformation.JetExistence.exists_jet B b₀ z hd hz

theorem FramedDeformation.UltralimitQuotients.tanAdd_holds (hD : FramedDeformation.UltralimitQuotients.DerivationsAlongPoint) : FramedDeformation.UltralimitQuotients.TanAdd := FramedDeformation.TangentAdditivity.tanAdd hD

theorem FramedDeformation.UltralimitQuotients.tanR_holds (hR : FramedDeformation.UltralimitQuotients.RelTan) : FramedDeformation.UltralimitQuotients.TangentSpaceOfQuotient := FramedDeformation.TangentAdditivity.tanR hR

end
