import Gln.Reciprocity.FontaineMazur.RiemannHypothesisStatement
import Gln.Reciprocity.FontaineMazur.Comparison.Ramification.RamificationIndices

open NumberField IsDedekindDomain Polynomial Matrix
open scoped Pointwise

namespace FontaineMazurTheory.Checks.TateTwistExamples

variable {F K R : Type*} [Field F] [Field K] [Algebra F K] [CommRing R] {r : ℕ}

scoped instance instSMulCommClassAlgEquivRingOfIntegers_reciprocity : SMulCommClass Gal(K/F) (𝓞 F) (𝓞 K) := ⟨fun σ a x => by
  rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
  congr 1
  exact RingOfIntegers.ext (σ.commutes (a : F))⟩

scoped instance instIsInvariantRingOfIntegersAlgEquivOfIsGalois [IsGalois F K] : Algebra.IsInvariant (𝓞 F) (𝓞 K) Gal(K/F) := ⟨fun x hx => by
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (x : K)).2
    fun σ => congrArg (fun z : 𝓞 K => (z : K)) (hx σ)
  have hi : IsIntegral ℤ y :=
    (isIntegral_algHom_iff (algebraMap F K).toIntAlgHom (algebraMap F K).injective).1
      (by rw [RingHom.toIntAlgHom_apply, hy]; exact x.isIntegral_coe)
  exact ⟨⟨y, hi⟩, RingOfIntegers.ext hy⟩⟩

scoped instance instContinuousSMulAlgEquivRingOfIntegersOfIsGaloisOfDiscreteTopology [IsGalois F K] [TopologicalSpace (𝓞 K)] [DiscreteTopology (𝓞 K)] :
    ContinuousSMul Gal(K/F) (𝓞 K) := continuousSMul_iff_stabilizer_isOpen.2 fun x =>
  Subgroup.isOpen_mono (H₁ := MulAction.stabilizer Gal(K/F) (x : K))
    (fun _ hσ => RingOfIntegers.ext hσ) (stabilizer_isOpen_of_isIntegral (K := F) (x : K))

variable [NumberField F]

def GoodAt (ρ : Gal(K/F) →* GL (Fin r) R) (𝔭 : HeightOneSpectrum (𝓞 F)) (Q : R[X]) : Prop :=
  ∀ 𝔓 : Ideal (𝓞 K), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
    (∀ σ ∈ 𝔓.inertia Gal(K/F), ρ σ = 1) ∧
    ∀ σ : Gal(K/F), (∀ x : 𝓞 K, σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
      (ρ σ⁻¹).val.charpoly = Q

def Hypotheses {E : Type} [Field E] {ℓ : ℕ} [Fact ℓ.Prime] (j : E →+* PadicAlgCl ℓ) (w : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → E[X]) : Prop :=
  Continuous ρ ∧ (∀ 𝔭 ∉ S, GoodAt ρ 𝔭 ((P 𝔭).map j)) ∧
    (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) ∧
    ∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots,
      ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)

noncomputable def factor (Q : ℂ[X]) (N w : ℕ) (s : ℂ) : ℂ :=
  (Q.roots.map fun α => (1 - α * (N : ℂ) ^ (-((w : ℂ) / 2) - s))⁻¹).prod

def Conclusion (S : Finset (HeightOneSpectrum (𝓞 F))) (f : HeightOneSpectrum (𝓞 F) → ℂ → ℂ)
    (m : ℕ) : Prop :=
  ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ {s | 0 < s.re} ∧
    (∀ s : ℂ, 1 < s.re → HasProd (fun 𝔭 : {𝔭 // 𝔭 ∉ S} => f 𝔭.1 s) (Λ s / (s - 1) ^ m)) ∧
    ∀ s : ℂ, 0 < s.re → Λ s = 0 → s.re = 1 / 2

def NoSubspace {G : Type*} (M : G → Matrix (Fin r) (Fin r) R) : Prop :=
  ∀ W : Submodule R (Fin r → R), (∀ σ, ∀ v ∈ W, M σ *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤

theorem statement_iff : RiemannHypothesisForPureRepresentations ↔
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
      (j : E →+* PadicAlgCl ℓ) (ι : E →+* ℂ) (w r : ℕ)
      (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))
      (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → E[X]),
      Hypotheses j w ρ S P →
      ∃ m, Conclusion S (fun 𝔭 => factor ((P 𝔭).map ι) (Ideal.absNorm 𝔭.asIdeal) w) m ∧
        (1 < r → NoSubspace (fun σ => (ρ σ).val) → m = 0) := by
  constructor
  · rintro h F E _ _ _ _ ℓ _ j ι w r ρ S P ⟨h1, h2, h3, h4⟩
    obtain ⟨m, Λ, a, b, c, d⟩ := h F E ℓ j ι w r ρ S P h1 h2 h3 h4
    exact ⟨m, ⟨Λ, a, b, c⟩, d⟩
  · intro h F E _ _ _ _ ℓ _ j ι w r ρ S P h1 h2 h3 h4
    obtain ⟨m, ⟨Λ, a, b, c⟩, d⟩ := h F E ℓ j ι w r ρ S P ⟨h1, h2, h3, h4⟩
    exact ⟨m, Λ, a, b, c, d⟩

theorem frob_iff (𝔭 : HeightOneSpectrum (𝓞 F)) (𝔓 : Ideal (𝓞 K)) [h : 𝔓.LiesOver 𝔭.asIdeal]
    (σ : Gal(K/F)) :
    (∀ x : 𝓞 K, σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) ↔ IsArithFrobAt (𝓞 F) σ 𝔓 := by
  rw [h.over]
  rfl

attribute [local instance] Ideal.Quotient.field in
variable (K) in
theorem exists_frob [IsGalois F K] (𝔭 : HeightOneSpectrum (𝓞 F)) :
    ∃ (𝔓 : Ideal (𝓞 K)) (σ : Gal(K/F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭.asIdeal ∧
      IsArithFrobAt (𝓞 F) σ 𝔓 := by
  obtain ⟨𝔓, h𝔓, hover⟩ := ArtinExamples.exists_above K 𝔭
  let _ : TopologicalSpace (𝓞 K) := ⊥
  have : DiscreteTopology (𝓞 K) := ⟨rfl⟩
  let _ : Fintype (𝓞 F ⧸ 𝔭.asIdeal) := Fintype.ofFinite _
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal(K/F))
    𝔭.asIdeal 𝔓 (FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 K ⧸ 𝔓))
  refine ⟨𝔓, σ, h𝔓, hover, fun x => ?_⟩
  rw [← Ideal.Quotient.eq, ← hover.over, Nat.card_eq_fintype_card]
  exact DFunLike.congr_fun hσ (Ideal.Quotient.mk 𝔓 x)

theorem goodAt_iff [IsGalois F K] (ρ : Gal(K/F) →* GL (Fin r) R) (𝔭 : HeightOneSpectrum (𝓞 F))
    (Q : R[X]) : GoodAt ρ 𝔭 Q ↔
    ∃ (𝔓 : Ideal (𝓞 K)) (σ : Gal(K/F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭.asIdeal ∧
      (∀ τ ∈ 𝔓.inertia Gal(K/F), ρ τ = 1) ∧ IsArithFrobAt (𝓞 F) σ 𝔓 ∧
      (ρ σ⁻¹).val.charpoly = Q := by
  constructor
  · intro h
    obtain ⟨𝔓, σ, h𝔓, hover, hσ⟩ := exists_frob K 𝔭
    exact ⟨𝔓, σ, h𝔓, hover, (h 𝔓 h𝔓 hover).1, hσ, (h 𝔓 h𝔓 hover).2 σ ((frob_iff 𝔭 𝔓 σ).2 hσ)⟩
  rintro ⟨𝔓, σ, h𝔓, hover, hI, hσ, rfl⟩ 𝔔 h𝔔 hover'
  let _ : TopologicalSpace (𝓞 K) := ⊥
  have : DiscreteTopology (𝓞 K) := ⟨rfl⟩
  obtain ⟨g, rfl⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 F)
    (G := Gal(K/F)) 𝔔 𝔓 (hover'.over.symm.trans hover.over)
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_⟩
  · have := hI (g * τ * g⁻¹) fun x => by
      have h1 : τ • g⁻¹ • x - g⁻¹ • x ∈ 𝔔 := hτ _
      have h2 := Ideal.smul_mem_pointwise_smul g _ _ h1
      rwa [smul_sub, smul_inv_smul, ← mul_smul, ← mul_smul] at h2
    simpa using this
  · have h1 := hI _ ((((frob_iff 𝔭 𝔔 τ).1 hτ).conj g).mul_inv_mem_inertia hσ)
    have h2 : ρ σ⁻¹ = ρ g * ρ τ⁻¹ * (ρ g)⁻¹ := by
      rw [map_mul] at h1
      rw [eq_inv_of_mul_eq_one_right h1]
      simp [mul_assoc]
    rw [h2, Units.val_mul, Matrix.charpoly_mul_comm, ← Units.val_mul, inv_mul_cancel_left]

theorem GoodAt.monic [IsGalois F K] [Nontrivial R] {ρ : Gal(K/F) →* GL (Fin r) R}
    {𝔭 : HeightOneSpectrum (𝓞 F)} {E : Type*} [Field E] {j : E →+* R} {P : E[X]}
    (h : GoodAt ρ 𝔭 (P.map j)) : P.Monic ∧ ∀ ι : E →+* ℂ, (P.map ι).roots.card = r := by
  obtain ⟨𝔓, σ, -, -, -, -, hP⟩ := (goodAt_iff _ _ _).1 h
  refine ⟨monic_of_injective j.injective (hP ▸ charpoly_monic _), fun ι => ?_⟩
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map, ← natDegree_map j, ← hP,
    charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem factor_eq {Q : ℂ[X]} (hQ : Q.Monic) (N w : ℕ) (s : ℂ) :
    factor Q N w s = (Q.reverse.eval ((N : ℂ) ^ (-((w : ℂ) / 2) - s)))⁻¹ := by
  have h1 : (1 : ℂ[X]).reverse = 1 := by simpa using reverse_C (1 : ℂ)
  have hX : (X : ℂ[X]).reverse = 1 := by rw [← mul_one X, reverse_X_mul, h1]
  have key (M : Multiset ℂ) (t : ℂ) :
      (M.map fun α => X - C α).prod.reverse.eval t = (M.map fun α => 1 - α * t).prod := by
    induction M using Multiset.induction with
    | empty => simp [h1]
    | cons a M ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, eval_mul, ih,
        Multiset.map_cons, Multiset.prod_cons, sub_eq_add_neg X, ← C_neg, reverse_add_C, hX]
      simp [sub_eq_add_neg]
  rw [factor, Multiset.prod_map_inv, ← key, ← (IsAlgClosed.splits Q).eq_prod_roots_of_monic hQ]

theorem one_sub_ne_zero {N w : ℕ} (hN : 1 < N) {α s : ℂ} (hα : ‖α‖ = (N : ℝ) ^ ((w : ℝ) / 2))
    (hs : 0 < s.re) : 1 - α * (N : ℂ) ^ (-((w : ℂ) / 2) - s) ≠ 0 := by
  have h1 : (1 : ℝ) < N := by exact_mod_cast hN
  have : ‖α * (N : ℂ) ^ (-((w : ℂ) / 2) - s)‖ < 1 := by
    rw [norm_mul, hα, Complex.norm_natCast_cpow_of_pos (by omega), ← Real.rpow_add (by linarith)]
    refine Real.rpow_lt_one_of_one_lt_of_neg h1 ?_
    simp
    linarith
  intro h
  simp [← sub_eq_zero.1 h] at this

theorem noSubspace_iff {G : Type*} [Group G] (hr : 0 < r) (ρ : G →* GL (Fin r) K)
    (V : Representation K G (Fin r → K)) (hV : ∀ σ v, V σ v = (ρ σ).val *ᵥ v) :
    NoSubspace (fun σ => (ρ σ).val) ↔ V.IsIrreducible := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  constructor
  · intro h
    have : Nontrivial (Subrepresentation V) := ⟨⊥, ⊤, fun e =>
      bot_ne_top (α := Submodule K (Fin r → K)) (congrArg Subrepresentation.toSubmodule e)⟩
    exact ⟨fun W => (h W.toSubmodule fun σ v hv => hV σ v ▸ W.apply_mem_toSubmodule σ hv).imp
      (fun e => Subrepresentation.toSubmodule_injective e)
      (fun e => Subrepresentation.toSubmodule_injective e)⟩
  · intro h W hW
    exact (h.eq_bot_or_eq_top ⟨W, fun σ v hv => by rw [hV]; exact hW σ v hv⟩).imp
      (congrArg Subrepresentation.toSubmodule) (congrArg Subrepresentation.toSubmodule)

end FontaineMazurTheory.Checks.TateTwistExamples
