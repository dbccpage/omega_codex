import Gln.GaussianModel.FiniteCovers.Main
import Gln.Results.Clauses.IntegralRepresentations.CompletionLemmas

set_option autoImplicit false

namespace MainClauses.IntegralRep
namespace CompletionLemmas

theorem polynomial_eq (P : ℕ → Polynomial ℂ) (w : ℕ) (v : Place ℚ) (h : (P (norm v)).Monic) :
    FiniteCoverTheory.Statement.polynomial (F := ℚ) (fun u : Place ℚ => scaledRoots P w (norm u)) w v = P (norm v) :=
  prod_scaledRoots P w (norm_place_pos v) h

theorem hasPolynomial {K : Type} [Field K] [NumberField K] {ℓ N : ℕ} [Fact ℓ.Prime] (r : Rep K ℓ N) (v : Place K)
    (Q : Polynomial (PadicAlgCl ℓ)) (hu : IsUnramifiedAt r.toHom v) (hQ : ∀ σ, IsFrobenius v σ → (r.mat σ).charpoly = Q) :
    FiniteCoverTheory.Statement.HasPolynomial (F := K) (⇑r.toHom) v Q := by
  intro I hp ho σ
  exact ⟨fun h => hu I ⟨hp, ho⟩ σ h, fun h => hQ σ ⟨I, ⟨hp, ho⟩, h⟩⟩

theorem isWeil {ℓ N w : ℕ} [Fact ℓ.Prime] {P : ℕ → Polynomial ℂ} (hP : IsAdicFamily ℓ P N w) :
    FiniteCoverTheory.Statement.IsWeil (F := ℚ) (fun u : Place ℚ => scaledRoots P w (norm u)) w := by
  obtain ⟨E, P', hE, h, -⟩ := hP
  refine ⟨E, hE, ?_⟩
  filter_upwards [h] with v hv
  rw [polynomial_eq P w v hv.2.1]
  exact ⟨coeff_mem_of_map hv.1, fun z hz => ⟨(hv.2.2 z hz).1, fun z' hz' => ((hv.2.2 z hz).2 z' hz').trans (rpow_half_eq (norm v) w)⟩⟩

theorem isAdic {ℓ N w : ℕ} [Fact ℓ.Prime] {P : ℕ → Polynomial ℂ} (hP : IsAdicFamily ℓ P N w) :
    FiniteCoverTheory.Statement.IsAdic (F := ℚ) ℓ (fun u : Place ℚ => scaledRoots P w (norm u)) N w := by
  obtain ⟨E, P', hE, h, hr⟩ := hP
  refine ⟨E, P', hE, ?_, fun μ => ?_⟩
  · filter_upwards [h] with v hv
    exact hv.1.trans (polynomial_eq P w v hv.2.1).symm
  · obtain ⟨r, hQ⟩ := hr μ
    refine ⟨r.toHom, ?_⟩
    filter_upwards [r.unramified, hQ] with v h₁ h₂
    exact hasPolynomial r v _ h₁ h₂

theorem val_toWeil (u : ℂˣ) : (FiniteCoverTheory.toWeil u).1.1 = Quaternion.coeComplex u.1 := rfl

theorem pos_toWeil (u : ℂˣ) : QuaternionForms.WeilReal.pos (FiniteCoverTheory.toWeil u) = Real.log (‖u.1‖ ^ 2) := by
  unfold QuaternionForms.WeilReal.pos
  rw [val_toWeil, norm_coeComplex]

theorem phase_toWeil (u : ℂˣ) : QuaternionForms.WeilReal.phase (FiniteCoverTheory.toWeil u) = u.1 / (‖u.1‖ : ℂ) := by
  unfold QuaternionForms.WeilReal.phase
  rw [val_toWeil, norm_coeComplex]
  exact congrArg (fun z : ℂ => z / (‖u.1‖ : ℂ)) (Complex.re_add_im u.1)

theorem isWeilPair {χ : QuaternionForms.WeilReal → ℂ} {μ : Multiset ℂ} (h : FiniteCoverTheory.HasShifts χ μ) : IsWeilPair (fun u => χ (FiniteCoverTheory.toWeil u)) μ := by
  induction h with
  | one β => exact IsWeilPair.single_A β fun u => by simp only [pos_toWeil]
  | sign β => exact IsWeilPair.single_B β fun u => by simp only [pos_toWeil, phase_toWeil, div_norm_ne_zero, ↓reduceIte, mul_one]
  | induced β hn => exact IsWeilPair.single_C β hn fun u => by simp only [pos_toWeil, phase_toWeil]
  | zero => exact IsWeilPair.empty
  | add _ _ h₁ h₂ => exact IsWeilPair.add h₁ h₂

theorem exists_unitaryCompletion {β : Nat.Primes → Multiset ℂ} {μ : Multiset ℂ} (c : FiniteCoverTheory.Completion β μ) :
    ∃ R poles Q η Ξ, IsUnitaryCompletion β μ R poles Q η Ξ := by
  obtain ⟨R, hR, he⟩ := exists_finiteProduct c.extra c.norm_extra
  refine ⟨R, c.poles, c.Q, c.η, c.Ξ, hR, c.Q_pos, c.norm_η, c.entire, c.riemann, c.equation, fun s hs => ?_⟩
  obtain ⟨L, hL, h⟩ := c.hasProd s hs
  refine ⟨L, hasProd_factorOf β s L hL, ?_⟩
  rw [he s]
  exact h

theorem placeOf_mem (p : Nat.Primes) : placeOf p ∈ Maass.Legs.primesAbove ℚ p := by
  rw [Maass.Legs.mem_primesAbove]
  exact liesOver_placeOf p

theorem primeDegree_placeOf (p : Nat.Primes) : LanglandsGroupTheory.primeDegree (E := ℚ) (placeOf p) = 1 := cardFactors_norm_placeOf p

end CompletionLemmas

theorem adicFamilyCompletion_holds : AdicFamilyCompletion := by
  intro ℓ _ P N w hP
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := FiniteCoverTheory.Main.setting.world
  obtain ⟨Z, M, hM⟩ := FiniteCoverTheory.Main.setting.closure Θ
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite M hE
  obtain ⟨Λ⟩ := (FiniteCoverTheory.Main.setting.labels hE hM hι ℚ).1
  obtain ⟨ρ, hw, hρ⟩ := FiniteCoverTheory.Main.one_prime hE hM hι ℚ Λ N w ℓ _ (CompletionLemmas.isWeil hP) (CompletionLemmas.isAdic hP)
  have hi : Λ.group.index = 1 := Λ.index.trans (Module.finrank_self ℚ)
  obtain ⟨j, hj⟩ := CompletionLemmas.exists_hom_of_index hi
  obtain ⟨Fr, hFr, hC⟩ := hι
  obtain ⟨μ, hμ, ⟨c⟩⟩ := hC.out (ρ.comp j)
  have hT : ∃ A B C, μ = weilShifts A B C ∧ HasTypes A B C N w := by
    obtain ⟨h, hh, hu⟩ := hw 1
    refine CompletionLemmas.IsWeilPair.hasTypes (CompletionLemmas.isWeilPair hμ) h hh fun u => ?_
    obtain ⟨x, hx, e⟩ := hu u
    have hx' : x = j (ι (FiniteCoverTheory.toWeil u)) := Subtype.ext (by rw [hx, hj, inv_one, one_mul, mul_one])
    rw [hx'] at e
    exact e
  obtain ⟨A, B, C, hABC, hT⟩ := hT
  obtain ⟨R, poles, Q, η, Ξ, hR⟩ := CompletionLemmas.exists_unitaryCompletion c
  rw [hABC] at hR
  refine ⟨_, A, B, C, R, poles, Q, η, Ξ, ?_, ?_, hT, hR⟩
  · exact fun p => CompletionLemmas.norm_root_unitary (ρ.comp j (Fr p))
  ·
    unfold FiniteCoverTheory.Statement.HasEigenvalues at hρ
    filter_upwards [Λ.cycles, CompletionLemmas.tendsto_placeOf.eventually hρ] with p hc hp
    obtain ⟨g, -, hg⟩ := hc (Fr p) (hFr p)
    obtain ⟨u, hu, hcls⟩ := hg ⟨CompletionLemmas.placeOf p, CompletionLemmas.placeOf_mem p⟩
    have e := CompletionLemmas.apply_eq_of_conj Λ.cls (fun a b => CompletionLemmas.ideleClass_quotient_comm _ a b) hi (hj (Fr p)) hu
      (CompletionLemmas.primeDegree_placeOf p)
    have hF : Λ.IsFrob (CompletionLemmas.placeOf p) (j (Fr p)) := by
      refine ⟨e.trans hcls, p, Fr p, CompletionLemmas.placeOf_mem p, hFr p, ?_⟩
      rw [CompletionLemmas.primeDegree_placeOf, pow_one]
      exact hj (Fr p)
    exact (hp (j (Fr p)) hF).trans (congrArg (CompletionLemmas.scaledRoots P w) (CompletionLemmas.norm_placeOf p))

end MainClauses.IntegralRep
